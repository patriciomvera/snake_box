import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s30702 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440955) (lf 1153030369411907652) (lf 90117)) (node (lf 3288670247) (lf 138546787385351) (lf 3288670247) (lf 3288670247)) (node (lf 4765294659) (lf 1144031961552699456) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243941) (lf 7010555458514021908492) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13624254603) (lf 3375481) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994347) (lf 918821192918990878) (lf 34637904994347) (lf 34637904994347)) (node (lf 1663115) (lf 9150611998930776129622) (lf 1663115) (lf 1663115)) (node (lf 7584210991) (lf 8191237152325639897102) (lf 7584210991) (lf 7584210991))) (node (node (lf 810731505810817156) (lf 95666437619758) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025196665124454420) (lf 810743596881182766) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 114912791167120) (lf 1022420479438716948) (lf 114912791167120) (lf 114912791167120)) (node (lf 2040055) (lf 7674737329858134196246) (lf 2040055) (lf 2040055))) (node (node (lf 52228882882575) (lf 136348368306240) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548349) (lf 1144013269854847028) (lf 1548349) (lf 1548349)) (node (lf 69825498701911) (lf 936852083230507068) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153061708849987774) (lf 1153024870511509552) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1335435) (lf 3342663) (lf 972891874896052304) (lf 1335435)) (node (lf 12416589993) (lf 1144040758115811430) (lf 12416589993) (lf 12416589993)) (node (lf 1630279) (lf 136347495825472) (lf 1630279) (lf 1630279)) (node (lf 136904835899561) (lf 1153029266142167052) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7527046280383705464964) (lf 3408255) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131404458762415) (lf 1144001175227203614) (lf 131404458762415) (lf 131404458762415)) (node (lf 130305886822541) (lf 1144052852273938528) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488510992432) (lf 6936669407425293664276) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972893717) (lf 98960341893125) (lf 5972893717) (lf 5972893717)) (node (lf 12416606375) (lf 1135002771931004974) (lf 12416606375) (lf 12416606375)) (node (lf 48934106587159) (lf 1044959918186889238) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775325369) (lf 7010609509406131847194) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8191210140077751713934) (lf 1035940073407561804) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389140541) (lf 9372062981116543303732) (lf 8389140541) (lf 8389140541)) (node (lf 122609976598687) (lf 140752723673156) (lf 122609976598687) (lf 122609976598687)) (node (lf 3383707) (lf 140749300269104) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 3318163) (lf 188423) (lf 188423)) (node (lf 12550758563) (lf 6641611579735509680158) (lf 12550758563) (lf 12550758563)) (node (lf 1646665) (lf 1144026463994642508) (lf 1646665) (lf 1646665)) (node (lf 1941731) (lf 1153002877996924942) (lf 1941731) (lf 1941731))) (node (node (lf 7600842271574514024582) (lf 86870344597534) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 62126769446953) (lf 6862999537914772619308) (lf 62126769446953) (lf 62126769446953)) (node (lf 100949364644900102929465358) (lf 1022418279878557708) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007219) (lf 855765299235373076) (lf 2007219) (lf 2007219))) (node (node (lf 102815008776331) (lf 102258876825607) (lf 102815008776331) (lf 102815008776331)) (node (lf 1107989974287270038) (lf 963865984212058158) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122609976533143) (lf 936838889090973732) (lf 122609976533143) (lf 122609976533143)) (node (lf 1024123) (lf 7674638258362913259556) (lf 1024123) (lf 1024123))) (node (node (lf 12013838499) (lf 113258758275150) (lf 12013838499) (lf 12013838499)) (node (lf 35738356244511) (lf 927843785336537146) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892579) (lf 140752723837016) (lf 1892579) (lf 1892579)) (node (lf 3277079) (lf 8191210156016643063868) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1253509) (lf 3506535) (lf 1253509) (lf 1253509)) (node (lf 97318390243469) (lf 7527109338470707314718) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564270277) (lf 1117005965339394126) (lf 14564270277) (lf 14564270277)) (node (lf 7315693645) (lf 7674593210272011567118) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027202705) (lf 1134993976576671774) (lf 14027202705) (lf 14027202705)) (node (lf 12148170915) (lf 9371873825534146887724) (lf 12148170915) (lf 12148170915)) (node (lf 8781650092566125265038) (lf 1022418280012775438) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980549861) (lf 8191048005539336503318) (lf 16980549861) (lf 16980549861))) (node (node (lf 499725) (lf 112159112134720) (lf 499725) (lf 499725)) (node (lf 94905178124558541550665770) (lf 9371981913024715604014) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711885015) (lf 936845486160740400) (lf 16711885015) (lf 16711885015)) (node (lf 2089087) (lf 1153024869840420902) (lf 2089087) (lf 2089087))) (node (node (lf 125906229502117) (lf 1144031962157006934) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 1035940071326974016) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 8191020978444014092300) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 140750105575484) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 548875) (lf 3375425) (lf 140750642446404) (lf 548875)) (node (lf 3825541157) (lf 139646433230855) (lf 3825541157) (lf 3825541157)) (node (lf 13624729795) (lf 136347495694400) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642343) (lf 1153018271025725452) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476885643) (lf 3473785) (lf 11476885643) (lf 11476885643)) (node (lf 34637904994319) (lf 927828391100006430) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535388872717) (lf 1117018059967332448) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735119) (lf 936826793993306126) (lf 8523735119) (lf 8523735119))) (node (node (lf 10256777027746147745798) (lf 927837189810274350) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103915996995733) (lf 7527109347266800336942) (lf 103915996995733) (lf 103915996995733)) (node (lf 16443449541) (lf 1022431474555158548) (lf 16443449541) (lf 16443449541)) (node (lf 16577781975) (lf 8191291199919214952470) (lf 16577781975) (lf 16577781975))) (node (node (lf 105014032031887) (lf 138546787123207) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311931) (lf 927840485727911988) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825498701855) (lf 140750105632828) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304291885304) (lf 1153025970023153712) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1597603) (lf 3440975) (lf 140751447752784) (lf 1597603)) (node (lf 3154485291) (lf 1135043454465704056) (lf 3154485291) (lf 3154485291)) (node (lf 98530627489893313900199942) (lf 1144050653250650176) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150634525732254580904) (lf 8191291194421656813580) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 43433863667727) (lf 3539327) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959783715651750) (lf 9150620975343705309214) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1062963875027697804) (lf 9298276031209849946212) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13577312604388730732592) (lf 6493992585651732906004) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10268893333) (lf 927840488345157684) (lf 10268893333) (lf 10268893333)) (node (lf 16577454265) (lf 8412634127599762243630) (lf 16577454265) (lf 16577454265)) (node (lf 48934106488855) (lf 1022420479841370138) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641238713) (lf 8191210137324945391642) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 4362330129) (lf 1117004866700378188) (lf 4362330129) (lf 4362330129)) (node (lf 8389107757) (lf 102261024358458) (lf 8389107757) (lf 8389107757)) (node (lf 6510338141) (lf 1022439174492110918) (lf 6510338141) (lf 6510338141)) (node (lf 3260681) (lf 1153024871048380472) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1237127) (lf 3473761) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 7600842271570151194654) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047028807) (lf 9298185946023162839116) (lf 7047028807) (lf 7047028807)) (node (lf 1958091) (lf 6936651389728249266190) (lf 1958091) (lf 1958091))) (node (node (lf 3288473615) (lf 927828393717252126) (lf 3288473615) (lf 3288473615)) (node (lf 97318524526761) (lf 837764095133827116) (lf 97318524526761) (lf 97318524526761)) (node (lf 122609573945543) (lf 1022425976460066828) (lf 122609573945543) (lf 122609573945543)) (node (lf 135256306630834) (lf 8191246162823429537812) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 12550627467) (lf 963872583899070522) (lf 12550627467) (lf 12550627467)) (node (lf 1515577) (lf 1026916379263762478) (lf 1515577) (lf 1515577)) (node (lf 1108007568621101206) (lf 1044959919126413348) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 14020088513050675347548) (lf 1153024869706203172) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 55528894275619) (lf 1144027564110495822) (lf 55528894275619) (lf 55528894275619)) (node (lf 69823350956063) (lf 1026922976333529146) (lf 69823350956063) (lf 69823350956063)) (node (lf 57731139018789) (lf 1044959923018727518) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244321) (lf 891816086486958140) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1384593) (lf 3457387) (lf 1384593) (lf 1384593)) (node (lf 130304007577741) (lf 918821190502973470) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638143177) (lf 1035941171509903438) (lf 15638143177) (lf 15638143177)) (node (lf 7315497005) (lf 8191147080333092323342) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812127763) (lf 783720902222528556) (lf 1812127763) (lf 1812127763)) (node (lf 1466515) (lf 94565516967980) (lf 1466515) (lf 1466515)) (node (lf 62127843434573) (lf 936826794463068174) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443547829) (lf 6936768487716607623190) (lf 16443547829) (lf 16443547829))) (node (node (lf 1302559) (lf 113254932676615) (lf 1302559) (lf 1302559)) (node (lf 94905178124557991190806554) (lf 837768491032854580) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1117012018962432152) (lf 124806381666352) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14093884496544365527102) (lf 8191291208715307974694) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8412526040113556504708) (lf 126450683084805) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738356260921) (lf 963883575726948416) (lf 35738356260921) (lf 35738356260921)) (node (lf 108203214782563297027211302) (lf 675616916093714444) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244337) (lf 7969930293024530235454) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 8191291226307494019142) (lf 1204357)) (node (lf 7046897705) (lf 125353251962980) (lf 7046897705) (lf 7046897705)) (node (lf 11953940559313576148996) (lf 125351842578496) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642341) (lf 7674692288364302270476) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3020038157) (lf 3391869) (lf 3020038157) (lf 3020038157)) (node (lf 91277957943850287122169894) (lf 8412679154799943008286) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827885064449117683724) (lf 1117019159478976608) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911055) (lf 1153040261392826382) (lf 16040911055) (lf 16040911055))) (node (node (lf 14429708439) (lf 1026916381612605486) (lf 14429708439) (lf 14429708439)) (node (lf 101716973625493) (lf 9371783754641110941742) (lf 101716973625493) (lf 101716973625493)) (node (lf 16376332484) (lf 1044959918052671508) (lf 16376332484) (lf 16376332484)) (node (lf 66527500640313) (lf 8560289131788860375062) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 122606218043535) (lf 139646432968711) (lf 122606218043535) (lf 122606218043535)) (node (lf 4094124077) (lf 1026919677798645812) (lf 4094124077) (lf 4094124077)) (node (lf 69825364353055) (lf 1022435875420307518) (lf 69825364353055) (lf 69825364353055)) (node (lf 17249059064) (lf 7674737344151785357360) (lf 17249059064) (lf 17249059064)))) (node (node (node (lf 303109) (lf 3244369) (lf 140751984623704) (lf 303109)) (node (lf 3959775243) (lf 774706001621647390) (lf 3959775243) (lf 3959775243)) (node (lf 127007486173379) (lf 9150512914241415659596) (lf 127007486173379) (lf 127007486173379)) (node (lf 893027) (lf 999876089399181324) (lf 893027) (lf 893027))) (node (node (lf 96217938911371) (lf 9060614149) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 6862972516317008347180) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523139599) (lf 1144052852273938544) (lf 44535523139599) (lf 44535523139599)) (node (lf 958515) (lf 7674638249566820237332) (lf 958515) (lf 958515))) (node (node (lf 14563877013) (lf 1026919677798285319) (lf 14563877013) (lf 14563877013)) (node (lf 12819259543) (lf 9371864819434403758126) (lf 12819259543) (lf 12819259543)) (node (lf 103367511432038939215151126) (lf 140752723329050) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956054201) (lf 1153035864151556122) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 532497) (lf 1144026464464650316) (lf 532497) (lf 532497)) (node (lf 139100905971885) (lf 1116994970222854202) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510321745) (lf 124808529150032) (lf 6510321745) (lf 6510321745)) (node (lf 3244301) (lf 8191291218610912624696) (lf 3244301) (lf 3244301)))) (node (node (node (lf 335889) (lf 3391845) (lf 335889) (lf 335889)) (node (lf 90673421238059478307651596) (lf 783713204097630238) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973352521) (lf 1144026463994773580) (lf 5973352521) (lf 5973352521)) (node (lf 1663147) (lf 6493947546356924235790) (lf 1663147) (lf 1663147))) (node (node (lf 401425) (lf 86867861291015) (lf 401425) (lf 401425)) (node (lf 797232803100295312) (lf 963864884029161516) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122609439695047) (lf 1022439170599796748) (lf 122609439695047) (lf 122609439695047)) (node (lf 8121131061) (lf 999880487445692436) (lf 8121131061) (lf 8121131061))) (node (node (lf 499739) (lf 102263507779642) (lf 499739) (lf 499739)) (node (lf 94300641436780481642561560) (lf 1135002771931267118) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 53332287348809) (lf 1022425978204897318) (lf 53332287348809) (lf 53332287348809)) (node (lf 114852565098911132447113276) (lf 1153030367264423972) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274378863047984037892) (lf 117656804655190) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216607263) (lf 1135009369001033786) (lf 69823216607263) (lf 69823216607263)) (node (lf 130307766132933) (lf 7674485122781442850828) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227941) (lf 936852082760745020) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1646761) (lf 3408241) (lf 1646761) (lf 1646761)) (node (lf 6936768500368374268044) (lf 1026907583170478110) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893214411) (lf 1144027563506401358) (lf 13893214411) (lf 13893214411)) (node (lf 16980484301) (lf 7010609502809062080526) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403111059) (lf 94566926254124) (lf 10403111059) (lf 10403111059)) (node (lf 31339638579221) (lf 9371972904725949218860) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843418129) (lf 1044959917650018318) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121147495) (lf 7674674279463350894614) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375596059) (lf 6442975239) (lf 6375596059) (lf 6375596059)) (node (lf 103916399583387) (lf 927840484519837748) (lf 103916399583387) (lf 103916399583387)) (node (lf 1654938) (lf 1022424879901212728) (lf 1654938) (lf 1654938)) (node (lf 141304358887647) (lf 6936804530807277813808) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11745435815) (lf 7516979205) (lf 11745435815) (lf 11745435815)) (node (lf 4362592313) (lf 1117005965339246656) (lf 4362592313) (lf 4362592313)) (node (lf 131407143297191) (lf 7674539165976971395084) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473717) (lf 972881979291402302) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 999907975236386886) (lf 1204359)) (node (lf 15637749927) (lf 1144039658604183652) (lf 15637749927) (lf 15637749927)) (node (lf 15369543875) (lf 126451354222656) (lf 15369543875) (lf 15369543875)) (node (lf 108807751456828358694338600) (lf 1153024868095590412) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 112711552835723) (lf 3506557) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015240155303) (lf 1035914782559698974) (lf 105015240155303) (lf 105015240155303)) (node (lf 112713566560397) (lf 138546787516512) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040714415) (lf 1153049057485979662) (lf 16040714415) (lf 16040714415))) (node (node (lf 3825410071) (lf 1116988374025961518) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424759956) (lf 95663954591790) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16376168596) (lf 1022431474689376278) (lf 16376168596) (lf 16376168596)) (node (lf 141303956299993) (lf 7010555466210603302938) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 999886538786652302) (lf 112159112298572) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575925) (lf 1135006070466150452) (lf 4362575925) (lf 4362575925)) (node (lf 17114587343) (lf 1022425980218163268) (lf 17114587343) (lf 17114587343)) (node (lf 3227907) (lf 8560226095687728234544) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1351813) (lf 3473751) (lf 140753058463836) (lf 1351813)) (node (lf 11611234443) (lf 8486276979910565527582) (lf 11611234443) (lf 11611234443)) (node (lf 8486430125394151096454) (lf 1035940071327137868) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811051) (lf 1153049057351761932) (lf 811051) (lf 811051))) (node (node (lf 6420178585566483398790) (lf 810734803271188510) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 62125695688745) (lf 7895990184446622285868) (lf 62125695688745) (lf 62125695688745)) (node (lf 43435743043599) (lf 1022401787203895308) (lf 43435743043599) (lf 43435743043599)) (node (lf 811059) (lf 7010609506107596963860) (lf 811059) (lf 811059))) (node (node (lf 3959644179) (lf 1135006071204577332) (lf 3959644179) (lf 3959644179)) (node (lf 16577454231) (lf 8486430111093989425198) (lf 16577454231) (lf 16577454231)) (node (lf 135804250415303) (lf 1022420480512458788) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812229816) (lf 1153049058291286042) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1335331) (lf 113258758144078) (lf 1335331) (lf 1335331)) (node (lf 1135011022429913260) (lf 918836585008037946) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 827491) (lf 140752723771472) (lf 827491) (lf 827491)) (node (lf 3277077) (lf 140749837140024) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253511) (lf 3359079) (lf 1253511) (lf 1253511)) (node (lf 97318390292621) (lf 810734800788160542) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399367) (lf 9298122896727891165262) (lf 14027399367) (lf 14027399367)) (node (lf 8389533805) (lf 1153006176531857422) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879456911) (lf 86870344990750) (lf 11879456911) (lf 11879456911)) (node (lf 1466419) (lf 1135001672419377196) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297862) (lf 1022401787338113038) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980582645) (lf 6493947550754970746902) (lf 16980582645) (lf 16980582645))) (node (node (lf 6241345549) (lf 1135009369605242938) (lf 6241345549) (lf 6241345549)) (node (lf 16711622809) (lf 9150611976940543574062) (lf 16711622809) (lf 16711622809)) (node (lf 12691900403601495359512) (lf 1044959919260631078) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1153060609204256956) (lf 140748494962724) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 125905692565667) (lf 117656804786262) (lf 125905692565667) (lf 125905692565667)) (node (lf 105015911243935) (lf 9372080998813587701818) (lf 105015911243935) (lf 105015911243935)) (node (lf 9003074085041039229092) (lf 6936642381429482881036) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391789) (lf 8191327249606954909756) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1812062219) (lf 3539313) (lf 1812062219) (lf 1812062219)) (node (lf 8707709974640019669132) (lf 1134993975837982750) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198019) (lf 117655261151318) (lf 13893198019) (lf 13893198019)) (node (lf 1957999) (lf 8191210130727875624974) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 1135001673023848492) (lf 1220629) (lf 1220629)) (node (lf 33538661720085) (lf 810743594733699118) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912791199944) (lf 1022407285298987028) (lf 114912791199944) (lf 114912791199944)) (node (lf 7986798679) (lf 8191201127926667378710) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228112399) (lf 126452763508800) (lf 4228112399) (lf 4228112399)) (node (lf 855787295844221082) (lf 1035926877187342388) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8389402717) (lf 1044959920468590648) (lf 8389402717) (lf 8389402717)) (node (lf 140204310257855) (lf 7010609521500759752752) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 15503581351) (lf 136348368306272) (lf 15503581351) (lf 15503581351)) (node (lf 4362575921) (lf 1035945568885194816) (lf 4362575921) (lf 4362575921)) (node (lf 8781695141208057757862) (lf 7674584201973245181964) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3277113) (lf 1153043563148984382) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 155653) (lf 3473723) (lf 8191291225207982391364) (lf 155653)) (node (lf 3825541159) (lf 138547525812320) (lf 3825541159) (lf 3825541159)) (node (lf 5570601027) (lf 125351037239360) (lf 5570601027) (lf 5570601027)) (node (lf 66527500755045) (lf 7231916387398939181068) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403045515) (lf 3408249) (lf 10403045515) (lf 10403045515)) (node (lf 26941189349391) (lf 9298077834343338311710) (lf 26941189349391) (lf 26941189349391)) (node (lf 1679437) (lf 1144031961552912470) (lf 1679437) (lf 1679437)) (node (lf 8523735143) (lf 1153029266276384782) (lf 8523735143) (lf 8523735143))) (node (node (lf 1237015) (lf 95666571837486) (lf 1237015) (lf 1237015)) (node (lf 103916265447603) (lf 8412526041208705155118) (lf 103916265447603) (lf 103916265447603)) (node (lf 114912656949392) (lf 1022424877485293588) (lf 114912656949392) (lf 114912656949392)) (node (lf 17114783975) (lf 8191246163922941165590) (lf 17114783975) (lf 17114783975))) (node (node (lf 87421577519247) (lf 136348502523968) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738222026805) (lf 7600977391653600460852) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690001951) (lf 1022431477239513148) (lf 53332690001951) (lf 53332690001951)) (node (lf 1153061708313116862) (lf 7674701315354766327856) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 1597579) (lf 3375437) (lf 8191327260602071187536) (lf 1597579)) (node (lf 15637815465) (lf 138547391594608) (lf 15637815465) (lf 15637815465)) (node (lf 56630687899719) (lf 138546787516480) (lf 56630687899719) (lf 56630687899719)) (node (lf 1117020816129425608) (lf 7674737324360576057356) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 918828891447050372) (lf 3441023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403519221903) (lf 8486529181489698734110) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062963875027697860) (lf 9150621013826612281444) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 111225344864161882050265136) (lf 7674539170375017906196) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 466969) (lf 98964972503092) (lf 466969) (lf 466969)) (node (lf 12416606359) (lf 1144009971319963694) (lf 12416606359) (lf 12416606359)) (node (lf 52232775721031) (lf 140752723296278) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303956283609) (lf 846761398515499034) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 532511) (lf 1035940073541779532) (lf 532511) (lf 532511)) (node (lf 4094074925) (lf 918836583665762362) (lf 4094074925) (lf 4094074925)) (node (lf 140202699579551) (lf 1022431477910601798) (lf 140202699579551) (lf 140202699579551)) (node (lf 3178761) (lf 1153043562209460272) (lf 3178761) (lf 3178761)))) (node (node (node (lf 319495) (lf 3375457) (lf 319495) (lf 319495)) (node (lf 12550758539) (lf 6862972508620426952734) (lf 12550758539) (lf 12550758539)) (node (lf 4899528773) (lf 8486529206778466173004) (lf 4899528773) (lf 4899528773)) (node (lf 1941707) (lf 5682272792713718054926) (lf 1941707) (lf 1941707))) (node (node (lf 1187857) (lf 86870478815262) (lf 1187857) (lf 1187857)) (node (lf 62126769446929) (lf 810742495222071340) (lf 62126769446929) (lf 62126769446929)) (node (lf 100949364644900102929432590) (lf 1022420478901846028) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2023651) (lf 1153025968144105492) (lf 2023651) (lf 2023651))) (node (node (lf 10671579275) (lf 102263641604154) (lf 10671579275) (lf 10671579275)) (node (lf 1107986675349635222) (lf 963865985285799982) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 135804116066455) (lf 1022431475628900388) (lf 135804116066455) (lf 135804116066455)) (node (lf 1040507) (lf 792723700545093668) (lf 1040507) (lf 1040507))) (node (node (lf 12013854883) (lf 1135020364721520718) (lf 12013854883) (lf 12013854883)) (node (lf 69823350956091) (lf 963872581281824826) (lf 69823350956091) (lf 69823350956091)) (node (lf 1859779) (lf 124809468690524) (lf 1859779) (lf 1859779)) (node (lf 3326231) (lf 1153025970828460092) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1384581) (lf 3211625) (lf 1384581) (lf 1384581)) (node (lf 130304007577765) (lf 837756398552432670) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638012101) (lf 1135020364117311566) (lf 15638012101) (lf 15638012101)) (node (lf 7315693613) (lf 1153012773601722382) (lf 7315693613) (lf 7315693613))) (node (node (lf 936845489248256140) (lf 1144001175697211422) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12148170899) (lf 963864884700430380) (lf 12148170899) (lf 12148170899)) (node (lf 8781650092016033906830) (lf 1022420479036063758) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2072821) (lf 1153006177068728342) (lf 2072821) (lf 2072821))) (node (node (lf 761869) (lf 112159246352448) (lf 761869) (lf 761869)) (node (lf 94905178124558541550665754) (lf 1144009971320356910) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384921) (lf 1022431476434206768) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544902529118) (lf 1153025969352065062) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6641602578041397330052) (lf 125353251864672) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325151) (lf 112157702848576) (lf 17114325151) (lf 17114325151)) (node (lf 57731273252903) (lf 1153002877862707212) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457327) (lf 1153043563014766652) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 286739) (lf 3408193) (lf 1153049061109858372) (lf 286739)) (node (lf 7046766629) (lf 139647037456480) (lf 7046766629) (lf 7046766629)) (node (lf 1017924579749298371) (lf 138546787385408) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 62129454243913) (lf 7674674273965792755724) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13624369291) (lf 3187075) (lf 13624369291) (lf 13624369291)) (node (lf 25841409253391) (lf 927828392173748254) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132727140365) (lf 1135032458745249888) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523735087) (lf 8191291195521168441358) (lf 8523735087) (lf 8523735087))) (node (node (lf 10256777031044749778950) (lf 95666437881902) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 99517816152213) (lf 7896044228741662457902) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564237461) (lf 1022435872601735188) (lf 14564237461) (lf 14564237461)) (node (lf 2023655) (lf 1153035863883120662) (lf 2023655) (lf 2023655))) (node (node (lf 122606218076303) (lf 138547525812288) (lf 122606218076303) (lf 122606218076303)) (node (lf 33539064504365) (lf 927840486801653812) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364418639) (lf 140752723607612) (lf 69825364418639) (lf 69825364418639)) (node (lf 141304291885304) (lf 7674728336952530599984) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 1153043564356943952) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 1144050653720461432) (lf 3959791659) (lf 3959791659)) (node (lf 98531217785703672605851654) (lf 1144052852273938496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117020816129196200) (lf 8560226075896518934540) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 81604190059559036492267526) (lf 113258757996549) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781442908838841073806) (lf 9371981904228622581790) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1062962225558880396) (lf 9372063007504822370404) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974965) (lf 6789194534027151147028) (lf 974965) (lf 974965))) (node (node (lf 12416393367) (lf 963869285229969460) (lf 12416393367) (lf 12416393367)) (node (lf 12416508055) (lf 918829989012013102) (lf 12416508055) (lf 12416508055)) (node (lf 47834326425623) (lf 1022435873004388378) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641107641) (lf 1153025968546758682) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6510092319) (lf 1117004866834595916) (lf 6510092319) (lf 6510092319)) (node (lf 103916399665325) (lf 1026922976333267002) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510338137) (lf 1044959921408114758) (lf 6510338137) (lf 6510338137)) (node (lf 3293449) (lf 7674701319752812838968) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1368199) (lf 3490145) (lf 1368199) (lf 1368199)) (node (lf 33538393350157) (lf 7895990176750040891422) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436416069) (lf 1035940071998275660) (lf 5436416069) (lf 5436416069)) (node (lf 1958059) (lf 7010438366023221690382) (lf 1958059) (lf 1958059))) (node (node (lf 5435957263) (lf 963857190736281630) (lf 5435957263) (lf 5435957263)) (node (lf 97318524526737) (lf 9297996777246626889772) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912858267791) (lf 1022431474018287628) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007157) (lf 936830092528189460) (lf 2007157) (lf 2007157))) (node (node (lf 837756402512576650) (lf 102263507648570) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 66524816023605) (lf 1035923578652721198) (lf 66524816023605) (lf 66524816023605)) (node (lf 1108004270018969750) (lf 140752723410980) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 14020088513050675347516) (lf 7674701308757696561188) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 55528894308389) (lf 117654187327493) (lf 55528894308389) (lf 55528894308389)) (node (lf 34638576082975) (lf 1035930175722487866) (lf 34638576082975) (lf 34638576082975)) (node (lf 107598678076773038304280644) (lf 140752723886174) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326241) (lf 8191246184813662093372) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1646737) (lf 3539307) (lf 1646737) (lf 1646737)) (node (lf 103915460010125) (lf 927828389891932190) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 9150621001731984375886) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 1153018271159943182) (lf 16980484325) (lf 16980484325))) (node (node (lf 10134659219) (lf 94566925991980) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 1116987273641721900) (lf 12550824099) (lf 12550824099)) (node (lf 62128917192783) (lf 1022431474152505358) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007221) (lf 7010555464011580047382) (lf 2007221) (lf 2007221))) (node (node (lf 2080595991) (lf 113258757996608) (lf 2080595991) (lf 2080595991)) (node (lf 105016045559987) (lf 837768493180338228) (lf 105016045559987) (lf 105016045559987)) (node (lf 14966939803) (lf 1044959919931719728) (lf 14966939803) (lf 14966939803)) (node (lf 115457101795695841518534718) (lf 1153035864956862502) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1368103) (lf 126452763508832) (lf 1368103) (lf 1368103)) (node (lf 35738356260913) (lf 113256140750912) (lf 35738356260913) (lf 35738356260913)) (node (lf 131407277777063) (lf 8191029985643268849676) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309873) (lf 936853182272372798) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 1153035867104346182) (lf 1335429)) (node (lf 11342766245) (lf 1117018059967332359) (lf 11342766245) (lf 11342766245)) (node (lf 11953940561512800755716) (lf 1117018059967332416) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 62129454227529) (lf 846753701934104588) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5167751181) (lf 3416479) (lf 5167751181) (lf 5167751181)) (node (lf 91277957943850287122169870) (lf 963857189192777758) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947084) (lf 1135033558256894048) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911023) (lf 999877188910809102) (lf 16040911023) (lf 16040911023))) (node (node (lf 7895918115861830975622) (lf 1035923580733145134) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103915996881045) (lf 918829986595995694) (lf 103915996881045) (lf 103915996881045)) (node (lf 14497120404) (lf 140752723279892) (lf 14497120404) (lf 14497120404)) (node (lf 13872496543863466164312) (lf 1153043560464629782) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 122608365592727) (lf 139647037456448) (lf 122608365592727) (lf 122608365592727)) (node (lf 68723570860077) (lf 1035926877187604532) (lf 68723570860077) (lf 68723570860077)) (node (lf 14967038159) (lf 1044959920871243838) (lf 14967038159) (lf 14967038159)) (node (lf 17249042680) (lf 7969930285327948841008) (lf 17249042680) (lf 17249042680)))) (node (node (node (lf 565253) (lf 3293521) (lf 1153043564893814872) (lf 565253)) (node (lf 11745468587) (lf 7600833264370896437278) (lf 11745468587) (lf 11745468587)) (node (lf 127008023044291) (lf 9371873843126332932172) (lf 127008023044291) (lf 127008023044291)) (node (lf 893003) (lf 1044912086343974924) (lf 893003) (lf 893003))) (node (node (lf 113810124955787) (lf 774706006386376734) (lf 113810124955787) (lf 113810124955787)) (node (lf 1450033) (lf 783720897457799212) (lf 1450033) (lf 1450033)) (node (lf 52232238784583) (lf 1022395190134030348) (lf 52232238784583) (lf 52232238784583)) (node (lf 974947) (lf 792714904452071444) (lf 974947) (lf 974947))) (node (node (lf 14564139161) (lf 98964972896308) (lf 14564139161) (lf 14564139161)) (node (lf 12013854871) (lf 7896134300734210031662) (lf 12013854871) (lf 12013854871)) (node (lf 122610110881991) (lf 1022408385884373028) (lf 122610110881991) (lf 122610110881991)) (node (lf 136904835801273) (lf 999883785980575770) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 794641) (lf 963883578881130574) (lf 794641) (lf 794641)) (node (lf 103916332548268) (lf 1135009369000771642) (lf 103916332548268) (lf 103916332548268)) (node (lf 6510288977) (lf 1022439175163199568) (lf 6510288977) (lf 6510288977)) (node (lf 3162383) (lf 8560226100085774745656) (lf 3162383) (lf 3162383)))) (node (node (node (lf 598033) (lf 3424613) (lf 598033) (lf 598033)) (node (lf 90673421238057828838834188) (lf 9371729702649489375262) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047094345) (lf 9372081008709192351820) (lf 7047094345) (lf 7047094345)) (node (lf 1071986468854513834) (lf 7010456380421731205134) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 663569) (lf 86870479077406) (lf 663569) (lf 663569)) (node (lf 97318457409680) (lf 94564442964012) (lf 97318457409680) (lf 97318457409680)) (node (lf 122609439694991) (lf 1044959917515800588) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389566565) (lf 140747421220884) (lf 8389566565) (lf 8389566565))) (node (node (lf 761883) (lf 102263641997370) (lf 761883) (lf 761883)) (node (lf 12416622761) (lf 1144009971320225838) (lf 12416622761) (lf 12416622761)) (node (lf 66526963769431) (lf 936839988602601510) (lf 66526963769431) (lf 66526963769431)) (node (lf 141304224719037) (lf 8191291207615796346916) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88255274414891845003001860) (lf 1026938371845161046) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819325103) (lf 1144016568389992506) (lf 12819325103) (lf 12819325103)) (node (lf 134705812644005) (lf 8190993956846249820172) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162407) (lf 8191291220809935880252) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7379454317793767374980) (lf 3441009) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488486564) (lf 1035914782559436830) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980291) (lf 9298276019115222040654) (lf 13758980291) (lf 13758980291)) (node (lf 16980484269) (lf 8191201123528620867598) (lf 16980484269) (lf 16980484269))) (node (node (lf 12013723795) (lf 94567060471852) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286629) (lf 9371981911925203976236) (lf 33538930286629) (lf 33538930286629)) (node (lf 62128917192721) (lf 140752723230734) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147479) (lf 828744800982728726) (lf 8121147479) (lf 8121147479))) (node (node (lf 2080563215) (lf 9060483136) (lf 2080563215) (lf 2080563215)) (node (lf 105015911276699) (lf 963869282075672628) (lf 105015911276699) (lf 105015911276699)) (node (lf 14899822746) (lf 936849884207251512) (lf 14899822746) (lf 14899822746)) (node (lf 141304358887615) (lf 7674674293757002055728) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11745419427) (lf 8926396512) (lf 11745419427) (lf 11745419427)) (node (lf 4362592305) (lf 1135020364117164096) (lf 4362592305) (lf 4362592305)) (node (lf 135805189808295) (lf 693631314603229196) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178809) (lf 1153040264614051902) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 140750776664134) (lf 1335431)) (node (lf 11879653541) (lf 1144039658738401380) (lf 11879653541) (lf 11879653541)) (node (lf 13758963909) (lf 1117019159478976576) (lf 13758963909) (lf 13758963909)) (node (lf 136904835916005) (lf 7674701295563557027852) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 112711552868493) (lf 3539325) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524477583) (lf 86868935573534) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323589) (lf 139646433362016) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144045712428351662) (lf 675621314140225556) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 5972893719) (lf 1135002772535476270) (lf 5972893719) (lf 5972893719)) (node (lf 9002839869819446395028) (lf 1026916379263500334) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 1022435872735952918) (lf 1761367) (lf 1761367)) (node (lf 141303956299961) (lf 7674638252865355120666) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 999903581552459926) (lf 112159246516300) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 68723839311925) (lf 1144013269855109172) (lf 68723839311925) (lf 68723839311925)) (node (lf 14966972575) (lf 1022431477776384068) (lf 14966972575) (lf 14966972575)) (node (lf 3416479) (lf 1153035865627951152) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1613957) (lf 3178841) (lf 1153049062854688862) (lf 1613957)) (node (lf 11745452195) (lf 774706004842872862) (lf 11745452195) (lf 11745452195)) (node (lf 8486466154191170060422) (lf 112157703012428) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 614443) (lf 5534689832924518449166) (lf 614443) (lf 614443))) (node (node (lf 7600770206283894702214) (lf 810734803405406238) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 62126769446959) (lf 783720899605282860) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232104501263) (lf 1022407284762116108) (lf 52232104501263) (lf 52232104501263)) (node (lf 111830139851395718072385586) (lf 846758099980615700) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3959644171) (lf 1144013270325116980) (lf 3959644171) (lf 3959644171)) (node (lf 16577257623) (lf 927837188266770478) (lf 16577257623) (lf 16577257623)) (node (lf 119311441649815) (lf 1022421580024102948) (lf 119311441649815) (lf 119311441649815)) (node (lf 9187586568371679461560) (lf 7674593222366639472676) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2617548835) (lf 1026933973664432206) (lf 2617548835) (lf 2617548835)) (node (lf 138551150149804) (lf 918836586081779770) (lf 138551150149804) (lf 138551150149804)) (node (lf 843875) (lf 124809066020952) (lf 843875) (lf 843875)) (node (lf 3293461) (lf 1153049060304551992) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384583) (lf 3408231) (lf 1384583) (lf 1384583)) (node (lf 103915460059301) (lf 810734801861902366) (lf 103915460059301) (lf 103915460059301)) (node (lf 14564270279) (lf 9371909873022863589454) (lf 14564270279) (lf 14564270279)) (node (lf 7584194637) (lf 6493992582353198022670) (lf 7584194637) (lf 7584194637))) (node (node (lf 14026940559) (lf 86870479208478) (lf 14026940559) (lf 14026940559)) (node (lf 3959857203) (lf 1144008871808335916) (lf 3959857203) (lf 3959857203)) (node (lf 8191291231262545068174) (lf 1022407284896333838) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712114405) (lf 6936669408524805292054) (lf 16712114405) (lf 16712114405))) (node (node (lf 172045) (lf 1135009369739460666) (lf 172045) (lf 172045)) (node (lf 1116994424494424216) (lf 1035923579323858990) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 103972048137830297584074776) (lf 1022418282294476848) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 140754468896956) (lf 1153049058962374692) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 125906229436579) (lf 1117010364392734806) (lf 125906229436579) (lf 125906229436579)) (node (lf 140200551866543) (lf 927853678659469376) (lf 140200551866543) (lf 140200551866543)) (node (lf 8707908163813707907236) (lf 7010429357724455305228) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3440941) (lf 1153040264479834172) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9597722763) (lf 3359091) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 1144001175226941470) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695947) (lf 1117010363385905238) (lf 1695947) (lf 1695947)) (node (lf 7584211047) (lf 1153025967741452302) (lf 7584211047) (lf 7584211047))) (node (node (lf 10182836929063844724740) (lf 810743599364210734) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64324987297813) (lf 7527082325669036064814) (lf 64324987297813) (lf 64324987297813)) (node (lf 941365585509941392) (lf 1022408384810631188) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17114800375) (lf 1153024868766679062) (lf 17114800375) (lf 17114800375))) (node (node (lf 6375596047) (lf 126452897726528) (lf 6375596047) (lf 6375596047)) (node (lf 855787295844155546) (lf 98963563216948) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8389369933) (lf 140752723574840) (lf 8389369933) (lf 8389369933)) (node (lf 140203773386943) (lf 7674692308155511570480) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8486285992611741450374) (lf 136348502524000) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362543153) (lf 117655261069376) (lf 4362543153) (lf 4362543153)) (node (lf 9076843046387410583718) (lf 1153011673955860492) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309881) (lf 1153049060707205182) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 90119) (lf 3522875) (lf 8560226106682844512324) (lf 90119)) (node (lf 7046766631) (lf 139646433230853) (lf 7046766631) (lf 7046766631)) (node (lf 13356277955) (lf 126450683084864) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498697) (lf 7674638245168773726220) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11476787339) (lf 3424633) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994343) (lf 9371864810638310735902) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535388921869) (lf 1035953265466703968) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927759) (lf 1153030365788028942) (lf 7449927759) (lf 7449927759))) (node (node (lf 10256524826167014998022) (lf 918829990421299246) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 101716973740181) (lf 8486313017503677579310) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839151171) (lf 1022425976996937748) (lf 5839151171) (lf 5839151171)) (node (lf 17114783959) (lf 1153030366324899862) (lf 17114783959) (lf 17114783959))) (node (node (lf 105014032031895) (lf 138546787123205) (lf 105014032031895) (lf 105014032031895)) (node (lf 35738222026797) (lf 918833286473154612) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825498701903) (lf 124807186972732) (lf 69825498701903) (lf 69825498701903)) (node (lf 1148553160883421374) (lf 855780692398161968) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1335443) (lf 3457357) (lf 1153040265822011472) (lf 1335443)) (node (lf 15637881001) (lf 139646903238768) (lf 15637881001) (lf 15637881001)) (node (lf 56630151012419) (lf 139646433361984) (lf 56630151012419) (lf 56630151012419)) (node (lf 1117020816129425576) (lf 1153030365653811212) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 918828891648401540) (lf 3473791) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015105872015) (lf 9150611968144450551838) (lf 105015105872015) (lf 105015105872015)) (node (lf 936861435992506508) (lf 9298194966416557129828) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13577312605488510795824) (lf 693635712649740308) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 729113) (lf 98965106720820) (lf 729113) (lf 729113)) (node (lf 12819308711) (lf 7600977388355065577518) (lf 12819308711) (lf 12819308711)) (node (lf 65427317923927) (lf 1022413882771505178) (lf 65427317923927) (lf 65427317923927)) (node (lf 141303956283577) (lf 8191201130125690634266) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 794655) (lf 112159112429644) (lf 794655) (lf 794655)) (node (lf 68723570810925) (lf 927843783054721082) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699514015) (lf 1022435875957178438) (lf 140202699514015) (lf 140202699514015)) (node (lf 3211529) (lf 1153049059767681072) (lf 3211529) (lf 3211529)))) (node (node (node (lf 581639) (lf 3408225) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 783713200876404766) (lf 1417261) (lf 1417261)) (node (lf 5436416071) (lf 1026932872743518284) (lf 5436416071) (lf 5436416071)) (node (lf 1941675) (lf 6124994650483552600078) (lf 1941675) (lf 1941675))) (node (node (lf 1140973581) (lf 918821194462494750) (lf 1140973581) (lf 1140973581)) (node (lf 91880723694654925561987088) (lf 9297969755648862617644) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 100949364644899552838074382) (lf 1022421578413490188) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023603) (lf 7674728321559367811092) (lf 2023603) (lf 2023603))) (node (node (lf 12550660251) (lf 918836587625283642) (lf 12550660251) (lf 12550660251)) (node (lf 1107989974287171734) (lf 9298122879135705120814) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1108007568621101254) (lf 936838890701586468) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1007675) (lf 1153018272636338212) (lf 1007675) (lf 1007675))) (node (node (lf 8338730055520019054755) (lf 1135020364855738446) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738356146207) (lf 963872582355566650) (lf 35738356146207) (lf 35738356146207)) (node (lf 1859747) (lf 127558583386204) (lf 1859747) (lf 1859747)) (node (lf 3391773) (lf 882808887232200764) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1646725) (lf 3359083) (lf 1646725) (lf 1646725)) (node (lf 103915728511117) (lf 837756399626174494) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564335817) (lf 1144027563506270286) (lf 14564335817) (lf 14564335817)) (node (lf 8389501005) (lf 7010555459613533536270) (lf 8389501005) (lf 8389501005))) (node (node (lf 1204243) (lf 1144001175831429150) (lf 1204243) (lf 1204243)) (node (lf 1532083) (lf 963864885774172204) (lf 1532083) (lf 1532083)) (node (lf 1712209) (lf 1022421578547707918) (lf 1712209) (lf 1712209)) (node (lf 16980549813) (lf 7674584207470803320854) (lf 16980549813) (lf 16980549813))) (node (node (lf 761917) (lf 113254932676613) (lf 761917) (lf 761917)) (node (lf 94905178124558541550600218) (lf 9372062977818008420398) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711885001) (lf 936845487771353136) (lf 16711885001) (lf 16711885001)) (node (lf 14093884496544902529086) (lf 7674728331454972461094) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8412490009117514285188) (lf 125351037239303) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200551768223) (lf 1135019264605519936) (lf 140200551768223) (lf 140200551768223)) (node (lf 108203214782563847118798918) (lf 6936651388628737638412) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178801) (lf 1153049060572987452) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 7969930297422576746566) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 1035953267547095140) (lf 3825606697) (lf 3825606697)) (node (lf 1613893) (lf 139646433230912) (lf 1613893) (lf 1613893)) (node (lf 62129454243881) (lf 7010609501709550452748) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637770743823) (lf 9371873817837565493278) (lf 34637770743823) (lf 34637770743823)) (node (lf 51132458639373) (lf 1144039658134208608) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449731119) (lf 1153035863346249742) (lf 7449731119) (lf 7449731119))) (node (node (lf 10671546515) (lf 95666572099630) (lf 10671546515) (lf 10671546515)) (node (lf 103916265447589) (lf 837765194645454894) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443449493) (lf 124804502618132) (lf 16443449493) (lf 16443449493)) (node (lf 2023639) (lf 1153040261929697302) (lf 2023639) (lf 2023639))) (node (node (lf 122608365592731) (lf 139646432968709) (lf 122608365592731) (lf 122608365592731)) (node (lf 4094124085) (lf 9371873829932193398836) (lf 4094124085) (lf 4094124085)) (node (lf 52232641437727) (lf 1022425979815510078) (lf 52232641437727) (lf 52232641437727)) (node (lf 141304291885304) (lf 882802290162434096) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 106501) (lf 3490127) (lf 1153049061915164752) (lf 106501)) (node (lf 3959808043) (lf 1144052852743716988) (lf 3959808043) (lf 3959808043)) (node (lf 98531217821732469624815622) (lf 927853679867445324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117020815994978472) (lf 1153035863212032012) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 81605370651179753903570950) (lf 125353386082309) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8781505959783715651726) (lf 1144001175227334686) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1062963875027648652) (lf 9298276032309361573990) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 958563) (lf 6936768486617095995412) (lf 958563) (lf 958563))) (node (node (lf 14563877015) (lf 98964972765236) (lf 14563877015) (lf 14563877015)) (node (lf 16577405095) (lf 9150503890549486485550) (lf 16577405095) (lf 16577405095)) (node (lf 52232641372183) (lf 124804905271322) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303956185305) (lf 936833391063072794) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 532505) (lf 1135019265209892940) (lf 532505) (lf 532505)) (node (lf 139100906021045) (lf 1035930175722225722) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510338129) (lf 140752723689542) (lf 6510338129) (lf 6510338129)) (node (lf 3326217) (lf 1153025970560024632) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1630343) (lf 3514795) (lf 1630343) (lf 1630343)) (node (lf 33538124849165) (lf 783713203023888414) (lf 33538124849165) (lf 33538124849165)) (node (lf 5973286981) (lf 9150621000632472748108) (lf 5973286981) (lf 5973286981)) (node (lf 1859787) (lf 8191029986742780477454) (lf 1859787) (lf 1859787))) (node (node (lf 139277) (lf 86867861291013) (lf 139277) (lf 139277)) (node (lf 797232803100295312) (lf 918828887084367916) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 131406606508239) (lf 1022435872064864268) (lf 131406606508239) (lf 131406606508239)) (node (lf 8389599349) (lf 8191291198819703324692) (lf 8389599349) (lf 8389599349))) (node (node (lf 221205) (lf 102263641866298) (lf 221205) (lf 221205)) (node (lf 11511056563710483300376) (lf 95665028595758) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1108007568553853078) (lf 1022413883576811558) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 14020088513050675216444) (lf 7674728330355460833316) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 55528894341157) (lf 117656670437462) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216705583) (lf 102262098362426) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304280612) (lf 140753059471464) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178789) (lf 1153030368875036732) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1384601) (lf 3285391) (lf 1384601) (lf 1384601)) (node (lf 130304812884133) (lf 963857187447767070) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302231115) (lf 9371981930616901648462) (lf 5302231115) (lf 5302231115)) (node (lf 15906676941) (lf 7674674275065304383502) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403094675) (lf 94567060209708) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 1135001672419639340) (lf 12550824083) (lf 12550824083)) (node (lf 62127843434513) (lf 1022435872199081998) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023543) (lf 8191147084731138834454) (lf 2023543) (lf 2023543))) (node (node (lf 2080595983) (lf 6442975237) (lf 2080595983) (lf 2080595983)) (node (lf 105016045559963) (lf 9297996781644673400884) (lf 105016045559963) (lf 105016045559963)) (node (lf 1818826) (lf 140752723509296) (lf 1818826) (lf 1818826)) (node (lf 141304358953183) (lf 1153040263003439142) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10846892702916925472774) (lf 126450683084807) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 4362592317) (lf 1035941170838618176) (lf 4362592317) (lf 4362592317)) (node (lf 135805324288199) (lf 1153003977374351372) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375413) (lf 8560226103384309628990) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 8191327255104513048646) (lf 1597573)) (node (lf 11879653543) (lf 1135032459349426276) (lf 11879653543) (lf 11879653543)) (node (lf 13758931139) (lf 1135032458745249856) (lf 13758931139) (lf 13758931139)) (node (lf 62129454227497) (lf 8191201122429109239820) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 81000834017446539126980612) (lf 3441021) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015240155307) (lf 9371909846634584522782) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912724082885) (lf 1144040757645852768) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718415) (lf 140747018567694) (lf 17114718415) (lf 17114718415))) (node (node (lf 1677910037) (lf 1035923580867362862) (lf 1677910037) (lf 1677910037)) (node (lf 134702322458773) (lf 927837185984954414) (lf 134702322458773) (lf 134702322458773)) (node (lf 16376332436) (lf 1022418280549646358) (lf 16376332436) (lf 16376332436)) (node (lf 13872496543863466164280) (lf 1153049058022850582) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 122608365592719) (lf 927853682350473292) (lf 122608365592719) (lf 122608365592719)) (node (lf 8389107771) (lf 98963563479092) (lf 8389107771) (lf 8389107771)) (node (lf 17114587351) (lf 140750239850558) (lf 17114587351) (lf 17114587351)) (node (lf 3162371) (lf 936845485690978352) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1155205) (lf 3342673) (lf 1153049062452035672) (lf 1155205)) (node (lf 11611234467) (lf 7895981169550786134046) (lf 11611234467) (lf 11611234467)) (node (lf 127008023109831) (lf 963882476886474828) (lf 127008023109831) (lf 127008023109831)) (node (lf 892971) (lf 140746884349964) (lf 892971) (lf 892971))) (node (node (lf 113811198697611) (lf 783713205506916382) (lf 113811198697611) (lf 113811198697611)) (node (lf 35737416622125) (lf 7527055302971760164908) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535523106831) (lf 1022398488668962828) (lf 44535523106831) (lf 44535523106831)) (node (lf 974899) (lf 1153018271562596372) (lf 974899) (lf 974899))) (node (node (lf 1269787) (lf 1116991671687872519) (lf 1269787) (lf 1269787)) (node (lf 12819161239) (lf 927837187193028654) (lf 12819161239) (lf 12819161239)) (node (lf 135804653084887) (lf 1022413883442593828) (lf 135804653084887) (lf 135804653084887)) (node (lf 9445854497302812360920) (lf 140747823874074) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 794689) (lf 963883579015348302) (lf 794689) (lf 794689)) (node (lf 138551150198964) (lf 1144016568389730362) (lf 138551150198964) (lf 138551150198964)) (node (lf 12986944728738600517712) (lf 1044959922079203408) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244303) (lf 1153035866164822072) (lf 3244303) (lf 3244303)))) (node (node (node (lf 79791760605869320014184452) (lf 3457381) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390292645) (lf 810734798640676894) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047159881) (lf 963883576398102606) (lf 7047159881) (lf 7047159881)) (node (lf 1941613) (lf 8191048001141289992206) (lf 1941613) (lf 1941613))) (node (node (lf 5436219409) (lf 1026907585519583262) (lf 5436219409) (lf 5436219409)) (node (lf 97318457376912) (lf 1026915279751872556) (lf 97318457376912) (lf 97318457376912)) (node (lf 122609439662223) (lf 1022398488803180558) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389566517) (lf 1153043560330412052) (lf 8389566517) (lf 8389566517))) (node (node (lf 1812111373) (lf 1116994971095728186) (lf 1812111373) (lf 1812111373)) (node (lf 12416622745) (lf 8486529190285791756334) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348761) (lf 1022431475763118118) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304224653501) (lf 1153035864822644772) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88255274414894044227608580) (lf 1035945571099918422) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819325087) (lf 1144016568390123578) (lf 12819325087) (lf 12819325087)) (node (lf 128108474179749) (lf 5682263784414951669772) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309863) (lf 1153035866433257532) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1138699) (lf 3457393) (lf 1138699) (lf 1138699)) (node (lf 8707655931444491223180) (lf 86868935311390) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679563) (lf 1026938369496318038) (lf 1679563) (lf 1679563)) (node (lf 15906480301) (lf 1153024868229808142) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013756563) (lf 1026915281966759980) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286613) (lf 1144008871808729132) (lf 33538930286613) (lf 33538930286613)) (node (lf 101553310987325458780586000) (lf 1022399588717477908) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800679) (lf 1153022669743390742) (lf 8523800679) (lf 8523800679))) (node (node (lf 4228112407) (lf 125353251864640) (lf 4228112407) (lf 4228112407)) (node (lf 105015911211163) (lf 98962489475124) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725987057741) (lf 1022431476971077688) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304358756543) (lf 828759094633889840) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 127005338427555) (lf 7516979207) (lf 127005338427555) (lf 127005338427555)) (node (lf 35738222010417) (lf 1144027563506122816) (lf 35738222010417) (lf 35738222010417)) (node (lf 9076870068535266394310) (lf 8191048000041778364428) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211577) (lf 1044939574134669374) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 1153043563685855302) (lf 1597575)) (node (lf 12416524453) (lf 1135033558861054054) (lf 12416524453) (lf 12416524453)) (node (lf 15369609413) (lf 1135033558256894016) (lf 15369609413) (lf 15369609413)) (node (lf 128108608659657) (lf 855760901188861964) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 774698310208405636) (lf 3359103) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403519221927) (lf 1116979577060327454) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724033677) (lf 1135043453861691488) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129454063665) (lf 1153003977911222292) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 204821) (lf 1144009971790233646) (lf 204821) (lf 204821)) (node (lf 9002857884217955877012) (lf 95665028333614) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232775721043) (lf 124804636835862) (lf 52232775721043) (lf 52232775721043)) (node (lf 136905775456473) (lf 8191147086930162090010) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 999903581552459918) (lf 1026932874152804428) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575917) (lf 9371972909123995729972) (lf 4362575917) (lf 4362575917)) (node (lf 17114587295) (lf 124807723843652) (lf 17114587295) (lf 17114587295)) (node (lf 3514795) (lf 8191327243009885143088) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3277145) (lf 1105927) (lf 1105927)) (node (lf 12550791339) (lf 9297933719155262193694) (lf 12550791339) (lf 12550791339)) (node (lf 8486466157489772093574) (lf 1117004865827766348) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 109412288176133264657432618) (lf 7674512145478718750734) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7600842263877932630150) (lf 837756401035460638) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695688721) (lf 8412499018511429255212) (lf 62125695688721) (lf 62125695688721)) (node (lf 100949364644900102929465414) (lf 1022408384273760268) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023669) (lf 1153024868632461332) (lf 2023669) (lf 2023669))) (node (node (lf 102815008776339) (lf 102258876825605) (lf 102815008776339) (lf 102815008776339)) (node (lf 855785096216887446) (lf 9298086850338686091310) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 135804250415255) (lf 1022424878559035428) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854497302006923448) (lf 6789194542823244169252) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 11208532131) (lf 1035941173053407310) (lf 11208532131) (lf 11208532131)) (node (lf 1564735) (lf 9298077849736501100602) (lf 1564735) (lf 1564735)) (node (lf 811075) (lf 1022439175700070488) (lf 811075) (lf 811075)) (node (lf 3162391) (lf 7674701321951836094524) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1646727) (lf 3424615) (lf 1646727) (lf 1646727)) (node (lf 103915460059277) (lf 9297969747952281223198) (lf 103915460059277) (lf 103915460059277)) (node (lf 15638012103) (lf 1026933971449806926) (lf 15638012103) (lf 15638012103)) (node (lf 7584194605) (lf 7674584203072756809742) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456909) (lf 1116979578067157022) (lf 11879456909) (lf 11879456909)) (node (lf 1482931) (lf 918828889500385324) (lf 1482931) (lf 1482931)) (node (lf 8781587041621250719886) (lf 1022408384407977998) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2040053) (lf 7010456384819777716246) (lf 2040053) (lf 2040053))) (node (node (lf 499733) (lf 1144016568994218042) (lf 499733) (lf 499733)) (node (lf 1531963) (lf 9150620984139798331438) (lf 1531963) (lf 1531963)) (node (lf 12691900407449987383320) (lf 1022421580829409328) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 140754468831420) (lf 1153018272770555942) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 99517413531813) (lf 1135024762902249558) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551866527) (lf 963882476215304256) (lf 140200551866527) (lf 140200551866527)) (node (lf 9003056068993060733092) (lf 7674512144379207122956) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457325) (lf 999902477678247996) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10403029131) (lf 3424627) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 7600977379558972555294) (lf 1433647) (lf 1433647)) (node (lf 13893197963) (lf 1135024762163822678) (lf 13893197963) (lf 13893197963)) (node (lf 8523751535) (lf 7305793436785970806798) (lf 8523751535) (lf 8523751535))) (node (node (lf 12147925139) (lf 810743599498428462) (lf 12147925139) (lf 12147925139)) (node (lf 93091568025198314593337380) (lf 7600869301964008489006) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 941365585509941392) (lf 1022413882368851988) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16712130791) (lf 8191210135125922136086) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375858207) (lf 8926396480) (lf 6375858207) (lf 6375858207)) (node (lf 846779546229620890) (lf 1116991671687970868) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1826911) (lf 1022424880169648188) (lf 1826911) (lf 1826911)) (node (lf 1153061708850118878) (lf 846773493143404592) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1384489) (lf 138546787385349) (lf 1384489) (lf 1384489)) (node (lf 11806208975238779568176) (lf 1117010363385823296) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9076870067985174806694) (lf 7674593209172499939340) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359035) (lf 7674737355146901635140) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286731) (lf 3350935) (lf 1153035866970128452) (lf 286731)) (node (lf 3288670245) (lf 139646903238752) (lf 3288670245) (lf 3288670245)) (node (lf 13624713411) (lf 7516979264) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498665) (lf 792710506405560332) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13624270987) (lf 3449251) (lf 13624270987) (lf 13624270987)) (node (lf 26941189316623) (lf 7896134291938117009438) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132727140421) (lf 125351842578528) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449927727) (lf 7969930266636251168782) (lf 7449927727) (lf 7449927727))) (node (node (lf 84023517438318590189256710) (lf 927837189676056622) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103915996995749) (lf 837765192497971246) (lf 103915996995749) (lf 103915996995749)) (node (lf 5839151123) (lf 936830092997951508) (lf 5839151123) (lf 5839151123)) (node (lf 2089207) (lf 936831192039817238) (lf 2089207) (lf 2089207))) (node (node (lf 122606218076311) (lf 138547391594560) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362575931) (lf 918833287546896436) (lf 4362575931) (lf 4362575931)) (node (lf 53332689936415) (lf 1044959920737026108) (lf 53332689936415) (lf 53332689936415)) (node (lf 141304359002361) (lf 8191210149419573297200) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1597587) (lf 3359055) (lf 999913472794525776) (lf 1597587)) (node (lf 1400875) (lf 139647037456496) (lf 1400875) (lf 1400875)) (node (lf 56630687948871) (lf 1135043453861691456) (lf 56630687948871) (lf 56630687948871)) (node (lf 1049465172316979368) (lf 936825694481678348) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 7010555477762724118670) (lf 1035914783230836766) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707800064226900869260) (lf 9371981942711529554020) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488242360368) (lf 1153006176934510612) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5973155865) (lf 927840488210939956) (lf 5973155865) (lf 5973155865)) (node (lf 12819308695) (lf 918829987938271278) (lf 12819308695) (lf 12819308695)) (node (lf 52232775720983) (lf 1022418280818081818) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905641238745) (lf 1153024869035114522) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6509813785) (lf 112159246647372) (lf 6509813785) (lf 6509813785)) (node (lf 8389107765) (lf 963872580610555962) (lf 8389107765) (lf 8389107765)) (node (lf 1144036915261587614) (lf 124807858061382) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3227913) (lf 7674692312553558081592) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1171591) (lf 3440993) (lf 1171591) (lf 1171591)) (node (lf 33538393350181) (lf 7527055295275178770462) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973286983) (lf 9150611993433217990732) (lf 5973286983) (lf 5973286983)) (node (lf 1958115) (lf 6493929531958414721038) (lf 1958115) (lf 1958115))) (node (node (lf 139279) (lf 927828393583034398) (lf 139279) (lf 139279)) (node (lf 91882494649641645491191824) (lf 837764092986343468) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122609573945547) (lf 1022424876948422668) (lf 122609573945547) (lf 122609573945547)) (node (lf 1859763) (lf 7674737328758622568468) (lf 1859763) (lf 1859763))) (node (node (lf 12550627475) (lf 927843786880041018) (lf 12550627475) (lf 12550627475)) (node (lf 1107989973884518550) (lf 9371909855430677545006) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 999917878962077846) (lf 124805576359972) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2072701) (lf 828752497564123172) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 1144027563976278094) (lf 1351717) (lf 1351717)) (node (lf 69823350956079) (lf 9298122885732774887482) (lf 69823350956079) (lf 69823350956079)) (node (lf 1876069) (lf 17181728860) (lf 1876069) (lf 1876069)) (node (lf 3211553) (lf 1153029269363392572) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1253521) (lf 3391851) (lf 1253521) (lf 1253521)) (node (lf 130304812916909) (lf 9297996769550045495326) (lf 130304812916909) (lf 130304812916909)) (node (lf 15638077641) (lf 9150611994532729618510) (lf 15638077641) (lf 15638077641)) (node (lf 8389500973) (lf 7674638246268285353998) (lf 8389500973) (lf 8389500973))) (node (node (lf 1543675923) (lf 783720902088310828) (lf 1543675923) (lf 1543675923)) (node (lf 1466531) (lf 1026915279752134700) (lf 1466531) (lf 1466531)) (node (lf 53331750412365) (lf 1022425976594284558) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007269) (lf 1153012774138593302) (lf 2007269) (lf 2007269))) (node (node (lf 10478164998019837231116) (lf 113258623778880) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 94905178115550791936065562) (lf 9372080992216517935150) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711884953) (lf 1022435874480783408) (lf 16711884953) (lf 16711884953)) (node (lf 14093884496544902398014) (lf 1153030367398641702) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8412526037914533249156) (lf 125353386082400) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1144019321196232862) (lf 1144026463994478656) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 108203214782563847118798886) (lf 7674521151578461880332) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211569) (lf 1153030369009254462) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 936857580318883910) (lf 1138821)) (node (lf 7046832169) (lf 1035953267681312868) (lf 7046832169) (lf 7046832169)) (node (lf 11953832472922519257092) (lf 1035953265466703936) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500754985) (lf 7305757406889440149516) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 34637770711055) (lf 963857188119035934) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947140) (lf 126451354222688) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718439) (lf 8191327224318187470862) (lf 17114718439) (lf 17114718439))) (node (node (lf 14429642899) (lf 1026916381478387758) (lf 14429642899) (lf 14429642899)) (node (lf 103916265447573) (lf 8412553062806469427246) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443285653) (lf 1022439171136667668) (lf 16443285653) (lf 16443285653)) (node (lf 2039929) (lf 140747555438614) (lf 2039929) (lf 2039929))) (node (node (lf 105014031999119) (lf 139646903238720) (lf 105014031999119) (lf 105014031999119)) (node (lf 68723570860085) (lf 963869282746941492) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364418591) (lf 936853182742134846) (lf 69825364418591) (lf 69825364418591)) (node (lf 17249059068) (lf 1153029268558086192) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 172037) (lf 3211601) (lf 999917870841036888) (lf 172037)) (node (lf 3959775267) (lf 6420241643651337650206) (lf 3959775267) (lf 3959775267)) (node (lf 118211393151171) (lf 8412643151291691417676) (lf 118211393151171) (lf 118211393151171)) (node (lf 909421) (lf 1153040261258608652) (lf 909421) (lf 909421))) (node (node (lf 81605370723237347941498886) (lf 126452897726469) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959783715618958) (lf 9372062969021915398174) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1695823) (lf 9372063008604333998182) (lf 1695823) (lf 1695823)) (node (lf 958547) (lf 7010555462912068419604) (lf 958547) (lf 958547))) (node (node (lf 12416393365) (lf 98965106982964) (lf 12416393365) (lf 12416393365)) (node (lf 16577405079) (lf 9298077843139431333934) (lf 16577405079) (lf 16577405079)) (node (lf 103367511432038939215151174) (lf 1044959918455324698) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956185273) (lf 8191291202118238208026) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 794649) (lf 1135019265344110668) (lf 794649) (lf 794649)) (node (lf 139100906021037) (lf 102262098100282) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510321753) (lf 1022435876628267088) (lf 6510321753) (lf 6510321753)) (node (lf 3195149) (lf 7674728341350577111096) (lf 3195149) (lf 3195149)))) (node (node (node (lf 204817) (lf 3375461) (lf 204817) (lf 204817)) (node (lf 90673421238059478307651620) (lf 8412499010814847860766) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047028805) (lf 9371981929517390020684) (lf 7047028805) (lf 7047028805)) (node (lf 1859755) (lf 1153003977508569102) (lf 1859755) (lf 1859755))) (node (node (lf 3288473613) (lf 86870344859678) (lf 3288473613) (lf 3288473613)) (node (lf 97318457409704) (lf 927836086473326636) (lf 97318457409704) (lf 97318457409704)) (node (lf 122609573945487) (lf 124803965747212) (lf 122609573945487) (lf 122609573945487)) (node (lf 8121131109) (lf 1153035863748902932) (lf 8121131109) (lf 8121131109))) (node (node (lf 221197) (lf 1026922978682372154) (lf 221197) (lf 221197)) (node (lf 11511308769138242289688) (lf 1116988373153349678) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1777753) (lf 1022424878693253158) (lf 1777753) (lf 1777753)) (node (lf 14020088513050138345532) (lf 7674737337554715590692) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88253503491431971867082756) (lf 117654187327495) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216705567) (lf 1116994970223116346) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076771388835266596) (lf 6936615359831718608908) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195173) (lf 7969930291925018607676) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646745) (lf 3375473) (lf 1646745) (lf 1646745)) (node (lf 130304812884109) (lf 86867861569566) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302214667) (lf 1135020364117442638) (lf 5302214667) (lf 5302214667)) (node (lf 15906676909) (lf 1153022669206519822) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013707411) (lf 927836090164428844) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 1144008871808598060) (lf 1482805) (lf 1482805)) (node (lf 62128917192781) (lf 124804099964942) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523817079) (lf 1153018271696814102) (lf 8523817079) (lf 8523817079))) (node (node (lf 4228112411) (lf 8926265408) (lf 4228112411) (lf 4228112411)) (node (lf 103916399648923) (lf 918833285130879028) (lf 103916399648923) (lf 103916399648923)) (node (lf 1818778) (lf 1022420481854636088) (lf 1818778) (lf 1818778)) (node (lf 141304358953151) (lf 1153049059096592422) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10847144904496058220550) (lf 126452897726560) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 35738356228145) (lf 113257214492736) (lf 35738356228145) (lf 35738356228145)) (node (lf 128108608413863) (lf 6936669403027247153164) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424565) (lf 1153035866567475262) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 1153040265150922822) (lf 1138823)) (node (lf 12416524455) (lf 1135032459483644004) (lf 12416524455) (lf 12416524455)) (node (lf 125907840311491) (lf 1144039658134208576) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500738601) (lf 8560136003903971360780) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 95117487743115) (lf 3473789) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318524510351) (lf 1026907583170740254) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724082829) (lf 136347495825504) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718383) (lf 1153043559927758862) (lf 17114718383) (lf 17114718383))) (node (node (lf 204823) (lf 95666438012974) (lf 204823) (lf 204823)) (node (lf 9002857885867424759972) (lf 963865983540789294) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134154915709076) (lf 1022425977131155478) (lf 134154915709076) (lf 134154915709076)) (node (lf 13872496543863466033208) (lf 1153012774407028762) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 855771350710796430) (lf 927853682484691020) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738221977645) (lf 1116991671688233012) (lf 35738221977645) (lf 35738221977645)) (node (lf 14967038111) (lf 140752723623998) (lf 14967038111) (lf 14967038111)) (node (lf 3195139) (lf 8191291214212866113584) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1220741) (lf 3424599) (lf 140752387293276) (lf 1220741)) (node (lf 12550774955) (lf 774706003769131038) (lf 12550774955) (lf 12550774955)) (node (lf 7896134315035445444742) (lf 1026932871938179148) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909355) (lf 1153043559793541132) (lf 909355) (lf 909355))) (node (node (lf 113811198828687) (lf 783713205641134110) (lf 113811198828687) (lf 113811198828687)) (node (lf 62125695688749) (lf 7600842279266732589100) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232238784527) (lf 1022399588180606988) (lf 52232238784527) (lf 52232238784527)) (node (lf 811091) (lf 7969822183543728963604) (lf 811091) (lf 811091))) (node (node (lf 3959676955) (lf 1135006071070359604) (lf 3959676955) (lf 3959676955)) (node (lf 16577454247) (lf 8412643134799017001006) (lf 16577454247) (lf 16577454247)) (node (lf 122610110881943) (lf 1022418281489170468) (lf 122610110881943) (lf 122610110881943)) (node (lf 9445854497302812360888) (lf 1153043560733065242) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10625756967207314849808) (lf 113258623926350) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 138551150198956) (lf 7600977394952135344186) (lf 138551150198956) (lf 138551150198956)) (node (lf 1859683) (lf 140751447810128) (lf 1859683) (lf 1859683)) (node (lf 3293455) (lf 1044936275599786040) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1187975) (lf 3539301) (lf 1187975) (lf 1187975)) (node (lf 103915728511147) (lf 7527082316872943042590) (lf 103915728511147) (lf 103915728511147)) (node (lf 13490512069) (lf 963883577471844430) (lf 13490512069) (lf 13490512069)) (node (lf 7584194661) (lf 8559982882616152113166) (lf 7584194661) (lf 7584194661))) (node (node (lf 9731956877) (lf 1035914784774340638) (lf 9731956877) (lf 9731956877)) (node (lf 97318323159184) (lf 1035922479140831276) (lf 97318323159184) (lf 97318323159184)) (node (lf 131406606491791) (lf 1022399588314824718) (lf 131406606491791) (lf 131406606491791)) (node (lf 7852564533) (lf 1153049057888632852) (lf 7852564533) (lf 7852564533))) (node (node (lf 6241345557) (lf 1116994971229945914) (lf 6241345557) (lf 6241345557)) (node (lf 16711622837) (lf 1026916380069101614) (lf 16711622837) (lf 16711622837)) (node (lf 12691792317210438467608) (lf 124805710577702) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 140754468897004) (lf 1153040262869221412) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 99517413499043) (lf 117656670568534) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325179) (lf 9298276008120105762874) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229124) (lf 6493920523659648335884) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375405) (lf 972880879779774524) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1006739467) (lf 3482023) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 1116979577060065310) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 1035945568885276758) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413527748780) (lf 7674701296663068655630) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 801725406134829203) (lf 94566926385196) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 31339638464533) (lf 6862999539014284247086) (lf 31339638464533) (lf 31339638464533)) (node (lf 101553901350691461164236816) (lf 1022401787740766228) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523800663) (lf 7010609507207108591638) (lf 8523800663) (lf 8523800663))) (node (node (lf 6375596055) (lf 125353386082368) (lf 6375596055) (lf 6375596055)) (node (lf 855787295844221098) (lf 1026919677798383668) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6510321741) (lf 124806918537272) (lf 6510321741) (lf 6510321741)) (node (lf 140204310388959) (lf 1153022671488221232) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 15503515811) (lf 9060614240) (lf 15503515811) (lf 15503515811)) (node (lf 4362575929) (lf 117654187327552) (lf 4362575929) (lf 4362575929)) (node (lf 9076870068535266394278) (lf 1153006176397639692) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227961) (lf 140750239793214) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1204363) (lf 3293511) (lf 1153049061244076102) (lf 1204363)) (node (lf 15637749925) (lf 1135033558995271782) (lf 15637749925) (lf 15637749925)) (node (lf 8412634141899923931268) (lf 1144040757645852736) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835899593) (lf 1153025967607234572) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918813498284261508) (lf 3383707) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015240155279) (lf 1134993975838244894) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323533) (lf 1144050653250650208) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312605488510992464) (lf 6493947549655459119124) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825410069) (lf 837768495797583924) (lf 3825410069) (lf 3825410069)) (node (lf 12819308723) (lf 1116988373153087534) (lf 12819308723) (lf 12819308723)) (node (lf 48934106587207) (lf 1022439171270885398) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775456441) (lf 1153018271965249562) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 999903581552427150) (lf 1026932874287022156) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 68723839311917) (lf 9371981916323250487348) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202699579599) (lf 1044959921273897028) (lf 140202699579599) (lf 140202699579599)) (node (lf 3547567) (lf 1153040263674527792) (lf 3547567) (lf 3547567)))) (node (node (node (lf 122887) (lf 3342681) (lf 122887) (lf 122887)) (node (lf 11745452171) (lf 9371720695450234617886) (lf 11745452171) (lf 11745452171)) (node (lf 8486466157489704943750) (lf 1135019264605683788) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958125) (lf 8191020979543525720078) (lf 1958125) (lf 1958125))) (node (node (lf 7600842271574581174406) (lf 837756401169678366) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 62126769446957) (lf 9371729710346070769708) (lf 62126769446957) (lf 62126769446957)) (node (lf 100949364581849158054887438) (lf 1022413881831981068) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2007267) (lf 7674701299961603538964) (lf 2007267) (lf 2007267))) (node (node (lf 10671579283) (lf 102263507386426) (lf 10671579283) (lf 10671579283)) (node (lf 1107989974287270054) (lf 9371873826633658515502) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 135804653068487) (lf 1022425978070679588) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445854496202495295672) (lf 6936768495413189017636) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 11476967587) (lf 113258624057422) (lf 11476967587) (lf 11476967587)) (node (lf 35738356244527) (lf 927843784262795322) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876195) (lf 1044959922616074328) (lf 1876195) (lf 1876195)) (node (lf 3227927) (lf 855787289467928636) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1187973) (lf 3457383) (lf 1187973) (lf 1187973)) (node (lf 103915728511141) (lf 837756396404949022) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399365) (lf 113257214640206) (lf 14027399365) (lf 14027399365)) (node (lf 8389501029) (lf 1153011674090078222) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940557) (lf 1134993976442454046) (lf 14026940557) (lf 14026940557)) (node (lf 12550840499) (lf 9371864818334892130348) (lf 12550840499) (lf 12550840499)) (node (lf 8781650092566125297806) (lf 1022413881966198798) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16712114357) (lf 7674539171474529533974) (lf 16712114357) (lf 16712114357))) (node (node (lf 761877) (lf 112155286831109) (lf 761877) (lf 761877)) (node (lf 34638710399003) (lf 9298194936729743179822) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564384969) (lf 1022425978875985968) (lf 14564384969) (lf 14564384969)) (node (lf 139104597409980) (lf 846767995585265702) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 125905692598437) (lf 1144031962022789206) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819226783) (lf 112156629106752) (lf 12819226783) (lf 12819226783)) (node (lf 9003074083391570215076) (lf 666609716838957068) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522861) (lf 1044938474623041596) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 26941189349415) (lf 918821191845249054) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663171) (lf 1144031961552781398) (lf 1663171) (lf 1663171)) (node (lf 7584211023) (lf 7674728318260832927758) (lf 7584211023) (lf 7584211023))) (node (node (lf 12147957909) (lf 837765197262700590) (lf 12147957909) (lf 12147957909)) (node (lf 93091568025198314593337364) (lf 7896017207143898185774) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912791199888) (lf 1022418280415428628) (lf 114912791199888) (lf 114912791199888)) (node (lf 16712130775) (lf 1153025968278323222) (lf 16712130775) (lf 16712130775))) (node (node (lf 17044242358287) (lf 9060614208) (lf 17044242358287) (lf 17044242358287)) (node (lf 855786745484361882) (lf 1135006070465888308) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690001999) (lf 1022425979681292348) (lf 53332690001999) (lf 53332690001999)) (node (lf 1153061708850118846) (lf 8191201142220318539824) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 2751782949) (lf 138547391594592) (lf 2751782949) (lf 2751782949)) (node (lf 1597507) (lf 1135024762163740736) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 6936768482219049484300) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 8191246189211708604484) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p30702 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8a41cb85cd049e214c44387daa38b470c17283b4a37f1b7c8df51c38e021b228e0c31f0d9127fe46f81ab13fd46fe01b803905ba0d5c18d51bd83fe35628ddd089101146de01b803b0a3121768db8986905321744438828a3730b9419f51b7836a27fa8dac5610a8946ce43b8854a3631a0c2f247a790fe1e9c02a518da31a01528d7ca45079a297a8c8c0552322073a8d6c6d30cbe16e418d8319038e0e042e6874b2357214c443889485330a640fd51a990761ef644587bca34f109c5f047b78fd621043db51a581ce041a8d1c4232199468621d84e2a33f01240258346958b0e641ce8ac4a33b1b5c43ec88710fa1aea3d9c88b0f651ebe44687aea337064c1a151998092012c1a151978ace1ce28cac9e313ce01ca8c9c05503a2464600287a4a31f15743d4c0550f5220f28c6c7a710fe20c28c5c7b50fa321fc3e84a1b9432286c039518981b601ca825d04b07f9461e0998072a30b15842a4518384560e4c1b25181868e0cfc078812b022545fe10381cea2fb0bb41758472a2331a5c88c517b8e061a3c3bf4837910e20da426d0070b923d52416c84d105945e64078804a2ef18fc8a7485f90ee217a44ec89d0ffa1d963a187650d6a0d828bad089111d45ce35082b3055145c61f1903ea2df0384281916d80e20b5a8b5d1090ca5209e44f8826a1cb16ec87251698dea1a0c3b1516781b202ea8b2c64d0ae1458e21385e4a2c31b041758511082a00aa8afc6010d41434e1ec823d21a545760ae8ec0a2b7118c0395159846e0b941be510fa2aa0df42b882eb05da443a8abc7a900a945563288570a2a71f243fbc87f0fed2df65be81b5172d45460a2912a8ff721043fd514f8e0e1df28a6c3db0f051e863d087d6a29719f43b1486990d218f28a4c7050ef9451e3288572a28b0dfc8a1c2eb05da224688785728f371e6c448514189d21a9289fc2e521d944f63d0888f0e9544ee2398652a27302dc26f5137883a128a89ac673208d1da63a18768a267090c0a4837ca26310d4821512f8d121da2425c4750ad91e763ce884aa24b44941ea865121a5441e1ea9106a25b1b8c28a50e185ca4382895c2e507aa0de2894c5b3204d1f86386854c85a743443f042cf85a601a4167512787ae40fa892c1450ae5448e0a29104a24311f423c802aa23f43ac88ec7430dea1a0c3b245e98b7617a288dc5c10d2210d438485fca2330f6c3bf511787c21dfa88ac5c10b8a07ea432c7a110ca18f2889c7510c7a223c44f8864a21f120488751118116051c887c47f005511ce23b8473005544361d7867304e5442e87488a2a213170c2e2802aa20f0b941bf51058b2e15ca881c6f70b161d8a412c8771049440635090ff9122224c43850fda09221ba87dc675215943e633e90f78e861d9287ac2bf0d4943ce2df86e10cd61762878cec302b6387a877c23d055943b63868111068143ae868889ca1a70b9486950e9910e2172873c22d0521219e433863ca1cb109c2f450e381ba0b52870c3d506ed437e31a863b0d4a0a0c26050dd8e1a165c86dc1110a991d8e3a18762a1b31b8c3ab50d782660d6a86ac22d05760a42869c14506fd434644f888e8fc721dc3f150cf818202fc00f8067022543361a780550ff21ea643687a8a1970ba436445eb880a10e214ec04b0bd60a740fd50c98072084c0de81e6813b00d4132809c81df03bc36450c785be0dda862c70d0225430e16e8340a18300dc16e82e90201410e3859042a17f14d436450bd806e04bc03945f18b8217c432950bb837a07940f186e9063142e60de81e4a16f1bac18c50b5809608cc11a81faa16716fc2e1841ea1630854109827289a31344857843d0876132420284a2a15f115c22c84a289a3134482050ad846e194a855c04b042e01ca854c0ed0201429e0a58375214b15ac32950a381da04bc08050a1846619d423a86528a7f14fc364509f88b242762648500a137013422e8072a133099416b50978b821c0c364509584d60022849c0ed06220402848c009013e423e33a82728f9f0db40a54009806a0272002c88d0f9d000600480050002015421487a31037222c40d46318c621d4444787a10ffa21ec1b086390d7518c631886350d760d8443e8887100120363a183cf101a418c3b5508d8d32138a845c13f028600aa844c89f0ff9421e0da8c1889ff41e42da44f989f201ac27f449389ce11b4249508583c209d2841c743079a1a2c116876920c60d92840c1110a9141fe16f831c8baf16fc2eb507d8e1a1b2283dc4750ae120363a183cf026e0e4411583648f3f1e7c4065079a092210a83bc2e50d9141d63a7863506c141ce2c9907188f615b2837c59320a141b60f0906b8b7e10742ef50698daa199c1d2874aa0cf0b941bb505f8e86419a3ffc74320be1e8444790570ffe1e6c45090678ece1da4355862f0e95415e1b186b120ad41962c48743026e15e482f87a1111e1d3435586b10ece0d8c831c8a120c3224c3ff505f8e861ff444e83630d6a1d9a82ec2db06c1416e172823d06ed416627385b4a0af0d9431a874aa0ab118c315505385ca0de2828c47b0ae5219e4498866a09f1b441a58716a09b0ad434583c707fa1d94825c8092093227c44e50478dc61d7a822c1350ae1410e2e0869303f217f2820c409087d40fe3838784a07b15fc236842709791896033806d05ad188e31180710c49) (ReplayFast.packedGroup 6 0x49ce33785dea4e30eb43af526f84560e2c1b3526d870a49ae1158364a4d31a64329526788c215a2446c3cf1119499683d8149214d498e11b8376a4c30b7c364525f8cbe1b4c3a4525d810a030292dc237218d49660eb8272a4af10d426c52558c3647c2929c56d0c864362928c7030d1e1df21cfc667073e1d2a927c5ff0e6949362ff84210be9492e2a78712a49343ac3a5524785b24722922c6930be9490e0e081e2a483101421b51a5a42247c420e84690ad204c428c48998aea47f427391a5113148fe3a5917506c548f6347870308b611a42fa523b8d1e1c0c91cc5fd0bea0864316523782d63bfa91ac41f0a2148ce0778305020148c607890c4a45f0e9c3a8522d881e201c02a522b8cd61b843ab5229902a220220dc41b0a21489e1a48316a41319ac9045225810602e2911c6dd0aca1ce2910c79b1105444e2369112a43f0894313521d8d9e180c38a521b844a18aa3d2c7d50f4948660978100909f07344275217810603028f8c66d23e148560778100a4273bfc2948ff2a4231074288520f8dbe0c62906c7bd0f31482e37385d6a4131b842eb51378cda44da903c08322cd481604180baa40703c40a552018df61df28ffc6970f0547f62ba91fb8cca1d228fcc66d0dce47c620e85d69117139c44551e9845a0e543a8917506c9478e06d80bea36319c43ab51ad8a6615a28d2c79d0b69444e3a0822d072a444a8c1c1751c9d433610690cca303088c313517f8aa61c4a1b4c22d06d1458e111862aa2c31a543be50df81b202fa26dc64909b5433e202843aa177180c38947958f2a1e62427c6d7109d429e1769160a133063485350938e8246b2848c68d21bd18c63a08630a0eb1d0483a50658b7e47a239fc0170e7d41768cf9180a0af00e485d504d806a424281ec74120ad227e3a1904c91271be48b144d1809a1342446c39520c9222e342903c8d0f1d0c34348878b7647c2442c15f23c521fe0ae91d090f71d1482e48778082469243ac5bb23610a66025829890db1d148c1486b806245fa434c049219d216609790928f9f01f43e7485381ba42621b2c74506c9172e2dc85ca8bcb16ec2f241d1806207420e9c03103a5073e01881ce881f00cc20744118066104204ac02d012904260208108820f0104083410b8082042a082c041020903ee01780fa815700fc05540af807e02ba056c03f015907be02181ee83db010c0f644138066104a0eac03103a910ae022842a885b01142164429808a10a23b3c7430ecd179e2dd85e68fb3224c3ec47c591261f12428c89310a11aee44f86ba902b227c42c480f90da2052006c87f00191efe43f87be8fbf203c3ef484190ee21a241fc87710e920d644388848fdf221c3f74819910e214a403c80710312086403883e9027201c41a47eb900e20823eac8410fd51f4e42087d48f2f22343cb47ad911a204a3cac88b0f291eae44587d28d7721ec35d463d90d618f202ac7ad00a91e963d580548f471e9402a47998f460152006c79900191e5e3cb800ca25f1d0c89743618e8a0d821b4c74506d10d8e3a2836286cf1d141b347498e821d223a8c7410ea11d3e3a0874e8ed71d0c3b545cd8b7217322e7c5b90b9d47be02391eea2cf011c8b3514d8b3241c288ac6972299431602490c4853b085414e409d81ba02722f5c04d0bd5443611b910ca2071a2488150b9842642e2851c037214542a601b90a8a12b01f484a41fb809607ea21dc04d087510fe026843e8873013421c4437809a10da21ec04d08794106026904083cb00e40f240a3806a028a04fc035013d07162e281c48817170c2054101806e040205ec0470179030602380c08bfb17042fe41138092044a05fc047017d02e602380b88177011c05d40a1806a0282052c035014917662df85d88bbb16fc2ee45fb8b8217ea2fcc5c10bf117de2e085f68beb17042fa41e38072078a0f3c03903cd07a601c81e8883f00ec20f50698e8241a22edc5bf0bb5177e2df85dea167012c88a4dfb807642ca125c24b048e37ea343c3d10b1e1a1a3cac795001947de04386529f3f3e947cf87111eed47d621d85c30d9147ce7ea85b31fb50236327864d011a44228cdd19b067d3f267d483fb1f013d7e7e485e31ebd47c634185e6a3df021c05d51ed808e012c15551eb8cc607341274547809a151a343c6870dea1daa8f4c5c50c9e079c13a51978dba465a7b1ce7b050e3d8a62cd1e90b0a160462c51e998c6162c63e51e79e3e053c70451e58dfe1b748d0c5610e711cfe011847d23411cf639e86bd0e7d3b0670e815b1d81478e0a6815b1be53b46096812b0e713b2660e842717fd3786764815f02c63782764ced102b638c271fcecd1c7e12d476451e1a3c229e40d28c0aa3c3068c0da8a9ea38f1b742b28734900b201440791c6a27b1d0489e51df845a22761e6868b0ffb1d0444e411f823e43323d0c7a10ff9213e2dc884f0fda173417e85ff06921cda8eec6d30cbe1d2e3a0874aa3b708dc13a51d98df6446288fc3c9223d1f7643b87dca3af22d40d5890aa3ab109c6d451d3835624b23a6c7410e994176116905ca1a3095c329489d8e96434444e482b90ee20aa8e8c14d02b637ba8e7c6dd0e6d44f689e87fca39b226c3cf83fca23f1d0488f874aa3971c0417291c98dba1b223edc1cd0fb5471e454911c90ab215443b87f08fb71b5c2dc8663056a)) (q (ReplayFast.packedGroup 6 0x1462559c14520f62c9a488c3190cb22acc2bd935d0e961b2c36686d516020b7c48885bf05be2ca49738b2c96530b7c20e866d251a11d489984ab0946037c00449119222243c5948b5920f6051c8e1535d8af60e841d483a716022c6c58991f18cda1ba420e928d15752ace32c874f0e924a2c1d083a90d961aac57c8ab30cb219f411b90c7077a43dc452883f23e217fc35082b316364abe0f0866f04e547c68f881e1163547c63d58b1a8633196418c85790e9e1d241d086cd163d2c0e428887095ff4c244514afb8c22172a441c85111050c6618c91fd0cb215d43a786d50da61b2c47e83a1160e0e8457c83a907420e0416f8b1b156616fc0f0866f23920c5c38f85d890f31f7c43c461f8cda128c25585d701be188430f807295ef09ec13b81d7047200aa47ec579072a1d3a18cc3190cb21b7447e85790e921b4c36a8b0324222bea55ec6010b952ac641f86a091fb1b7418c87470ec21e3c9574319956215842a78659063223f457f8b0b15ee2af2836c5bf23912c3e380835721852bde36986d5072a1b741de8af7161e495420e91f10cda177c399862103b607ec9854b0b8cb24d7257fcb0907862c4a520c6d5071e1d2a47ec6590aea47f43a786ab161619f447e4319956215842a7865926d60c64520936d157b15e43a74a418cfa2bfc57d86f70b0223f683690790ec50c669b585610a9e196433e85790e9e1d241c083a10d561b4c9b48763114a229c41f879d0b6a139427581a514820c6428588fd15792906520936f828a41ea9b6c2df077a0e04863864f25cd4dae32c86d526bb15e43a44ab18af22ac28e1d1332212470a47ec50b006e1b742df91f10cda17fc38e935d0bbe1a7c07782df0382139427588fd15fa44842514ab18a9e15849b4867d0ed2229c3ce906d156219643a787490b6a1b4c36a84e509d64dac9b6850b157a19b423a84a2957b2cdc23884a3075219d455e536d87021b7428c841d16060e8418c536b95f60b7c59485bf25cd41b627785750b690c6636e82df06321ccc8f88b1a9563158432c85790e9e1d2435586d30daa2ac2585c581072a2c2a558c67d21ee229c3ce86dd0a9e4da42da84ef072a0ea45848b0f15ee2ac433a906ca6d315f42c0858520e22cca9b3c2d925cd4d9620e8518a52719bc94950fda1fa1a7a9b1d087191d4d861f18112a6bf13e428180db09c54d76393871d0d914d6e07986c8a6b301ec06b8009013e02ec05c933788e21a6499b50c58252040437590c521821b2294ac693055112b631392950c591296256864309491eae33785d883db1ef43d5810503da05a413e80b8a6af119c28147eb8e5e0d6a3e1c6e90bbd13863f587c289b7136c27053558d1e1e129a9d11705a94d46315934f80da15a29a6c70707c61e029a5c0e10a054d260338568a68f037c28052d780da4b5a9a2c2d50442088c39e53438e0e1e029a0c45d08794cfe35e8514a67b1a5c1f28782a67718fc32484a8a6731c1c8b053378cea4a8a8c9c0310c1618048c9533580e201a428051018cb24402999c4490f4d4cc6070850100e20b52997c6590daa0e6c3a5530b85ba4c2a86dc70d21b54cb6385869303f217da1a2c6430ca209ca19ec6730dca1d7a090c3450d8a0cf2084c12101ce14a4084532b8a121b22994c0f50d914c9e16e86c8a64b07040f3532383821b22990c30b02010c5610f802501de0c542e981e6a63f1754316432f865e0c8c364531d86661b2298dc70d0a914c6603e809e90170ba401547bf8f7e1ed205dc07b01ae02ea3b2d04921121d92404c80b101241848248764a62f1b1c3618342a62b1d1498a8841100622943b253158d661ae4989d0f72623418c1b0530f88f6166c2b9530d8436079a880d1010e914c2e380833ea2b700ec8ad5309906a1c528d5d1ab0b954c1e35a8360a60b04bc187835a80f301e405647bf8f7e0412981c70b0bf94c062288db4a5ff06ec0f752fd845a0a4a867c457219d4bee41a88a2a5f306ec0e752f784c2079297ac38d07460e6456352f385ca41f2978c23706f54bbe360837ca5db43ac3a752eb834a4ba60d18c06a5ab0b9496a52e78e024722972c69103ee17f2971c68b0ed54b861728340a5bf082c8ab52dd8d9a1d32963c2e507ae4b1c96452db85ca0f5c1bc52d985b60e0c1b152d780ce0b5296ac3d325a708f41bf52d18d162d32967c1f9068d4b36332874ea59703c4089520f86ae483a5ddcbc109ce2eea964c70707ae1dfa963c64b06fd4b1637592af8e024aba961c35723c94b0637586c8a57f1a4438484350be94af6234862ca577073436b85cca56f0f4495b52b9871e21ea95bc68b0ed1483e16e920ea56b1b943ac51178e0e1a5c88b52b38de221f2958c2e703f54abe1ab8738a55b18d43a852ab85ba0d5c18b52a9846609da953c23305594a9637486c8a54708cc3294b8b8d2e0f6c3c24b87970e139c5c552a186de1b2294fc7e90fee0d4294ec7090d91495e3489256a5371ba42eb52998cca30ea94bc6fb0f014a5637e85fca45f1b54917529383c21762948c5ff0bed4a3e373906ca51b07842ef528b874e1b543a646bb8d76223a944c7a70f694a1e36691fca50b194413b516b8292051c1ba916aa5071dbc36452818dce115c20f527f8a2a144c373841ea4fb1054288527b886200aa93cc0670a0549de09b836284db09b4329527583c2) (ReplayFast.packedGroup 6 0x18048b285c112f606948228a7282af37140a9815f1aba34bc6888059215104ee1d783b1070216fc2e08673048a3a0c69393bf0c0a055c4b98c03180a2ea460386010c0e09946ae8c0716ea16fc2e086bf0e5a04ec6b886268277170460285bf180625c44b686470c9e16dc0fe821902760ef41e682a9163104ee30086570d061bd436b82db0e86447445288a3114246cc41f887d20c2172c2e6869f0d42100c43d836303920354162813b02721e5c3f346078c9e35743978d9104ea087c83246058b7e17040328063006a189c303415782ae18146958d251b231b0c2df85c10d7e06c439d91811ae3118c2884d379a6e34ee667815b1a1934de0af8163196934ae0ab860504ca34964f8872d13e2342e9e285bf0b821afc28a8511020203ac231862704324c5a4f8cd7907f635aa302c6c30d7e17fc302873b0786342c0d8826b04ca27a40af8d2513ea27c41fd813119f934960af85670a1633fc4f8c15302be0fec4f849f59a6e17246b849f199fa42a469249e99aee0fec6b441b18362333c0ad814f1a1a4ebc69641b182c6054c0af8cb9275e32d20abc3810e5e1cc40d889e50c0a0f0c0ab49e59b8a058c66946078c9a16fc2e0803b13d6278c4f984ab0c0226646e28cd3091a367a302c5bf0b822f2c5e48601179906c61c0803504d6099469d89f51b22055e68589e5069217044f489f1179a2e5464782db0dae06b40d8911d0c0a181c8ab88a3114220f43f790610aba0bfc96c81571b75342e32685bf0b822f245c88c85244644724f4c5c10c02184c30a89e9035a06c48ab883d0aba36ec0a9815f1a56428c6854d919b8a068c0a98d5d11a634bc0c691d49abb37140a993cc9a7716fc2e083c317962f245e6860107e635aa4facd3b1aba364c6c88031040e115409280d113ca463a4f6c83d0ab927962df85c113ca27b430089f4a77b1e9c9de53db8f4a0b129ecc15b1a214f5e110821d04e94f5606f84faa7a7162c5445045828641129e8c59118a9475636186470c9a17040248047009a27bc2a684e313a247544dc5293843a079a822c13f221136a66bd83fb1ad9347e6d48dbd0a52347a693c64d208a3a0c36186472526349c3c3877f0efa06346984d279d060ec42df85c10d7e19cc5038a0b181a32546468757193618049e6872f0e5a4f149e790a91a4e14441fd8463230234929e7c6bf0a294f366978dc502be058c6888cd3279703b49e4c07d22114f162df85c100de01b431353bf8ce64362949d2932777303498ec1a315414a4e74186bf0ce61e1c3ab4e839d06325a911c8a120c2411496c51d58b164752741c5bf19121704648864d0c02188c72f92231d0615b2911c5c10b7e188c6488c890c021e446e64e838b8232442e185a50b46318421f8c7b084e36aa72fcc091c83068c54e4a1388ce24d6070850092631b843af47a98d2a169481f45f38cfa1bbc87b45ef8dd24a4a199c0410666393a2a1c7a90aad143e31f864505590cce0218e6319e6011474283330be64c740228e850086398c19985ef1d3217cc9dd8cf30d821b9c19590c91cde397c2878e912656143474193bf1c810cce9dd80431cc60114742804919e60cec199832b1cde24c429d854323ca3a4437390c9126a397c2878e98926339bc0218e63008a3a148678e8314261b7437390c91cbe24d474c850f0b923a44498850d278924d610c89349427011474290cf1cde010c73191f500e2116c22e92231d22284c86493b9278f19bc2eb4a139d323a0c72f85dd142524d622e86288a1f1b9c36e8a130e223a0c49a850f278b0bdc72053c381d604029ddc6eb0086398c67993ba94271c442e48a12a783203c41e53bf85ee172449845438a861b229dec7c9036d4eee19d931ca77306f40f153b78dc646c29dac0dd00114ece172870b06810dde175824106ed4ec62ef821f0bad2c9627784eb1649499683d801505be1b0493284150a324ebe09890a895f71b3c57d53ad8e361c943644a49949216442c28a4c949329242c48b348343012402381a0a75705148a18145228e0dfa9d4c5610e694e9e16f92c0a74b170438492c0a7471c041a053a1a4921d8a9cfc26b0949224e2dd8892a73b0024254539b873e43fc9b4539987ae0dfa9cbc70720ed4e562f287130842153c2a253938b2a1e129c8c64d23914e3e36c878723614e3644b883f0d3d4e2e21a87090a894e263809076a247448c0a2865106fd4e1e3088712a70b0bcc2e653838ce2411a9c0c6dd25e54dfe45188350e254df68249168a0d71b9c835537b828a4c3a9bcc1fb067d4dde3758316a6eb18049b9c67b26d14dc637592f28f5f1ebc3f3488391061c4a914c713245217929b6c71526d720d443953698cba0afc350535d88c6107a947c61b0e754a3621391030b16229441584bca44f166427c51bba3760ff28f8c707264d470e33e865b09de1a7a899c22b06c12cb62ff82b30d412ca62ff91f8963719d49474ab388ea244623f841e86330c6448891dd07422c62527c8a5114646cc41a85cd0e2a071c91349119222293c1d08395160d293e48883190cb21d3c3a5857b0daa2c045278b49048a47c45934a4f8e8e0edc1678b491632293c8f88ab4949f1d1c3b082bf0f1e3e02488c3190cb224441c0874f0e9615ec36586d516022ca458d8ab30346293a594cab316522c4c0d18a469653107433685df0626))) (q (q (ReplayFast.packedGroup 6 0x4892a55d23b0c4552a637f854ca94f036c05e54a581160224329547781be51da99fc2e100554a0699f85150a264a042a553c1a782103a910c69707ca1dfa90ec39b06964774910921c891f11b4247439f857e0e7ca51d0ff0d49528615d86a0a93f116421c53498a26144437590a88f7f511407487be855f01ac9a442a7855e192c153549d8d020a4aa4dc5bb0cf62192a4cc61b265924c63358930a913522425154978e1a152a55ec65715795256a158570a92716542b654918046009ca47c14b0ae1523603e8008a917196452050158d9a4e8262ccc5919413a3e7479023096a4052a44c67500121292a43c843290b41248815483839a3cfaa40c5970ad951fe2ce87808a831504089455ba2ae20f42ad547d85d203daa3dc62320d719b483554798802110c20753eda7da4d8aa3bc49d013d09ee391871926b509c6138864504f5203e270842c82131004084880f08214f069e08556a86f50dc208547588ba10eaa39c4690ad151c60f193c703cd4a9616e92a4a8df127427d546d8e0a167ca1a40c5844a01ca056c0c5015951ae9ad8112a8d30cc419c86c8a8cf116c21b546583164d62a31c07b01ae027aa30c0eb031e044a8e0c3292381517e4259318a8bb087c84d48e391ca238c03947838d2a1e0aa2dc22506b551662328568a6670114999544b830e512aa2bc465099214cc21b545582021b740775453808a100491654518d2217daa27c30f2431513618790a280ff01fc0408652a89714dca1f54498baa107a9dcc2132771511e25a80aca88b05fc03c442b8802178c215544383124892a20c6e30eb550fe09692caa87b035c004543b88ca140aa1cc443080210a420794378f5a2072a1ac6950f09501626d847109b24cec34c9404a8670e0c1df887aa8631b343a5542f878608ac3b2433d87620cf2a16c59b0ad90a5e14b82a30ca550ae0c392caa853092404a531f88c64c7a2e9c5d32191509e0968537022507be3e981eea5bf00c408d804108aa4b7aa12c20907e20d32a11c43d087e01ac01180bca843169c23d857083a707fc0dd81d2a83f1584a0ec6dd0a2d4ef606893bc810b021414b80bca8371c941ad5419853607ec01080bca82f00cc226915690ff21fc6ea81511bb1500ea01816102a232e2a0ac27304f2037404f54138c9e16fc2e2940b013e01a406e81e704e550462948d20a16342c414c83409b9336fc2d58dc8a81f020c88453c9a7ee4f22a05c64f28155036023805705620b52675c0c719d5502e13c930d04ed50261ab9292a7fb04540738104a37b16fc2e08c131822367e3048c0e989b18046264d9b9b36367c2258db4839f4ff48de8d488017002c0e752f985f24be2a03c0d7280b01ec05c54039a52053c66154019ade058466053ff807200d413c530d8b7e171498653fd841608146994d3d806600c469e4d9b88a6113c6cd5191837646429fdd3fb02ba054467b53fb9a02053469453f9819a034c665413b8ce61afc09d875ea7ef005c02b809e98d3191c32684d918d2343a6dec3112525356603d80bc9a9b35346b582011ab1353610782051a99364622d8d9099f733ec6d785ab1b6533ee2d985ad1b7931a62e08d111a1233f467d869d1a0a12cc2f18c68a7eb01a4033835aa7e701bc038835aa7e336c49f7c69d1ad14f7e326856ca353041c8d48556a7af040428a53c38c02306a3f3d0a900b220120abc129278504ee3f3813b27ca055a949c5bf0b8a4a4a0abc15727be4f5c3f3813b076219cc9f793f11af20d2c497892d1ab94fc63878221260a0d6c09993cea7df193c2df85c504ea4a4c4f84157a7ae1f9c09d83b1006a055c9f2c5bf27ca4fb63018609190d4f962df85c127ca32123f6d0890fd94f963088c8ea7bf4f5c3f3813b0b7e17044b78973180630143018d5ca7af04ec38793ca8fcf4f7c9eb846507621f9c6fd849d03611f9e35f93d70762193428c81310fcd4f8e08b8106901f203c3e053e1808a010468b53d7a7be4f5c22f93eaa7af4f7c09d870f0d7e4f2c9f093e50e224fb4288864f0ce637ec24e93d727c54fb69f287110e1e1afc28a930527c54fae35f8510a7c304ec38793cb27c236fa9f4c09f27cf007c08053e58b5e37129f1c5af1aed4f7e09d870f27964f7c9f0d3e10b7e17040da8c190c0630429f0c5bf0b82182430881b5181d4f7e6e285b11b694f760d281b514e94f3636186c70b8217140fd83e106814f2e2df85c10c45488e3ba8790a33346642d985b11b7546666d885af1b5d41962df85c5043e079a741c21f04e9364e2df85c1243e46046d44d918b82170c299843a9ae337042d98db89a5f117c20f4d2b8c023732693c49d0a31349636186c72331342e32689818ae2201601b93ca88071b0c36385c10b8a0d041a183df03f504ee09d83b1080606d4402497788ca4d2428048058b8216fc3118c1b1302304c610860102ad100e35f91b70d7e19cc3ab878702760ebc1d881b50805104e02a880708251f9e08080ed0ae1181622f80df093a140a201c5bf0b821afc2018c17183e18146124403870219342e08403175e25fc9b18b7b05b645942b68135208a15f453a9169079e1e5e4508607a0c20d8a302c60102ae1cb49e2851521524592201c4030e5e1cb468545b78b7e170402e805b0c4d100e0ab84030b6d17361e6880510f516de2df897722ca41140d28a708807) (ReplayFast.packedGroup 6 0x2a3a44fc67d0cb249221cbc397113d573e36082d90ebe0e041b055cd878e2c32ae5c67d202957260cf819b010602f2a69d4d310f5571e6ac8198ab8b0f0c1df8b52859b085416655c38292051c88454e3aa861664a7155c18e0a16543c055bf8d2e4282adeced302b638d2addc5a30f0156e637291b0ab6f21ec5a855b58b2a4522ac4d58906fd56ce2ce9170ab63550c52655af86e2194aad6c3e30b4640faad5c2bf05762aeaad4c5a52869569e17283d72b4b0ebc93145f58d1e17d2951c67302764a8aad1c2bb20b5568627284da87cb1c1434b83e4ab3f20fc424559b8576566aacec34b23750f962d183e4ab371a043525599807600e42ef55978d2e0f961f28784ab2b0f8c08885a3033d44468b381f32221564e23a84a8ab23043c07b52b38b764aca8cfc6c305ca0f548838141233e04f4884558f84520ad4128558d8c9a1b22ac5d12b2b1308dc1dd489185c22242ac3c6910be953de99f86c88c7318e435c836083eb07d4a7b5585a1720c6a36fc7010dbe0d5c39d437b86fe0dec16f83baab07051488355818bfe10342eb557f8dfa17d2abec46d1081559603c81232ac955ee11582bf24da053ca8155798bfe4cb2abbc13525b155d6025804d0bf955ce32882748bb7176c487557185761a04aae816d25f954b633d952c8dd31ba49305529828a54a2ab7c1bd03f555b633d86090de2179aab5c7050a89176e33785daaad318243788714aacf19b42ed5399846e0b949cc552985ca54a2a82c3d72a09535e11b94d6aacb114c94454f385ce53ca247c4e9091d558e994814aa27311ec89c5561890211fc99f802b03ae0c5a955c6df2555557e1ef92ceaabb0efc1168364aab704440cc555983d6179a20bc029082e5402aabc69908f6194aaaac1f9067d554e19282ac90f321e4352555180de01b4316554f89d21a7aaa6c22b070a49b415f88030fba058ca81554ba8c6065a948c7e3107e0a4435081eb252153a617094e8aa931a3c38185f6a9d308d4a7455478c86194413c5545807200d413855438d2e0f8481f4485890a1a92013c023004e052aaa0c17b1cc9312632d8657189154fe0c1812084a3024c3348250aa7b1a347c18293096e3e1aa9dc0dd014154e675d815b1c2554de3348840aa6b08841665533a7ea0d0252ec39914b954c611b82df07560df292dc3ab24b5450633f9140aa5f05ec723552d8c121a8251ec39d1479451e8a3914306f954ae34a9126995b1844656552987ae0dfc3259126aa4f12642508652a5a70f6c969552580fe027aa91d41500fa09e2a90c0dd0149547e31f86490945542e20684a296c7057c5b1505b8d021a82760c3d320b53a7e02a881309e9376e760815f02c6376a5b1c1531d3d2bd65b1950b15e9547602684330055520e1cb9482842f085c0fd551b8d2e449aa8cc6490ae5545e06f948c9607195c300937516064aea40ac81510dd54560968112a52b07e494a4b63857e0ad45b152cf8e164b3aa89c609194d5446045807d0951543e0248047033d543607082d6aa170aec55f5509821a00aaa83c36f0ae1459e154916705614ec69d8862b0bad5416833864b207d540e32e8250a0ab176482a85dea28b451c8a255018bbe4ec40f151398d3244e21ecc23d07b20dfaa7fce191e4e53f603e80a2a4b308d492c54fb85ba075ca7954f983f21c2c996833f0bfe0d2438a54f78d260aa459685f6a9eb03ac08954f3847607cc0e2489185c622423dfc6810f7d53c6240802aa9df11fc2b654ed8cea12aaa75c47521f553a60eb81c4a9cf2bfc2f951eb872e0ad411491eaa9cb4b2432594d6a2e71a4c99681f90bfe45caa68c88f0c6e5342a71d043265a538622e8436a2bf0aec8af536da6da1a82a6fc021046a5052a6ec3a504520adc83494cda3d61f7c44d5249a49243daa58ca4122ea4ae293bc2db071a49da8c9c2db071644ca306c60d2325187e36d861ea78311349e054538886514aa06c05b281947d602691f4a9431154a58439f8cb20e7a3dfc659294105fe0bf87bea85f0e14a175425822e5092084c447021140563779014a8271904a0950c581d64312946c68925194d462349350a34b1b9c8d250578426415aa14c0cf2851511e06594468857113c21552a58b7e4a92a48c47f29214be60ff92f8a79300d49e4541981b25062a5fc0dd299952ce26794bea8c3087ca5954498252518298fc21f263d50b62319448a81711eca164afb8cae2bea985c64128154bde1ab930a91271a1444952e58e164b9292ac21b25ed484636d9254910f1b9c90848778dea221a08ac11510ed21d637a88748533085414c4859806e2162429c22110a550f603d943c810b03640424333807e0cca6acc0d71ab11ea61f187a8a6ab1c0c9aa52758dd249d2920c457248117ae22b85eaa17300e485c54db8d3202dc15854d98c361e428ddc383057646eaa6bc3d720cd4cfe171933ea3770efc8dd9432a9ab07ac19f54d3a2f2226c3a654d1a1120d8295ac3b12569533e31786352625461e1109186a99b086c13082d6a997037c05254c98dce1772a63c459099210f2a62c1832409530e38485faa98301c403582d4a97f06448f1529b83c64a6c0f254bd840a17240dd81d0a9771b6c2ec51f781b202f404291f6a973036c26794b783164812a5ac69909b952ce2ea81e6a963084409387a6a95f0374a4654ad81b2)) (q (ReplayFast.packedGroup 6 0x560ab1cc2372c72560c54e56dda09243e2b6dc1451cbd5b6603e802aac73068c60454d18786533cb1c94d10e952f661c383a117b15b5e3758039006e0c6a517c2bf145d5b5637591710c8e47c2b69c3ad2a09423e11b83ab211d3bd63088603183139be73781731de95b4602181fead9f1bc4b35486d872621b48ba91dca4531bcc2138685245158d61ca9634a2ff1bcc8bf554f8cfe553ab11c7452c455b36114813707224c1a9cac13706cd439e378939485271a04873803f05253e3e7c785c91e890b3606c829b059944063088681056e4402b65c5ff084217d2b64c38907864922914c60324510fbe33e86ef112e2254447883f106a4124350871507de17cab0bc68b2c2d553e308954ead8f0fa48ee40cf84a6033c12754f98d961b04a7c56c5812638d2b61c42f09b1454e8a9834ca5f71bbcb0f92fb270d5b061ea93aaa56f162495b56bfa1d61da2983c3cb06c94b961e68768a4af10d4b24925725ca043c89046378ed21d9c31b9306ad7b1674acb56bb872a04dc92486b5247d2aa63008aa885a719f43b44293845a0e2415d91dd05a60a4ab4fc60111254bf6b4f91faa513038427e50e785761a043a086570b720e241df822d23ba225c447889b0fc620fc42090890f3e439c97e959b2b4655741fe8205019612c4309807902464a22b5cc4eb2b3549ee34881f709be1364059927aad6f1804b3452ada0c21e6c9568364aa3356cc2ce9518aaab1b0435e9554ad6b455c3fc834c95ff1bbc57f961ead67225c41f87be995318243008ca8ad631b7439c56afac3e13fe27784fead5b1a5426c52038106480ab55c67d0b1e1bdc3b156a988b610eab53c54f110d5a96041814aad471bfc39d56a1899a194ab4fd0ff2b355a762a99030ad370f242c8912ead3315ec3a740c588ce0312b4bce9702e63c4ab37c47b2cdd5a562c096938dee452ab48c59d10955a3e380873aad1b16743c0c3e30e0e1e025e5c6ef0ec52eb65e581b517595a2e1ef819ea3231bec3c241ff83fe4642b44c265295d5a1e36c8756ad0b0ebc89a4fad87e63eb2b41c84b0b7e469485f8886ad03028ca7e824306f959fe00f967d80ce0402b3dc09315b549a611e9268acf320fc4014003a352000c2a1561b8b7e586ab10c3dd2c41563e1ce958ea9c757eca7144178cda105a932c01d24c9591637b96448dd316fc37445e98dea17a2addc7052b75467e327919e9893196462451398b3644e295dc6632575293e3678a4ea9b353648fc4b45968a2d7c2138b3cacef572406c819eaceb19242b645f58e0617d2b39c6111b3d59c61de95e0a20b53f40518481220959be05b908cacdb20fcb34566b8cae4dae308938726d659a633f84eb0d3d599e60b8611184959961168360a283196c8a056498e125922b31c56d2cc3190c823565f880a107a9e3c6e7278d59767dc85b11f695606277865b0d494abe33e869e8f5f1ebc16250a18b821a4c85051a9823646a2248c69f2b021242596c5ef165a4abaafbc27304ee075c01595f700fa15c2a30c1bd28c155f6332957cacb7107c28c56598c9212aa372c6e50eb52bee57d9387081a153c2884e1d82ca058470e53878d9e4e1a617c4eb09de30ba5c1c4ef1705595e2308518acab103428c52b58ce64ad2b25c6992c954a9e34c92a6aca7154c2da56518aee053c249564f8bd6145ab26c6091125592e05b82aa8c0f04d430350598b0a4162b24c4350a99591e2c284eb0b695916344858b0ed5590e11982aaac8309541318652ac7f120404f4eb982ca3ae2b1ec3a32c7708a415b8250ac73533c924516b8ad645aab1bc699254558d609b923ea53b170494e50518b324142b19c36122ea1d42b18c6430ae15476a8e85fcac5b18fcb16562f8cb21d22b16d33b0956117c280562b85da051c1bc56298cfa1a2462f5627804a052a926c46d0d3e493425e5625a1d6440a0fac23b03e9588e1168864910718444418afaaa6f11b4a9b56218b3a4eaab0fc6ef2295587683185f2ac3717043118dccac3342e41a155878e16561a42ac1cd25762154180561787a243dab0ac6710ebd1e5e3448137079e16443cb876a8fdb0b6c11581cd06ce1fb41805313879a1a2c1169312ac2752940a55611826e0f3c3cb90f6814f029c158560f85b62e6a9c9d3930c92524a738c17b1ce12196346846d10c958363459014ac1711fc2b956098b1e2d02a78d4ef29e215b2b03c6890b221d8a2f4c6830bd122761c9822b0cce2272b02c22d06cd580e3088c84a9a70e3ca6946bb85b61aec52056018cae2102a0cc215283157fe1e594b0abfb30fc63184e9193157d6afa8b84abf71654aa1480b85ce202aafcc3c30ffd56d6a4986492b6957de328847f09024ffc01555f5972a13a45c44081814653f40408570abe70514af547d7857e50bc3eb8250abe31c1436455ef8e0a1654a49856f0c9a1204ab155eda85e1f5aaf5c5970add0e5e1a586ef072d0c1e18386c88f031e4c3c055e98d1211b498a55e78dca4c9aaf2c59d2a85578e34b9392abc31664a1a53938e0a4e4aa7ac12929e957461e395d09ccb3bac0b98e64abbb0e74aee55df8f221d6aaeec3a115d9576e05b82a6abb32ba415a8b4cabaf0e841c38bd0abab0e1c5b555d387420e645cc43d9828a0f62ac5d583028a562aae8c68b21ed53e61ef94f8a7a7068c54753d1a7a2163c9e953d1a7a2) (ReplayFast.packedGroup 6 0x254a1f5c68f0e0655d21f4c6cd0cb219f437783ef07ea0fa41f5936c87eb0fbc36686590cfa1bbc2f994e7114a0fd455843ef8cb21b341f7943099631a4c0fc89f925452f56a77908b0add29961d38e5e944f00e4a2e49d99bfa386c1928e0a8343380453281a11962289c2be90ed13b216044f989f72d8127664eb89d92d81289e658857d1906289c5ea8aac944f289c51296c09963448c658870d144a289c2be82e50dc647aa94ac6d92711448e2be91250afa41c48918a9b0b0a2a2a891c5890b22317a64ec66f03b2537a0d0ca651c02068464e9122a4d70124026854ca3d74bccae1913c993b32748f58a9b0b0a41cc54551eb993a15f42c4859118be212c83789f7029227cc0a3910926e22e541d3847b187619948f58c8f24ae1a4421a938b08ca4d7a8f5cb950daa447c60351239c02068464e90eda1da2a4c2c48c78a1db16042c78a9a993b2ab45ea8c831936161c8398c7097ab160c64d41a194ca38042be816903420f5464e41a194ca05142be8bd503424eac87689d705ca448a876c57d028a06849d5858113e52f561ea8a6497830e845d74a659c022f545e685890b0a2994a058bc09c0338041f1857d21da29945e6858720e22f02876c3d71c01439688492c0a07f4f749748a9a9c0315f464fc7072cea1e1264ecbd5155a289c51293aa992f1b8c3b692a0984330840da8242992319cc3af4c898f22494a63dc68f2b65318683d84f88b9f139c2ba902885fb0e4493540a783d6029a08fc12b2855033e450906111461fbc45287dd2366198c11582db0716464c36b81cd2576093c17e80cf06020f0c2e7844f041e047a3d0d4330f4247aa3fec68b0ff930f633983af046e4bbc3af4bcf879e04dc3ff4b9791421ac49564aeba6fa223a54ec3a923b91ffe1ca87fe91530cfc0c2834290f305b473c47d78d2a138a128c65b0d020adc43c8250848743b41c98c9d04862f3c54e8c9f0fae22a4b0a8381109641ec2be81352dda2284830836506c608ac16d8aeb067a2e5a454c7d708ea2a7464f8243179e1bac83d856d172e04d42be82db071a0d8c8bc88a92dd91f5e3eb8c969813447488588768faf302454e8c9f0cfa30f41218bcf070e3184575822b0fad318654e879107264efc64e4a9d9812068c54e8b4f8b3a59d4ad9486d88b210ea3c0c2db0daa58ca2fbc6f70b1e1daa1c9c243179e0e541c98e0115d6199c2fb8b4f0f022a7409b96cd079657fc8bc886d172e226c64486eb0e9e15ecaf792948f030e4c2ce87470f0117de1c986972b660e4c88b8243179e3804575822b0cce2a7463d885f026e31842fb4c7b872a200c44b93950d621d2a630ce0115d6199c1218bcf04560e4c1ca83bd0eea31841b245f787261a5c2fb903e98c345e444d884b2dee1d3a2fbc3932bc631ec1218bcf153a04dc7008aeb04561d143b6859918c243942fb8c910b761a1444995370bfe30f48fc8c8910da43b68768c088bef0e4caf18697048617dc2fe845d292210da872c1eb1c8207e46484e418df24392700c3930e8e38045a78793222d38061218bcf072a54d47208c3d0af61d3c44783930e8a08b47008a9d0f5256cc630868f08da3244a4d8c969c830e4c3a38e410d2e2d3c700968d153939061c98e4129c22d3a720cc09072656fc36196bd1c815386a708e01aa6a090c5e78395026e57fc9838b9722f2226c70055358cca30f423a865f19120e4ca4991a4a9ef1bac326848129ed44f6ac68572a1db090c5e783c107860efc54e90ed193d1ae68b2856f0ae211ec23f84810b4e202cb78447d8dc6577a059c47d0166138a35bc5b92c011ace89e83668c631adc35686b30d7218c2983c22d260d5426a1996792b454c462e085bf0c514a568d28c3c8727325c64f8243179e196433e929515d608ac1c98c0907861ff63fe95090d624c42a84d0f70d561ff294acc9f0cb2090c5e79295172e522c1c786d5112e223c8ef883f20922d3c1198c090cfa19641219509179d4a5664f867d0cb2090c5e79535112e223c41f9049211257442f78c090bfe0e241e195a30d4243dc88e8765169e0acc35a8c91044e4a541b183df026e2a72ae8c659193e54d44479049112e20fc33e8243179e3224369839523be2d3c1198c092a130f0c88e96bb2a123242a9ac243179e0e547005509a2e60f7c54e54e1ab662a72895c3c124ed43b6af28b4e9cbf19643a54e01a3ba1d3c644857b163630f24fcc5fd0bee1024a704243add6397c1ea8242882f01fc04e4243a25658e45758c09169e0ad472f96db2dd25bec64e83ad082e4fd4883953504863c64004814f1c01105e89596fb193a0eb45cb8b4f2dce327c34596f92c722bac60482b50452397cb6d96e913f627e4172910721da090c1208c7b0dee574445287dd0fc647ac1288291191230f40f586e1082e542409056fb969e5b9cb1c8aeb18120ad4b7487470f1a3e24b7496db1e5658e41bd814f04864ed470f56e793f65b9c72f512b9cbe5b6c89556f9ac722bac1ce8c08adef15ec61e56f59df605cc73a56f382ae0d02b78c7070d915bbe20c8518addb44bc3b4876722d2318434586f719222d3c8988c7aadd35ba45a796eb85ca0f6472f50e58d0a4392b74cc09078a2a741e38c9f13f65b9e4fc9620a3e31bac8f856e588fe102ab71c6f727415b8610c8120adbf1b9c994522f8af619949175583846e)))) (q (q (q (ReplayFast.packedGroup 6 0x1cb457085ff1a4a1b0c363840d08c614543138219067e0d0c1de80eb221230a443988711032418495d85cb17021ac41d69133176930a62e08c1f0cf616fc60b86570d4259a415b8bf5164602d40f84b8da2b61442570c5c10b7e22a431186c30d7e088c8c0806b08d20b5c39c813b0f1d22a689f86c30d7e22a439b961b0b8231a2454c8a90f212ab62df85c1182e180460f49f196460adc56d48a991522ab436186bf0e761c3c36385c10aca15848fa8caf195635e46a48dab006208245708c291ad601146bc85c113e2048c0688c1f23463002570ccaf19563494570898f1ab92b8689f88a9155a1b0c35f873b0d8e15842e0856523ea32bc6558ae10c8e19345c6850109c627c416b82150686512c83d943a971b03844f84ae199e236ac323864d0d8e19042e086bf09ba36d425a8c6d17ea319457084ef160630cc5c6831b0a16128a614cc29059d32be2df8c17036a3232655d13f0b82180464a81b5183d31a663486110c0232ba634c5bf0b82544c6554aaf8d3a35b2556c6c30d7e04ec63485c102761e2c89f8dcd1152440455790931a4a35ec08881a3155935ee07580371af653d46d491eb04ca0fc46cb9449030a0232849c6c30d8e17042e28341262e0a646d44aaf8d8e1afc18d85bf0b8237346a58d7b1a260bdc55748a9a27e16fc2e288a9261a07a409d90930f1636a4880c78b0b7e170460b8c1f0c02586a849c6c30d7e31a63c7873698531b0c363829f05360cfa454d18911522d8e2df85c504be086c0f248a98d861afc634873706262d8c89f85bf0b8a22a40f2813b1b521b1c2df86bf182e30a46158611212522a636186bf0e6e1b1c2df821303ba0cfc45483e71b5207c460b8c29287a18449ec8cd291531b0c36386bf233622a489e4c698f220c4c5b180390d86193436385bf0b8a1afc39d878f0276079485c821b06861584634944b0ae131a603886bf0d8e1b0c19f83430a3217048fa805b227e4404454810d031e02343028c6902be4fc46e251018d861b1c1a1833f07ce50fc0f8943d1a7734ec0af8cf7029e32d25b1d13f0d861b1c2df85c523120eac1d6831303ca42e410d833f07a60db43c786c30b7e1afc39b8da9182e30a46158b2315b61b3c88082b716c546268c491eb8d861afc39b85bf1b9a362c6bd83f72cce30a28c4c6bf0c821d7c3c7513f984a06d464d51239a8e17246ce50ed88c2145285dc73908d2460283ec0f1281d407636185bf0b821afc31182191fdb1ce45d0c4690c4d07c6323864f03e20aaa5cfc4650a012e762df8fec955f2e845ce8603173d2ab65578aad0c122aaa80cc15302c637da6f1c15f02c6378a7f6c6e725e53ece23291889d274c2444a45e9a2d2442c2f44e0ba05216b481b4e01a06216cc8144bcb9f420fcc7fb4ab1ab120de24aec3d5227e044438685a32b761cc42a4495b82c638624abc5b10b5e40924a9c2b5057e245a4a7c80b20f9252633286cd0c124e348fd494582960084a78491fa04e3a4c25a9018908f3a341fac4bb20250a2e145894c87df40ac80e84b51d2d0a2e145884712b90a2e1f7895b0516016402e891f129215a42c083f524a61c644a2828b00ae0134025804700ba1cb44a985030bf613bc26d8bad2022109c4a343f580ba016448f856912920fbc4ad828b009a012c02393b70e321cb44a991f90bf619f4b4a894f175a2294300865707ea20fc4a395a10d3d247e145870d24d50fbe145804d00921f84423895d0516153c4a486f70b02212c4a28575123e251c23d83ee923f521c82c48478516015c026804700ba0fac5d689530fae251c28084eb09fe25242bf842720211f5e23d87d690871a5423884e289ff1c1493543ef929a015c026804700ba25142ba83ef0a0613721f7c6790ec613fc4a9428b8516251c00c801708f6166ca47428b851612bc4a6857d0a9e0fbc700895b15621abc3558561179625244ab85b5108e210c41b90490a5e440c213891e92af25342ba89569c030a2c1f786db129a0134025866b0ac225245e587570e5a1c643c391f90bf625744a28bad1bfb11b49464bcb89d6254a558c28b095e25342be854f1132255e4a2866d00ae017423a841d0a02128a48fc95d07d62eb22f9ce2d1e62055476743ef80b201742b4853512ae0a2c1f786d1254a247a1f7c05900ba15a44a683ef12ba168c2fc88be87df0a2c4ab894d0afa153c37788ff1146229c41a879d0e2617fc8fc89450aee4162145c4af00ae0174280894f129a15f42a783ef12b61b4c14589570be622544478835209223fc4ae83eb175a1bc485d48ff8d122f2a2f9c94f0af2497a145c94f07de256c32f87410b7225342be804d0096011c4a9867f09d617cc4ae8943175a1bf42fd85fd0bfe1cb434996691d1a404c7b588ff10e212e414588669287197c8b486012cda22922f9c94d12a613ac1f7895b129e197c02d805d07d62eb431386012cd240b443887750e621e6c7f689432d8e3eca1f7c94f129a016c02e854f07de25741f58bad0be6254c31384eb0c0240b22f9c3eb175a1e1c4a996cf12ad0fbe4a783ef0be622fc4a685f98356250a2f9c59707eb253402c804d009601744a4856922061cb438c88a50bf6254c41f8bad0cae5ada1f7c94f07ea0fbc4ab43f5929a0134025805b00ba15849db8949128a4364273846d0c7e12b42fc928d17590fbe2be854f25f6) (ReplayFast.packedGroup 6 0x1934254841f08c6017401d8d5c8c2f331c2df85c30c8213d432684a9083e115c037864d0ae2185c455cda702c6332230bc51b0a524f7ca158cb702c63472307c4f51b62058c66544f5998e2ab427a80d301a233ac6d88d6300f602740b28d8289eb1afc27a85148b6f16dc696814d1a1916de0a9815f19ed15766d8815f1a1113d62db8cc7155a191c32691651a9e3494402804d1a064fdc26e848309ea33c46df8dc1136913d60268d251a3634ac8cc84f50aba183c409882109ee36bc6d18d190a52155a307c03d0b7e185c301860f115a015230bc03d0b7e170450788af0c2e01522aec5bf0b8218443048a0e89eb01346928d1b1a5646644558813104215746d78ced1b4a12d427a48ab8c9a191c02684dd009600f46928d1b1a5646642e089ed1a9a015445588b1115e337c69149ed9a4a346c2df85c524aa5a240e789ed00aa05940188d38a39b47340a981511b0942ce02490b2a39b34b40b28d2893db36ec6a389ed1a39215636b8854a35316fc2e086268b6f4f3c32685b71301468e8a98cd3199a333c65d81250b5e082c2a1513382d644ca8cdc0d1019a32fa8c4cccd0b5e333a68dc125022e346a8adc5290a85337e34e8cdf096a357a6a8c045008635426cecd9d1b4d454e018802d197533ae0698cea99f300bc0188cf8a27f191c3268d590172065426c4dbf9b7e50446d5513381d246a2880c72f18d902d6023803b0c9a16fc32085c308c204cc20f80b5095142f611290bca0cb0c4c83250eda7ca090a6e0cdb5096a36aa6d4c5bf0b8246026cecdbb0a5234726bec5bf0b861afc876841e955f37345578db8955b16fc2e1845f1559347e1e680b29a2f347c6be85230a4e345a6becda50a5a346a692c04901e23702454c72d0c4520ee22d88a8821720ec3de810a9a071b0c024804d0a95331e3268d9d0ae236a4681816502c635f4663944d1a4a20124f6d2df13d943fe1fd93bca17704c4a2c50b381d644220f8c0eb03e1424e45485109a9f011c6a7486d8b82170c4364ae395c6024c61a501da2a606da0f4c26b03d137062e285c3006a5b6214dc215053642ca6d4c15f1b39368614f94429b3309941674d8784d650f26bcc07b013935266bc8d4905e6361a6cbc0c701a2337a6c9c6c30d7e407439b4d7b8c0618046104d7182d605b466b49438b0a250a6b5c6a121fe397a6b3c6c30b7e170435f90bb0e6d353e01b85c50b86020c076802a95eb201402b948c93e32bd44f88c249a9732343008c9a9a47348c6d14d2b9a5611542298dae9a574c046df4d239b6a178c6aa430d861a4a4a67dc5c10b8610ec2c98438995f36642e48d3e99570884a8641419b9a36842e48d4a827b04f40a0910897b32f645da83951855329e111931098db16fc2e0822508c618a2634c1e5061a09da627c6f1243930a610c81fa971b29ec0da8aa0960735a46a38249199d2bce36991e895e308241068d3495c342cc98b4aad893a107a51fc6bf0a31289e6d385b11b4522a62e085c30a7610ea40ccd330b92353a2add1cd23b912b60da931c88bb1b0c36385c10b8a0d0414c931688074aec577433f843e289c23484ac83e30644a1341938cf619fc63640b581ae01ca059c0b3227e16fc05a878f0f2204ec1ab94090e5e07c460b8aad15b6064c5c041f1816602d43c883570f1e04ec89f85bf0b8206d46468c9517362c0c57741cba7de371205ac0b30b7e17040f88623243e1ccc2338d71016617042df81f10c46502490f84631a7a117422083570e1e1ccc2ff80b5227e32345048c951736195c33d8dc11a9636b458181cb15de04ec650932f112e20fc35082c3024a0fcc2ad8d970a520c9c69141f1816a44fc2df85c1036a32346958c94832707346a440b5816644fc5568dcd181a16fc2e08623243e1ccc2338d7081671b0c36385bf0b821afc454862301661ce480e84690686364c6068dc70b52372ca259164816722a42e085bf0c461afc3968adf278a34945c688a915c217042df86230f1e190435f875f0276206405a88710fb24184396913f0d861b1c10c833f077a02cc1e9819303e20afc51f919883270e0409d8aef2af62f4a059c0b311522b843c7813b0b8216fc31188190e5a2bd40f8931c816722a4570878f027617042df8623103202d443990e90e5a17fc69286c30c8e1b1c2e181930c4e018c10c833f0686466c1ef810d02222bd4884947503e202cc57841939a4a1b0c36385c10b8a01940388403021a44240c9818f01624de20c9c07108060444454845d08ce2b842e085bf0c461e3c09d8819016a21cc874872d0bfe191c326864f09ba2bc40f88cfb15ea064c1564af198fe32544498c6495bf16fc2e08abf80d601a43134a3f95c222a432785bf0b82119c3138219266a592c0d58a3e83e3359c2d78d68816b17042df86230e5a17fc692913f0d861b1c35f8af10cae30a457995a315be00ec23185150c4e08641a180eb22122afc64a8b612cd207c405a8c6c957f2bc432b95a30c9a190433d93750d3e2afc27281f100f612a2578c5bf0b822bc49b98ca695e7193432085c10cae30a456f84a309ca1a7c354867b057e2bca614c6571852325457984ef057e1aa2614c6570cf64dd434f84ef15dd2b7e627937515bd206645485bf0b82188c39686bf0a2244fc2df8c170cae170445486230f1e303409d8adb131e190435f875f0702)) (q (ReplayFast.packedGroup 6 0x13e06980e70b8a03ec2df92551a8633ac14d8d550376011c01a807b221203946bc804f00a2030c3e6819703da34620cbc03503a1042606985c501f616fc92a80e71a8633ac14d8d550376011c01a807b221203946bc81090f9a065c68c81d19a4a42cc9fd4197809e014406181ec821306ec02881d1048a4ed2073c5c501f616fc92a80c7005a1b0c2e086bf0396039c6788cdb0b9207a467381d303de33b41f0804b053233940848d250656336439d8ce1085205bc3888c67154a109c0888c80821333946768ce7005a1b0c2df8cd70a9614a4084817519aa2a44402819687c3031c07381ef03d2339c01680fb039633c42e285bf24aa336c2e4805300a2030c66e85e308520f8430c8863000a32ac12294bc87c30884323864f0e1e33cc65582d502760ac41f0878a885333b467886c30b7e170435f873b19c21c4465141ef818e039c0f48ce7005a03ec0e58cf10b8a16fc92a8cdb0b9200d406185c108ca07bc2248cdd0bc6283c22241ef88ca00b406380e703d2339c20080fb039633c42e285bf24aa336c2e4803500a6030c024812d00e6085466e85e303de205c20841ef837601440f741d3805a031c07381e919ce100407d81cb19e217142df925519b6172401a8053018612bc214804903a611940968073082208544088cdd103610aa0e9c03501ce171407d85bf24aa031c66d81e9085234942578ce7005a072c67885c90c9e1b1c2e084550656214c66e8ce306fa10ac2f1881d175a00140e9838b2979115606380e701f6072c67886c30d7e1cec0d990ec885312bc0638ce7005a03ec0e58cf10b921b0c2df8cd708521194676854b0a5206cc63a4429818e335c016840101f6072c67885c900a611546768529286e10a222ac0c7005a03ec02880c30892337421585e3103e1f4c97f4449809611120f4c0fb018621b422c81e909920134016840d0d7e424c01a86c30a9211168c3845c858f132c0f441ff805a103465785e3103107a62e085c3293d072e2338da881f7466c6cb80e7808e02d6016840d0c9a1afc4c08518805b331c27a802d23362ab4307402d998e00b428580b51a6d02b60fe820f0422082c0568d5a816b02d46928454816b331c55681cb058e047401784f5005a039c3dc80b51b6235a468e85ad0082370c6e38d91144e11148ab820f041a37148808d76816b331c55680e70f761fec3dc81cb058e047427a802d0b6216a46b18d191b6636e40208d91144e02d46ba83fb041a03ec1a640b5858e04740178cc7220236d405a844881f70bbc2df85c505ea0bdc6c181e91a85039e163815f03960b1c08e802f09ea00b46d88d691a3a16b402080e71b8603ec0d28d9105de289c22281ff22ae1f049fe41ff8b7e17140fe820703ce351a0e5ccc7005a142c2db81ff0c2e07fc3078641198e00b42858d7d0c9a12a4163811d005e13d424184550aba057c69284531ad2072c68e820f09ee01048c640b589ea00b466386470c9e17042e281fd1a9a02d4aa981fa8c2f0b1c0af8dc483ff00b466381ff0e6631b20ffc60f0c82331c016850b1afa193425482c7023a00bc23085bf0b82188c56f86270e5a15846c9821f219e354430b845502be52346bb8d471aae369c12282f7088a07fa30bccc7005a142c2ae460f89ea034c0688d62861b41cc2b442c7998e00b42df85c1058e433c2b08623198e00b42e082c7219e15842858d0d1b22343c2d4824327ca3442163c4f5198e00b42858cfd01a234346be84830c9a1904682860f095234242d884450c2e13dc418845502ca34946808cf5022e0b1c1fd8cff1a264404688820f26660c3467c42c7998e00b428586411afa1934682860f095211546928cf5022e01f424184f519fa034468484451a1a16c430b84f710261f2c41987d5036e05a40b98cd501ae02e4a1e827d048a0b1a30bc4f5198e00b42858cfd0b7e170434e8d1311523442307ccc7005a142c2dbcaad1a6d1126224915689eb331c016850b1a6e1154b4484f51a1a059468044f582be05746c24455998e00b428585b6815f16fc2e28d4d24aa073a056c64f0b7e19042e28d3518d24a4a03bc0d91b4100b635f84f50a2a02bc8c48163029e05846968d85289a183c05781af036606d40d286bf198e14542e0802d02c6053c6dd8dc51aee34b422a87110422353c677803f00ee528402a91570f6a20843fc80ad0ab20d4425782ef0bd6055c6ce40af8d7e1454057802d019a058c0a781611b7634b46c281251a9e51346778d77007e183c6e284550e2208448c7460f82c61afc663860f08be14540a78d2d1a9e33bc03b81611b0a51346bb80cd0b7e170c20f84831b52185c8328d6913d2355c5788d47050e09243d79428815f1afc663860f08be14542e184f5007617042e28ccd199e04940a981651972330c6a780ed289a32cc660803f018e22b46d4861720ca46a465f8cbd22a62bc402d806d050e0fec01590a900ea0bbc9e5870f231e0d4422387f319921ecc2f584af015d22b66608ccd0d861afc669873b0e22090a30bc45f0b7e170410c86268c1f13d43078dbb02c63332307c60f01a6331c2df85c30c8213d432684a9083e115c231844100de35f48cc81250c2e155c41e88ad115e058c0a98165199232e4661804521520c4c8d148af999e369c016814f02c201146968d8522ae51341088d76915b331c2df85c30c82) (ReplayFast.packedGroup 6 0x1f544a8855b13ae1bdc3f0455b8352245c01b803b283e57cc610855b11b107be8df8c210d9a1bbc37581a9122e1a2c22b8039007627cc8fe81ef111e17fc82494c90ec6185c50885810c1e26fa2adc6ef2c2d115e22b855b006e00e401d89a5126623dc83586751422197c40787fd0dde1bdc610941f13ad203e0d48917078e25f23fec6d50352245c34594b1249225441c0823727fd1fee11687fc88af156c0d4805f00c6269447b82d5007241ac50886d30dd6115c0d48917006a09c4847838123be25422adc1a9006e00e43fd86eb122e26948358a110da622744a8907f05be25f41c096d7056a0f1c2ad47fb835200e448b89a5126625f4114906b073641a415a94cd14211f862c087628fab0f3495c47d3a2961f36875962e8f9742248248589079e18da2adc3490ab51eee82587688ccf19f435046618cfa4da2163c03900760b1a0d4c4f5035116de36991fc8abb19f432c93a088ab28543088a228353018c03285b70b8e18b42ae86610b6e199c22a86ef00c2017c031806503524cb44d086030f75198633085b70cce184430185ff265a4d8a3e0c035007638e48058489205919863e084550cce16dc030805f00c601940d4866100c6018402f80650352115433386ef0b6e171c316932d26c61eee3dd91688f8316dc333830d136e1f2c4f5957908aa1bbc030805f00c601943e047cb88aa1bbc030805f00c6019430187c18f7606a447f47bb8d9e00dc01d88a3106a1c4c2a785128f73416483c88fe8f5f08f496a82e5226207e438594db20b91986330867d0c2213bc87e961e8ccf11543b0855d0b6e090c21589a90b8e017c01c803b00c60194610862d0a061e24277884d205916de33385b713c5199e2db866683df1bbc01b803b0d9a4a1c0f788948f0b13bc9c64667836a25d230bc58511fd183e2ff86110c06275c95f93628abb0194030805f006e00d401d8513094a15a4839850088ab00dc01c806300ca115427a8a2b144a183c2ae89b120d6286431686cf0c2e10ac51691b70dd624ec3c48ed71eb60be417b8e9323b9186637185188abb10ac2ae461788aa13d451586f1265a2882307c06100be00e401d806300ca17fc30894c91435157622a84f50aba16de37391b68abb28ac512848300be018c0328a190c5a184450385030f1213bc816430d80c200dc01d8065061a144a27ac03b006e138636e8518899716e48ce445588aa00dc01d851300c20194afd856888af195432f86592b32284222ac6fb08aa5af446081b5119d11560d281a312dd112632c874e888b261c215c6e3236d10a601b803b07c31bac28c437d8d7a14621afc6d505b648fa163c6db24e50a666ec814f1d4107b60918eb68377197c33388f4835306a403981bb05320b1c05b83df002a15f4b37843b03f207b4a6d42c783760a6405b83df0afa04440cf42998afa06a4039801503760f7c1be8111058e0a6486e84390b824cb414d835e86fb0df40d4807307c226cc2c089b687c316142c589cc86fb06a4039857d2a86271c1be89df0afe281a1bec1a900e615f4aa180b303760f7c01b801500760444386941f058e153421c932d06bf07a4a2d42c78e1a04840fc84390a990a6e99681f90e66048214cc70d210107b6153823305ad06ee0d480730afa550c0dd88e303da11ec2be856c83df20d4925851683db231c2c288ce83d31c340e8c6eb264d06ee0d480730afa550c0dd81a5140d06ee2be9543035201cc0dd858f0b1241cc4e641bb837616442c489b68377271c2c38a06835315f4aa18047009a07440d481bb139106a6026857d2a8607440d488e321b627842bf8a0a83a7012c02386510c920ac20e8c047009215f40e881d32d1607a4465858b119107a62c785911369074e02680490afa1f820e8c04d008e15f40ddc47b211906a602680490afa16343f089e0832f115cb2f4195850e0b120c7c701068d04a608a8b2307822c4208ac3cf07922c1a084d16124a210f207dc50d0d91039e308867d0cbe1bbc8a588a5202a2bfc8d9938481cb18441f440b18162400c25a8ffe816312ec25b8ffc80a700b42068a3e80a300b420693ea809f014c061802d019a031c07d804f27f232cc0e5829b19a632f41638cc90802178c0288cb7016232e4074816b01ca10b427093e281cb0b1c664852d0a52334466684cf173d02c601682c7199210046a794b9196a33440bb852d101e0452028c0cd009e03ec9fc81cb19a6031c659829b197a0b1c66485e30162011c83e8050816300b42df85c1007203945064051809e033407d80c719660a6c65e93f90396334c1638cc90bc6011c01686c30c9e1b1c2df85c11972014401b81290162330c1be8bad06be331414f818f289252cc2a28cd11f6605c410d8aa301cb172465d40b180a200dc859804f019a03ec0638cb3053632f49fc81cb19a60b1c66485e3005a16fc2e08b6319761724058818f154606a460740b199721b0c323864f0d8e16fc2e08cc506fe05bc5d68aa3032202c43c28d1f16a90146066804f1972053465a404f81f6034c0738ceb1af2011c03d829b1b06355402780e5032e0142072c5c50b7e49546a188051a124be412294ae80a3034c07380fb005a17142df92551a8604242e48db519d60a6c023803500f6442406186c30d8e03dc1a3822300f600d436185c10b860a7c05c913f032a51d484d81310a91))) (q (q (ReplayFast.packedGroup 6 0x18c14080b126aa00d47a68ec505ee3ebc1ad872f064a552201ac03503de02c49aa81a904fe245c274867f0856246c332805f00ca004424184fd001e02f425c8039050e225c41f869f0bfe0a0caa48e5d066a0f8c772818111690a1e33286d50e961d24246839a850706a401c803b0bfe17242ed4035835209fc48b84e90cfe10ac48d866509721b5402f80650022120c27e8061006e00d401c803b00c6400c7148ecd1ea6123417b82f90ea23ec444b883f050e0d6a058c1a904fe245c274867f0856246c33284b90daa017c0328011090613f400780bd006e00d40098015007200ec03181fb0872244c058828d050612ec7148ecd1ea63da424682d0850706a413f891709d219fc215891b0cca12e436a805f00ca004424184fd001e02f401b80391cba38f41418e6105a30be43a885e327190a3621581a91236199436a8037006a00e47118ec71e9e123417c87511292225c48c883f050f0b1c34f85c9121d0a060d4827f122e13a402f80650022120c27e81ef002a494421c828107ea40aa140c1a9001e017c00880bd1d1909fe13f828d00be06a4031828105a20194008848309fa003c05e84b9006a0bec15b84bf04920a1c6e842fb8cd208a402f81a900c60a04168868d08da0194008848309fa12e42158037007235947588f411ac20bec17c88672a6e21c444b86a50e96288a13fc281085623dc13f88f8851b13a41464287806e00d401c8ddd1bf2381417b8289050e2762140c44505020a3627389f2850310ac2228a230cca12e436a87410d1a017c0328011090613f40f7800f035202f4031828d19d20a0c8fd8897111e55f4b1182d512a2399c1eb82811ced0a36222842b1446199425c86d50e82017c0328011090613f405488d907ba0a2414685e110ca223c8fe89f28bc306a402f806305aa35821eec42b1446199402f80650022120c27e81ef097200dc01a94b112a20f7470d815b1d7d12fe2158a230cca12e436a87410d1a017c0328011090613f40f7800f035202f401a8039007635047a68e5d1bf202a424688d923f6225c447957d2c460a344a883dd1e95111602f80650022120c27e81ef001e06a405e842b007213a413f84451a82351472e80a911be12fc1f18f4a897f196c144828d228221944374445888a10ac0d4805f006e018c16a898705763ac2222c4b9085606a402f806305ee111416a898705763dca222c445085606a4030805f00c60b544c3835b05760b1c7cd8a150e5e17247cc4445885606a402f803b00c60b544c382bb1f1509fe274865b00be0194008848309fa12e401b803900761d0436a827f0e961d241cd848d1e9a0be4762439b806e00d401c8ddd05f237e2141c035007639fc2468dd084ff13a432d868d08da017c0328011090613f40f7800f035202f425c801300c6225c447882b107e1a9434f85ff050612fc674842110ca17d413f81fb1cc10a0e274865b006e00e41448283050e21946a98d8f1a0e350419282f71ae5004600881ef83de263c512842b145a06a448e84b9265e225c41f87bf0cb2566c50385ff03de2894215898f0352247415d805f00c60b5401c803b09de1e3c4d88f8f0ab62862008c1a90022178448c86fb2bc206a42f0842b088a24041cd82b3006a00e43fd827107ae0ed22f0c39b088a0aec3d488c1034a25ba008c7a9102206a44808445102e20441cd82b30d2a0adc387806100c601941ad88eb101e19bc38385e112f2004491c48179022111425c842b03521ea44c38901127e2304409c6592bfd2046222839b05761ea40d491d6888b204c4be439b873625f4222881109720e6c0d489010cb20ef4a5883d7127d204638395e0888b11141cdc7a9073610ac4ff439b8d2a12e40d4801300c60e6c40886fb102619649978897113620fc3cf881707fa0d243d4881d0356242ca5887bf1032252a40ed32f112e20fc32c81a90026018c45a94b10f7e22f440cc5ff0ffa00442fa81fa902f204437d9670902727cc3d481ab11b1204625c81a900be018c16a842b00c20d6c408881318412046031806106b612e40d4805f05aa10ac408891910270d2c409481189724cbc447908900c601841ad81a900be0b5421594331022204e3c98f7690231a5425c842b069625543c992c8897307bc49d88110f5224cc0d488fb12460aec02f806305aa1a0421589370cb21d040f7893b006e003c00a803b00ca02f4493892d0a0213acacd8e671f3635844388793283e24ac21b857f1f223e5c25c877510ce0a347c14811902222e22a0c3b52a89004603080110a8120468e98922901f00d401c91da8a830f5c89382e50a820d022f0c1a90026018c2f081fb0ffb1c1c1eb91b8849b3e04704824d1e891fee0d489530576239a3f0c7570ce60eca3eac2e5068d02c60588e7f1d0212cc73e47c189163e2a307c2db262507be0f7842b10b9156e01c803b2acd13d633a8035007200ecaa384aa872706a402f80350072018c33a823705aa09d2186c3cd0ff507be0f787470ec2018402f806300ca0c34241850309ea1e248db86e70c5a1f042ad860f0725156e2ba84ef20510c3601b803b09c2156c4cc80370076144c2a781ef236e26a437386ef133a59ac18689948c1f18448ca455b80be019401d8035094a14048db86dd0619115e11b910683df07bc49986d50352245c345845713e647f444790492112) (ReplayFast.packedGroup 6 0x13d20f1c28b088a134c0f184bf8356262a0f1c44503c617e426b84be83c719ac370922b00b2006400d805b075e078c08085d90a2a1cb40d5898289af16141e7912f1142418493b44d3919206ac4b5428b888a016400c828b1192271449486e112620e049eb870f00b201742a785690dde2e744a387cb1102413c4b5428b8dde111430b88a3106a0a2c47088bb0dc2134c2a7904f1185134e02c801927ad0a2e2228617114620d42c286ef009a0124145893909a6525c2a7904f1315134e3878059009a011c02e85a713ba15a42a98e8e851711142c2828b0857169c21584288517185c45188350b0a016400c801d00920bc425f828b02024a02178c475226d0a2e2a786e10dde16fc02680470da20a2c26b871705b20bc42ff90bf1c7e142c90444bf83562492145c54f12620e0434486ef0036016c36884d70bfe43cc0f196852c220a2a222c8d31372164434484450b4e134c4cd84bf13ce14fc12186ef2c0e228c41a85b70a9e156c50185c7125e413c4b945c78a820cf44a6880d11e5156e377960711421e6c366855a8b6f013402494968ab715ec8fd4541875a24c229fc04d0092158427ac6ff0a9512fe2c8801d00ba171c20f84bf09a9135e377937f2c0d135602680490a221af42a544d393720134024949700b2016c02b805d08ea44dc8ca88d30b2212fe2a7856104864bec4fb44b980ae005c0044491a4561cb4904444591a616442148591008e1114745884b1336122c9fb8dd288ab013402494a8888b013402481731e0612d4784442b808e01242d88e8b02e63c22214c04d008e247a208c463083a18a21faca391466109c51a43dd85ba4b9a1d2c4d709a6194a18dc6eb06350e7e2d3818b20f50e6e00790cb2275031600780c4820f05ac08343938e2238ba1adc40108861042192d4770a250c5e26a80ba85f71c2c38686bd05ab433c21e845b0a210b4683b82dd07690b1e37f91b4851b01ac034862a850f1bcc33f84270c120a0e2f2882909790a0609092b1068109fe36e8514849f11949a541ef86ae1bac1728b0f25ee496ca7a95848377195c379855326d506065368a750cfe29a423684e90cb6060453d87430b164a348818a73114a20ac41f81bb0dfa06a43498a45049e424435b81ef14e106ee53a8a690cb613a433f8a7b2206229441f882508da29dc3c5954f14e219ac3708491126206ec1d78093146106ee53a8a690cb613a433f8a7b2206229441f869f0bfe11b49468a73265a093a0c0ca7514da06ec0c08a6e8377225c4448a6d14ea29bc0dd8a710b6e29e43c38a770de6154c9c341bb94da29bc424857f14ea13a42df86e704fe297c0dd828084ff29b44248a6f0afe29d4274827f050329dc2bb965284ff196c3c38a6f14f2060444b88fc830315fc32d8180849f291452f822d0e8a29d4534865b09d211b433f84af14f60f9c88183cd114a210427c8d8e83df196c274846d0db616fc33f81bb14f61d0c2c5928d220629cc45288a10dfa06a4412882b107e1e6c31f864b2282424424882b3056e21040478a310d5a09dc1d783811cbe29e20ddc65b0df61e1c5378a790afe498452a86d523fa225c0c0c82b0302222c53941a98cfe20fc41584e924990606277882b107e59a4b6580b188da19fc25e406581aa150a031c57b0aee3282030c6ff0dba4ea202fc65d04520adc127403b8dd60eac18b403987f63eb201ac6750472026413a401589de13a45df4013801e01cc8c382230e6d004631f864b04f1003e214842b0352017c00780150072018c03284b9002202f40f7801305aa00d42ff80611236288c4e189ad130e156c01d82bb142a115447c8601039a1e845148a1d1cb625642fa80a9086e257446f4061802601840088995134a25840d489050cb212e49978897107e566c275899880c300d42ff81a9002212e42ad803b0376018447b88e711d623bc9978897107e5ae4478406189721b540d4801100c2245c48389010cfe0e7c275890a80c312e401a85ff0ab6018405894dd12e902c601a85ff0ab612e403086810daa00441cf94dd137613ac4f14061807600d42ff855b0352017c03182d5097210ac01c897d1422254c1dd9482806b004c25c8039006a01844d2897d007623dc3ed906b1421018601a8013097210ac3408061130e258436a8659007623ac1d282b71ad5018601a8013097210ac01c8037135a00ec47c87db20d6285201dc1a900be018c16a842b0726150201bd6b3265d00d60d48013002212e4215891b122e241c48289010daa19fc9cd88e707260ed427a40138022004c4b380110352004c48389bf0d0210ac4e1866509724cbc15d8897107e1a9427789b6802709fc0d489170cfe12e4215891b0daa13a400988e7073e2402009c1a904fe245c274867f0856246c332846d00be0194008848309fa07bc25c80130072018c01a857d006e0a1c44b882b107e12f434f84210bfe0a0c2fa81fb1226178c79d403783de12e401b80390076018c0328f4d1d8a0bdc7d780b1030201848bd8627058e18aa030c06100c61faa0c0c1ef007612e401c8f4d006e3b1417b8faf016200b40088061002a018c0329005030217d4aa4917b086e0c84a0d853e830306a400980150076018c03281fb0872244c7b285e31ff902c601d8775200d00d60d4827f122e13a402f80650022120c27e81ef0972018401b80390076)) (q (ReplayFast.packedGroup 6 0x18c411687410cb21a0415d874f112e223c44d87e3107e2104844879f293a0a44acd95a32aba1d441fe80cb09620814ab248f7a19e137247ac2b720b523ce20c80fd005523c602380d7217923be7af8fde91d71964976969491cf04d498741db83b62aca472cded1c5e14a471248df80fa052a3a6c389078643dc45090610f361d343589074901b13a440648dd9126442c88148d98cde08dc1d5953103c22c6ca9148d7805206fca93841e919f03b40c5814a801f003c85948cb801e3eca09ec00f0279231e00790e4918b003ca7b48c1801e253a45fc00f228922f600789448d73003c35c48bb801e2f5245cc00f24ad22de007927a916b003cafb48b1801e5472457c00f228d22b6007916a9017003c40548a9801e422a44ec00f29e122460079620911b003c8cf488b801e5582444c00f1121220e007933e9103003c6ae486d801e4112433c00f15ed187e007861e90cb003c8a1408d801e0232431c00f22f9217600790a690ab003c8874853801e4482239c00f08e5213600791089067003c8554831801e426a015c00f005501ce00780729053046c8ad47c190521f047ca84891f191f0624687c09053381c70284871c05208670c82491e91207e1b683b4903b59540164819855e50ea40bd6bf1cbd204634b868f03f5203e0bc918285270efc149480d8cca4bf23fdc70b19611e061c787808fdb00c4b6846cf8d9e48a23f5c6e72d051f6e33188548d6f195c35b40b189d202c208ac3d102291f5e32489f88f971b54532468d87161a3201dc2df00751ebe1e987ae8f73166cb3747a58b321f5a3d0c2e92b210c76375831c89ff165427f478b825e04c439e475f872255ea3a8c3cb2ae11d263758a4e8e2f529484c46e18c9258b235bc67b22bd1ab636788828d1b1b5c3f646878daa534a314c4672139185e01994528bf3012ca06448f8cb6123a2f0c20d21fd174e37585d28bb70984a5745cf8b9e3fe40bc8e968b9f05f40bd8e7a8b970fc47d445c78b8e29ec2c38bf48b8f16242c28a6a8b6f0ea41d083a71585156e83b956286c31e6c83082db148218d41b045418dee534227ac3ad1d8112e600781490c9211ec8884429801e570c8b241e383c627dc0da897e851704dc98341e383c610a427a85410516068c4b9442ba18203ea145c28b03c610a4026804709b611ec222857d0ab645a445288a123661e6c585842b0946103455e84b9226e285a215c047009a078c222842909b613d423d84dd0a820a2c2ad857d22d222843cd8b0b0c8e016400c80170ae2052c2db842b135d16de371904721b20eb4a8381010d921e4438c85148ab710a414581e309ea0134023847b09ba1a444ea969511421e6c2ad8b0b143d156e21481e3009a011c27a847b09ba1a444ea9695114a20fca5a89150ab6268c25cc6e30971156e277865b2b3625ea145c1e3085213d402680470a8211ec26e86910d96156c4f7828b143e12e421589a285171b4c1458a0f05e2268a2adc1e3085213d402680470a8211ec26e8647296a11142ad89d1121a1a1c45287dd0b6e280c36686d513f60f7449745b78d621aac3658057002e1d7c1c093130b6e25344cd83af273916de35886ab0d961d7c1c09313129a0eb41d7892f2c7a23ca215c4ef0aee10aa145c4ef0515156e0f1842909ea06942a044b983c60134023847b088a12a400c80172c2a12e41d7948e8a830134023847b09ba1a44a5a844500ae005c46988cb116e236c46b86f72d2a22948d9883f0a82231425184a9081a156c47085b70d961ac4b0a8381262622fc1d780088b6f11ec023804d088a1374a5a88b711b61a4446b9695114a20fc2a088c5094610348d985b7157a23522dbc04d008e11ec46d9695114a52d445b883f0a8244dc462455b8cb20bc446a86010da6172a2a0c4ef0cb6566c46144f5a0e6078a26bc6d90ebd135678781731d2912fe2b0827e888b18fc32184dc83c7078c214ca0b034a2392145c5750855078e0f18445003a017425f858509ae0a2c462841f09ea10a42d384d50a7e153c3dc88dc89eb15dc462428b83c6135c46a84bf088a0a2c47088db1286235c27a85a7109513d6026804b00b60174a61853f0c59135e0d2844489a705cc785419584021e940ca44bf89a61112215c04700921502145c0570032005c23a86710ae2564c9c19689212a052c886800883c711140f1828b0856232449486d5097e22843cd91fd05e2265a25fc589009a4adc8b489bd20862422215c1e3088a15e425f842b088a011c024854109d60bc44d344bf88560bc4462442b888a161414581e3008e01242ba84e708523c1c74485a702e622ec36a889923fa153c44784d72092185c46e428b888a078c2df842b0aea0a2c464858509ea10a2145c1e3085611142ba828b008e012425f84e70a833c1c0b98e8888570a2c22281e30856232425fc88d128d10ae1458019002e10ac4628475291d10ae2228585085616fc0f4428b888a0a2c25f81a5118912fe22284d303c611142ba82df0dd61d1c2df85850b9e10a42d390bf09ae1e32145c057002e19b4ac98b1b0011078e22281e3051612fc47044f583d2169a145c5bf0032005c2a0814b03d2169c2b741e3888a013402580470516134c2c281e311c2237491588db09d614fc2d388cb085240442d784271d1e235c39687190bf5078e22281e3126212fa26bc04d0092) (q (ReplayFast.packedGroup 6 0x55ca51acb7109d62dd2481c903162a0adc5674a33aa860f8c140497992f2090a517c12d27e604442b44a218e5a51ca1f6ca211f560fb47d34a2d9d922fca515ceb1029a3c6a514c659271a288a513cca9195a3292512cbe509de302a511c6d51cbd2776a38932513b928861f883f71f79287e50f816f02d63baa50fcf1902ea3b6250ec9d914fd286e50c801512560b6c340822d0d4259e41b34045808a01047804a19abea13ac5c14a1788d218b4a55806d141d27b64f68d9f1825278e31289e2887714348e040b981b224fc16480b9017e008c043843b2d5928560188cba93c70abc8b685689333291415b8a308d4f259c35389990d3a278a23cc4db08b611e23e8c7d112221462508c4eb09de2f6a4ffc9ff154a18245514a0f88b646b2506c5bf0dce532485f9472940f501c2d28d5893ff184455449fb8d8214624fccdb10b5236ca4f9c11702463bc2140c707050127b630893c29333266472b49e393c605ac0b88f0893d74ee49e390c8807f010401f49d782f6390a1fcc9d71f4e0fe47b949e9857628ba23cc69509be136c23c843a93c73cbc0bb8ede8d5b090c54786f304861ab454b49e19db205c477645eb82d605d40bb8f288a9b51b438293550bd615322ecc40d005a09ac137825d0bb2244432949df8ede0dac36449dd8b8a1b224ebc3f707f63dea204c409086d104e0168db1091a00c601885c9089e104a01fc043007e391249bc937186d271e986821b264651c24e1c04b042a01ca4cbce6b02e63bba4bac4ef09d6265a407c5ad0b663e720f6c80f1cf605cc77f4125824a07b2354c6a912df270c12146a78d4e1dd44e3493f808e24fa279c0c313ae011c03944f192de25d40bc81751c8513b627984f109da30b24ecc4ef09d629f24ebc0cd01a6031c6e849cd9ee60fc47c1490f8e02243a4e4c17302ee39a2269c4d31d19035e02380d700e5271e4b38252938b044c38390ca93871824b0146a992f218446174181830229aa353c96f04a518be354862f0d4d26fe2d88f9a937b19643668d6a8873118c20281970c3610e24ddd1dd0da646aa481c2bf05762ada476cab505762b32474c8e912060adc47649a79cde083409189a6936f0acc1fc8fc8936b1a4caba49b39e6205ac78549b187f63ed24d6c5d10ced26a62748bea934f4a7c162492b964a24ac593498fab56263a4d2d2410a312686acb80bc90530104414499d9e2a05cc74c499982f605cc788499582e637aa474c2bf057623a24c7cad3056e2c621a8d67306a109ee13d8112930f037c28145d78cde1b6c2eb4983806648b24bec7750f1925ee320864d094d21fe18480fa8feb1bac18586c88fe70984a9d4105820a3dd41038f46820b08241068f4280175484004866d00fd001610494250fe61fd43de80050016041214cc29902c221fa4bccc2109de13ac6184299a3a20a624bacedd02e6394a4b7c16f02da05ac725496782da05ac0b88e4c92c325840d181b514b1258652a895d834a2dd225bca37036a28c2245c4b7091638d42438e20891712242459008896f401c716848d205112ce1f784b709663a12410c06905010936104820d1e89092e126824b1041256662b82bb1665255620a802a92a721ccb344951adca00aa4a7c40b0055215e18290a2909f1bac2e0870b264d1f7e11985bf0cde194a183c6eb060d0a8e86f85a705460a7c3bf47db8d82144225ac64d0c8e1372000c4b50002511a3a0c0df08be51ba2eac1bd053a012c23185d52172590423989108d771d0435d454185b60e0c36a85408cc71bac93845f788fe120440542539ca205cc76c41cda4ee418c2fb415584560b6c33181cd109e1f6c95d908910ae0d9c3ef815504a5252e2b385652152596a4a3c6410ead251603781010fa1250eb1890d8927f0364039493b88e21a4426e49398092012c09049378c0230e2499d06305a50866025821900e524b60a68ed48bc3048c2f0492b969a13a459a49298dfa189a493c6ff2309249600a8bbb1799005600a8bb909d62eda491cf1f1e621a7479c484f8cc6213a48fc5870b06316a48ec91b151a2a842bf8a9492374f442c485850b022a1a48ccee102e6395248bc38d0c1d0f6696a82e507b2051c0a4884d0ab5245697b90b911f5244e23f84810055241e4838ad4921f1bac1ab873692170f5c9a14909845a0f341b24907836a2b9a482c47f118924063648511081a00b247ec6fb2d7923ee16e8357063523e630092ba8f5f1bcc87488352566179428f871284a308a412844858cfa08ac15f83c3070a50bc2a2931510de1212158c693047a0f4c0fc92d50f5e459c04182b091971bec8bd8fed0e6d22e603792789137087c112831a8cd319a487a47cd8f9a5a52435c78f0e691fa6341874c8fcb0b6c265410d83f204323e8d6570a291ece1e190f720c64b62064c5610485001e06487e90fca1f443d9886b000e02aa10ec221043a09c21b0c38f06c110d62c98434852319fc2758290897312e415f82b7162512e65f182b51655074e11e92d507a6074c25c47eb8cde52ea3cfc2dd26ed1b1636287eb23f21c74443410d8d224c0c21880b707be0ac411f823b101600ac086955e8ea30f34971463184364dda2a2c22b0cfa0afcaf6950289c7084cab74435a57e446c10c81f7086a1c2c348957511721514b24810f025a214c46584e2852316d4acf869e8197) (ReplayFast.packedGroup 6 0x764fa84f9012a1a742b6847f0c86231456a805b00ae0b5c00e49f982c2381a4fac36d076d27862b390a9155a2c3a4e3c56f138b222c2b38775138a512c58790a8938b1b7444580010e621c643c38775138a500c4e349dd920a15c24e3c7b125562a424e2c3b707ee193c30a837a9117222c30c49818286202a445c78700020edc1eb878700020eec1db82df0e32222c39691910c7e191c995920b1229222e3c387190e621dd444589758c2a1862445c7750f0e1c6400082f90531218e16e90b685f30edc17c864f06f50be61db93a707750bd617b82f905ea3cf2426ca25125624944098a349023276450e84e915111faeaa182808c2b512c58545d7837a2042279c9e102ee05ac78e44e184ce434225ac8851d4a053c6ef412d825a271224cc3a707320e345d94495892a0e1c1d08a66892b297c1ca8a7888bb1cb49a8445b80e24d3a21bc63f0c96191c18382748813058c0a98dee87ef0fdc07d44078b821c0c84b83f786122a421a8d0cf06f90966111893e84ab21fca2a87b12555086e0b08df283ff37a40ad8e9a8003453400041f182664fcc2b441df8d8e4ddc52a8a7114e607fc6a441bf9b2212d204bcddd02c63b2a03ac38d074e2eca000c45b0e5a00042eb91f90fd6077c38c85bf2656106428585670aca01d49fb8073012e202a03ac6190b7e1b7412c403f85760efc1c38f78800306fc3b8800108b61e1c2b387190aca1b7401f80750a16086a03ac4f90cea1594280805700a601d427084952656105487d8a7d0ca500fe000845b0e321b7401f82550a1607c41a886410c9a128c9fb898086a31c642b3840684ef167446f857084ab116c38c805304aa06fc01f86190dba15942ce8ab30ae201f42ad42638132026ca44403f837e1dd4000845b0f0e159c38c82630a1621fc32086c70c9e193401f84a301fa0c4c13a8269a79215c2131c45b0dba014c12cc78723e2471212ac45b00a61c641a8421b89f24d1c33a81f10956193443f41bfa7be116c38c86dd000227d40df87b1068a15b20f8c271156a1ec20dfc45b0ace27d438c93df10fd01d699a850109f24d1c02b867504e21ae413b84ab037e4cac20a81e705c6219a000c45b0ace1c6439885650e5a1b7400087750ee201d428581f104c6086c3d894bf04aa277420485f901fa01cc04682cb050107c622d87310e321e1c00087750ee201d40f885670dba0fdc12c82690bf2342ca2a80ef1116194a203d1f128a90fde22d87310e321e1c00087750ee201d40f88af708b6000439887190f0e1dd43b8807503e2159c50a41f18ace095c132887f0bf21b1c01f80fd16160236a2581f1011900fe854803e80eb00043b8877508b615943c387190dba014c03a83f70436590412a85f906a24cac4888407264a11dc44143f78ee21864029825904d201fc3298499282901d6029856504ce095c32985f900ea0d464fd91c880eb4cac488840710c611dc532403f95620ed2000c45b0ace1c6439885650e5a1b74122845d13ea142c5888aad0a1624d410d87b1297e271c49f84f3279a170c2e0802d1b36129417780fd007e10dc01989f9156e0254a0086150c02048c4ba87a722ae21343fc807506a2068c1fb800093f317046c189f91aea348c1fb8c04962324d438c87311622037459986c70c9a4ddc9f387d096671c6450a4b2b834606d44694b11942a2bde320864f04f12856955945492eb25d44f749f588b6159436e89f3a9de212cb2d445d88b6159c38c873115ee2ab422e887e882713e4027888108262adc4fa912302462852209c04f1996350c4f9841290ff21fca2a4af788b6097c57b4b0b961e28fc1da4af780a61e1c36e88fb2389116e22d8ae7a26a1e4a56ac6e70b7e142c3d885de959b41ecb1f8570956f30bc62e8c2f09d230da55ac6410c9e09da3d8c13101de4c8407d476f802e052a296c76f13d9025604a8e1702ca38ca04ac16102c63f7a000c7b50f6202547078dcf1bca38542968000812b058c04a84891f892ab60ab96d529e91f46a44809e8edf068c4ff46b98c864a1230cc61902c205740b28dde8c3354e40af81631bb117f630886091885116e3b7876d08b6143409885fd020203bc09d87928bfb0cf43c9445b8ede0abc3b8805308b609bc12e807f0ca611d404f4409a47a102222dc0530ede1db43c986e30d7248f41f589a50bea48ec2fe8619263e116a2fec6b90ede1db43b887930dc626942fe81f90ee51ae63b7876d0ee2014c3c986e32d0a19cc55293510fa24824230856900b2167435c47d18ede1db43b880530f261b8cb428673154a0cf43e8861908c24cac2b4806d264a2aa651c85708fa31dbc3b6877100a61e4c37196850ce62a9412b865320f61f42552d329294a16740a5445b8cde1b9c2ef82752656106411c880a84db116c21e425b84b609b2551d32b09492a56080870701dd126624c8518952304c490a476f8ede15ba3b9d2d7298215a23b7c793193e19cc09d96850dc61dcc3b794a526520f8c0a54a15805a058c2438a148be30974a9385d8881355242fa84090be12a361fd83f31f552a1e33a84a894fb08e4532c8830769293e8f883b487370b9c1cd41938cfa064a11dc2a7055a012c328823b047e253a520c6e72dde00aa3d5c6e70f550bde79f8f7105ee3ab251fc3d725c1266e4b584eb12e5007600e8975083e1f044cd4a398c86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdcc2e8802726b9291e1dc8733000204b44cdd44b050345ecb70899a84330bac01540e38df60ee40968001031a45ec91087332896038c111828081c704b41dc818d0ace062c39984692896038c10c4a35a9d65232515c07d06de052a50ac37323910ee637d86dd025a014c994859d077241dc46f424783da091a1dcc0010df60ee450a86dd09420c7c39b466b8dd6207a1dcc61900021bec36e8737238e28943bd859d025a0db4013856b00a614643648aa5083e0c0c335866f0771289630c80010df61b7439b812d0efe191c8e4863f2d0e0dbc18183b4943b38b40ad8ece942b4cec3bf4a0d88d218ac10f947a93c3278476981531d4d27e60a6815d1e4d0fc633a825d0ca50bd61f88f7685e70bd475582f31d5127a685d850b094904b683d812c910b371c0a98d30896b221425a815302c637524f0c14d02be3cd24e6d51f06fa1dfa08ccfbb1f4a40b480f900b1e2a046406a8616938f19d411a8274938b18fcb2c49a985ce0602148cad915a62b3c2bc829092474bd41ce8ac08433086409043f593522f7a123c8111faa3e6c8098f55048e0fd2445c6d90eb5207614f90de85471b1c40e937702010a66491815311d104b60968299055e15c48b286430c92549410d42998dba00041518733138a359c2b385650df6222c09691c90532159c86049c58546159c37d812d0ae245948e4848108fe430436e8519285a0d14051829889e33f840a88f348547159c00086fb0dba1cdc27882a322ca1ba6a2a830501f5004e06e80128547014c36e91c10e6d04b6374812d0545269e0b18df09343053c0a98e2692c714341fb469d9c1238e434e8e2c8dd3258c000812d1032116c374850d0e0e0fda4cdd117050126664cc8f2b02ea3b8a4ccc16f246d0a8e22d82af054525ee02e80590ad125de75a8ed70d3a3b3a4bac16d1cf513c6278877e92c704b400082af0ae2120404f83e092ab2a0c52b8a612962291a4a7c6eb061e1cda096c12d02621bec8b2887e91d340a47d0869d2071222e06e93f700251fae132952089db13b472c81731dc51f064f489988dd317042df8ba1155d0a8e000935284a7094c15144f18c9215c2276c16d02d6393a21bc0d900250f866f184b4825b4144096800107c21bec4a182cf22320eda1f0c001128613e409685650df60c1e1dd83b70dd24e9c16f85c109d90a8e796814d1d95094e0af81531d4504b6828859d086e1dec2b286dd0df600044a18253284e04b419380f3259217042df873707c20ed2129c0010b3a250c21b877b0df61f0488c825301760a8c18344ed955e0f8644d8626860f0ed469d83071551094e4a183b505de13e42b385650dba13c48e483030e6e094c1f082650be50f8611991ed05560f84137807f0ca611fc441425384fa091438784ed1022005409b87eb04a60b2c0098b2b13351fae0d189a68f83250c27c87c109e202fc86f8adf155d13c627c8db909e220423e0c6fb23920dac52744f19ae234c221bc6dd0df600043bf8647128604b437d877f0d2a1a5c27880bb21be10dc96383b489e313e42788811096f3b3c0a68f3086f70dec1db44a180a62a8a22ec15f02ca054c75044138862202a204d1f1076500068a68000880f11c489b41cf839e05944fc41cf9efa058c6ff4199830a50fa050c07d014101164d08198803b2a344e64001803a011400082af014a523483d4045803a25dc02287c1039e12da10dc21b0812384c0a78f2287c3086415280e2843705440b2821a839f073c1f08045094203f4098801d0ad21e4c02e83ad117a15ba0e7c3e1008a1bac203826d061e0c4c18484a129ea04c4285801d0eda116c22e8569141a0fdc02e93e1279a073c20943e18fd60f8402247eb808a11846fd91f08f831f044bd91f08f830114206802d23e11a9e1c383a1073a2b2a30ac16502c638422facff507e23eda25bc01d008a1e4c823864123e108ee11d816302be375a250c59d2daa0116022850d026242a42b7813121521db48b28a908773541c1dc42559efe05dc77440458c32014c00e804500021e4c0f883b30dc609544ef8053003a1e4c371812d08b64d543f5425580020ecc02295288477381c0ad8eb2808b186400083b30eda00743c986e3103a41da00ec6dd0aca1c642b3801d008a142c11d934704aa11ce320864d094508ee022850b003a159c38c86dd04aa0676320864d0955011600e884b003a1e1c38c87310dba00043ba8771008a18540ce948d00ae08ec17cc81d0a321284552423b80fa0ddc40e89a5265206020cec7310e321e1c3ba8975008906062398955129d011683d801d8ace1c64398872d0dba000427c801d29fa0294a1e80a32a4201a40118021003e519c0ce850b020208ec55681990d4e20440c0804507f20fdc1898d9b1aea358c0da8d3d0bc108ee285872d0bea1dd43b8823b03f64bda0cec72d00020074051801f2a4250f4a7e84f90ace222c0ce936103321a9c4088181096e0afc515419d9116000400e80a3003e5484a1e94fd09f21e1c2b387190e621cb417c819d02261a9c3e0488b80020074051801f2a4250f4a7e84f90f0e1c64398877505f21674a1384f10f8320441fc8180803b13e43c385670e321cc42b2872d0002222c28589c5138e03b485489e113ea00742b6847f0c9a022c46293a70296016c02b96bd05ae23a41fc87c112c502567e881611c4d) (ReplayFast.packedGroup 6 0x208405e47238ac21c5eaca87908dd31c1437f87908d53193432384de8cab1d4c39187928c4f16c4631857b1859188615182bb125518560c6884b24a653bc0a1881f09fa0c6c9fb88828bfb058c71b45dd8d8e0fda27ec56d028a27cc3218651044642141db44d38dce4d92259ca270af6002223cc3c707862c22234c6572a1100262fe8008855318fc32282a885ef0bdc0a981631be90b2e15d82bf15710b2616582c900e51176234847908ba0544752447982ba11a6234845d1d7511a622e814d1e4510ee09181171de5001e00382c487eb1964ae5435188e60fda17bce31029e3cca04ac61501290bce5188a7114be1a3452a42a394220fd201dc93b00750a46a57861884ef244c2b8424b8dee183a05dc04b0386060204bc09702b6057c713403b88e24cec47b84a4802b036c9124013807605ac0b88f128023406471a814f1e69000612580008013313462340018012212c14880010012004c17b801101ba0a8c05d850b24a2005405082f304ed0a8ea2f82a285ef4d34a7a42918026002455680130a1600040049251002a004405090bb13d20bdc148427784ee278a17bd33d0ee50a8e99e95c6802300244258009002a00441578199a63215ba08cca25023104263b788bc8023004c2858001001200444e2914e80230004004917700260044286850b002a000400492510172266c23284fd00ae15bc076890b117902e623493b10c45004e004801300024d0c0cc856e814311a48b14013942a042406e801100020024928801322c20d4408480090002004c0088015103202e2009c2f70002002400881090546005450a80dd24a20bcc9a8801300fa02843f987ab0d510df60bd81771c9d0d461a8849d06f90d461a894048213000400492510876119423c8351021111e60008009142a0054157801124a210ec232847922c21a54361935910861cfc04f4479887611940048a15002a0abc27e84970ad910ee00a8001001249449a883ef92ee057c47443b98db21d6200ac0090002005205cd25101721e0a19fc4b3108e0fba185c3b7076a09ac18d42f982be0ee217bc009109502e623c829f059e530496b80b885e7119494442a3903a47fc86f42918ee6278c8ff829f04ef4f1c354424b8002002499c4223843e1b8c1da421f8fc20ed20ead18b03a908766f6815b1d3907fe4e4952f1dd904b66f0812d02ee07fa096c17b02ee057c71d403b9dc605dc79b4015acea4802009c0090add0046004800126990026000812d001204c407680110026040428580150a1601f415790bb0ad61f4200ac6fb0aca1c9c239951f274e1dfc0c688de8027004400489e90b320024008850b094a159449a86fb000211d425586750caa14340ce82f9043e04c42be854f0dd21ec439b85ff0496073c4db829080231664008812d00260abca5b40138012004440c812d0262512c000859d0ad251cc91e80130b7e1aa2009c12d001200442ce81310ad248f4a39850d0a162064a25800100261774354401380121c1c28687b0802304b400480ed0262000437d80110dba04049fb93c929fa159400982f90dd21ec401d834504ed00462cc812d00120044041818b000203b490b91d9029500460088001025a002437d821f002a19dc111877b01da08742e08716843f5a1c445864105f10876004812d0446087400a85650c4e087c3bd87330022143407681310cee0bcc151871685e704b4111801113e9005637d92a50029091e1c88395070e2b62111c21d00221594004850d0a161bec096944b000245ec3bf863f0c8e1a5436482f909f209b4111918105ee167412342238c42177c1859242843b0004487801580124ebc0964011801204c4096800100221ccc10e877b05e60054320864f15be359c6c9833f04e90056000812d0012004410e82f3031a17fc2b2850d0a161bec098944b026a1b241b982f705f2222c13882b32696460411183eb00e60b2c955859918920ef4245895509a6005450c884d0706286a17cc13110fd0bde185821f26490bce3bd812d001203b42df866f0e2d087600887330aca143437d917b0efe18fc3258ad51196460474140118a1a142c37d93c70e6e5134008877f087636f457b4011843a191c00886c906224c92004c12d142a00240c585990175038e17982f68013000409680e305f228540298a41141a45ec3478703139a285c03e82af0011285e33a8716939b4ca43738a168d5b0abc98c431d91060c7217cca1505f2119439342f9948211d40718053055e285409686ad0ef21dec51a948d0cea128c28482f88d5b038c52091f900021674096944b0a9e45ec4e6840d03da27fc35690390b6240b2520c0e314811aa652b89ff0d52134a52bc99d102240b2527c0530dce4ca40ec4a41825a0abc98c8a1483b31eac0ec8a4083f7445c0fd4a478d3a056c4bb4a25849a3eea50ac0010ba1266e47481630d390ee60b28ebc81c7038c23283b90e4f16649a343b981c6000409686fb08ca1c9c4cd877b0771266e8bd877f0b3213e428089c5083a2afa393c12d01c628943bd86fb07731b741eb859900a6146427c849b1549038e09686fb07721c9c071899b00a64ca446f86fb025a014c50a8a4693370004096818d07721ccc4cd45d19bc656f2071ca47025a00040718475276e2a1c4fa861881c7291c3bd80e307721c9c37d812d0a32014c994932b0e2e)) (q (ReplayFast.packedGroup 6 0x91c56383a91765205e7eb85ab1fb91fce7eb85b31fa11f0e3e185ab0b5a40823cbc5a90f2d17ce2d485f28fd706340c38b0e8fc316bc2d88fce8b0b16142c08be88fb708d401547d5a06216ac81b47d1a84215ba3e1d129205d1ede2ba8a788f630cbcb4747ab81da584a289c5790aee2f9217dc143027e22a40c0841505f6144c3ed9349025e0d02316c5a90c591e5e2d785b120451e0e3c68fe08ea3577460583a915a51a6eaec8c068d0f1b4c9d04655aa62063492d462d8b5e40ca2fdc78d2d3a309a2f9c5af1fb117362d78fda87070e0c1d08ba9071e2dd21c1cbd117320e0c6054031805a00c430b8d3e8ac700d40c0453d8b4656b4088868f146514ee04c81808a7331040498aee8a6b31442738c708a5b19b4a80450d805a12342438cca88ef0b9423b83408a1356dc5cc44a994b229bc54f8a97189e2a62250cbcd180e0f0c64d447782664fd49f988330fa910de016844f088636aa217c3cb0d0d0fbe0d288c286f7011c02684da86d715e494542f587860f1c521429fa0c61d420a0c2db0f2d01160228b5081430084b1340779502139c5454023804601dc2e0802d16c610341f785610142050414f813b059e0f9423987eb0b7e170429689e4853f191c2df85c10f260bd4296961a828300b420685bf0b821e44b0d8141237a06d44b74077a0e60a7c2ca829f0a6a15f403b83ef0046153c2b089630f2248ac9db87eb143a25e414c92fb156d0a7e03b80230dc60a7c382836b059e2e2c1f295ee86d70dac011837b00ee0a7c38289630dc657c44fd855f04be1eac488856c86d701dc371829f004657c42b080a126aa1a3c1b591712bdd0dee03b829f0e0a258c37195f113f649ac01183ef082a19c42e68417095211dc405429f80ee158464440bd808e10da042c42f005501de83980230abe158c05e8085017a01dc29a8537004615843c983ef06f607b414f968912c614344b1968909420dbc32a83b6853f1e4c14f437b8f6202f403b85350a6e008c2b0879307de13b414fd07b0fd620444b185f2817b165c03bc5630abe008c03b80bd010b011c40e8085240e18b205ec077004615843c983ef0ade5a243d8884b0a1101de01185630abe14e402380d9017a01dca629677059209660a283b6817b008c2b1855f0a72011c06c89c304b202142b08793017a56ec0cd837b0a7a14ec13382c90bf61a6c8fb40bd81b20a7c05e80870ae514e61f785610f26008caad968910961e0c37585d10542142c1fb848b0a720cfc6164783828a0ed2384ca6f0696296232ac26504ce564a316d0df05920dea2e6c6971b324cea14cc2990a9a13ac619450d9022025a284c5cf102213be7168163205110b676a815b1c6d0a8670585b10b5240aa14ac2950542194a1f7c02308ca24d49a5859310950df632c94a308910d4633e867b15550a66277854c851b3d8c14282891cc5069e40d842c820f259c48c817713ad03a60748106808b32845e88b990b9a324a011c0230caa01142b084b3005a16fc2e08d6d1b8e586c107804f21da27fc51385a9034e15d46e586170a6636b2094d0c50ba102e61be96968047158432a80450f06008c094850d051a4ebc07683f70a6a04241b6925b29fa15b432180b913350a3601186550ac21e0c28682990ae2190c05c412980461e0c285850d06a214d442540238f0601142b086550252008c2af83ef13c2174498c86a900d20a349d2862d0e120ed437392a0804704a432a922b0abe1b8c3ab85190ce6107c011830781461742094c783008a19549db855f20f611d44258535060e19d454384a30a1204a23c1c7830f6e212c29a89628f6f19542329073268e17423d8c1e9103d1e0e83984f88cab1954326856129261e4232ac561008a1e4432a95ef13be4e4a360c80b068102e628583f70e1202e22eec67d102d049636085dc823b047409247738cbe26ea3b7c589123d1d6632e88f4890b196c24247378106233a083c117020d1c8e32c96688d5303d451541bf837e1aa22ebc707147d084e10985d68e2f1674a9446e98d024a420cac3732505000e08d80028087010c0ca466b879e5aea141c6850505039e36880e68c4f19ec4a446158e1222c22a6cc6509d2310227ece6502f205d472340db879e036a18fc153029e333a094c6c9265228aa08ac129022a0f2c1e28bb4823355047c340db92660d8a022c11901b60c3c30a830f2432007c2b08157289a1ba43c893f50b461ea402240db823213f406d831f0c4d036e18f80db287618543758d270ba10c7e02985610caa1e4428c85a32be20c0c18f8a2f0a9913f627e85610e2e189e2b0855f02321854375830307de4a7490d4615abe6088a27ec59720e6212c27c4119823257aa259c6bf128d0bd62d1914882330bd40c581191096518a17ac7230ac6157c2b0859720e6520442594ef24a6190c32684f902324c64a7e93f700d209ac30a84fd0a1642a428683f70f860bd438492bd067e23a42598627205918562cb94ef2be6520429e88c5044513f6929819f0cd6185208cd0730b2e212c27c87230ac25204326864329de158c27e850b215214341fb848b06260bd4384853d0f860024311811889fb1c8c2cb92532be6157c11186eb09f90bd6026853911890b163db82c4807300e417a8f888e4f063458747238e46062c0c4818301061c9c2b087908e4f1c14ad4959726aa) (ReplayFast.packedGroup 6 0x21641df822d06ca15ec3c0893910062e5464387dd1106563c20c927515d11a9eb4480dd27064c622fec5fd206d075e1da83b705c2075c18d402f8ade259c0a28135005e1594929884b269625dc29a940b0ba2142c2458bdf186a310461f86a7177122d66068c0b180e0d145d4865922720e541868b188c0b23dc25a45e1925a3cda1f6c6c312ad0d165fb8c0d0b162faa17ccb0d16022d041f68b52827b418c484402f8ade259c9298967026a00bc3a8813d109653fc0aec1631fc104f601786dd027a0eda017c145005d04f61b6950f027a4e22017c9670dba15944cd802e82b70be40ae8fe0805f04fc42594ef0ada265432186510c921ae41a293f7117622d464e88d7275e211c75e815b1c321814a31833302d2211c7c08ebd1f8e3f54017844b0bc23ea419791c1033d266e1da83dd132b02cc8ea886c92cf05142b286dd0ace288438c89950f1e598c38c83b305ba259a4cac78f0276598c4b1899b1bc2050ca058995137227442c58a0a933709ac87989f2932b293c4f9497781ba06624b7cf2702a63f824b3d3910ad924e642c8af28c0b181428c42eb978624e45e9424184820bac0e2454d924a1534186892a8333212c0cc49578d8e21b489e4955a45e2e524a4c2e52745251e5d48c0d079a2c6249dcc5900c615ec61a858b185924e62c58bbe8bef15cc2fb913c9267326c63c858b18bd247e4ee945492372d4c60683bf17a524666a58c94922723dc2b84911848625bc9f64901ac52405247bc6430c9211d4a9246c192721b0247ac2a317de139c5f148cf93da304477a8c2084e32ad43fa82708d7f1afc3638900919701bc033850080ef276403b48c58b7e5b7a45ec5b31c5922c617393a2915b44b413f8788852b0a541f34879915a05bc43c48ad9e5205e472a485590aa17ac770817d1db9216632c92988e3f1ca438f86c890ab05bc0b58efc903705b40b58e488b0b1614600857f17e9205e7fc81751e251fce93e802a8fcb26546e941739cf205cc77e432580fa0c923f0c51d0d751f7e07681088fa3246c63f8aa10b1a31923e1c8a3106a22948d98afa8e9318443a44797ac521d8a3aec75d07520e54564475d95da0e445e846f389365a82346c6f318fd018e0318c408c431b5416d86b28bf740c4787852920350da61e683688be759842b845cda0f6020229ac16102ca38d20aec2f902ba3b4a22fc6712b25116623a847b09f1107e34c87de8817037c98c4293853214d2090c1f90241094614985af04a10bee22f845908150a4e12885b11fd109467f885b31fd5073e028829305f609440e7829287db1bdc3d941cf9262411ca2091350dc6144432187910a2a15c407c813507da0ddc0e743f982c63efa0e7d1352706020482386430ae203b42b686e3126242a44a292191172189420f83f92922502c0c6818b0a1e073c31095d887db0ddc5d48c0316ea1a34569438b8f2e1f0a128c25105260bee37193892bbd0946149825105f50c163a287e484a34e0c128838b208e502ca2086e30c8613e428a85710ada577c49280ed031a0fb438d9219060a47221c5c3870be509461288bb5226a2b6c1c586eb2c2a0e442e6438ba26a2b6c5c0838b0be74e0c2e64251a7060942256d2f507222b0a128c2510dd60ddcaef4251a26a09445d38ad116e60e2c2e64251a26a09445b492f50b99094637b9135095a510412887908b9b17342cd84f90fc21fca128c643281615c42b684f904fe04fc0c6818b0202189428785f315862dbc5bd8a1915f20e4412845f3a5ea183c3f08b1d164a3f422e6c5f3102d135e55f935689930b741ab92ab0e025862256c75d09ae1e421bbc7012bcd0bee1498931208e1f449c186e30c7e190c28885150ada065c07685a7004e052c697808309b90a4e3c78377052621540a282fb23c20e8425684c927a619f432c8fe110aa051437b85cb0346212c443857d0d0e2a5a2e5c1a30af629fa264c1a315350bee3c78bf7181a302c6038a6f0b1e5a4c450879b0f962dd417d8fe123ba15ec601888717bd0bee605875111b2300c0b2925e85270ddc3c784c902d217342fd83a11fc2206c5e98a051936018c17c8c41281641ec425888710fe061c6468fc30526172c5a9885929e60bea40dcfe110362f0c5e686f70af6196433e8bb91096221c2be86871791206e1e18fc3103621fe83d818d1095206e7f0940b0af6054c61a86a7985a162cafc45fb98fa2f446508c990dee0f0c1c3867d21ee3f0c7f088a102c6054c83085451e4e1eccaae8aed031a2e645a894fb117517363c78bf7175230346058c070dee196433e83951fc215ec5ef884b110e15f435344c986ee1e3c26491e107423f8425681a314c62a6c1e1857b02a63f0c53f881b07ce4cdcaa68a368a270a6464d44c997ee2ea46068c0b14de163c5e74377836a1e3c3ea862d0bf621540a285a7099a13242e6851329d60e8c3758855028e05240c0851106ee126c45645138faa18b4a5c8513117240c480d942b10fd17ee0da85fa8b9b17347f045fb8f1e1f542fd85791fc20e541d3816116d238d437586050a2121fe26a8f0f0a5229b22fdc78f17fe1f5443f8fe10bf6058471a8605108521fe0b285cc8fab255c700462d8c5a1f52426c65f2741211eae98c0b074e2dd2421c6dd0a2120862bd8c369037246cafc46a78d0e300a1d1c5b715b20e8c5bf42478d4e))) (q (q (ReplayFast.packedGroup 6 0x196422d446185d61ee4867941c88b70f0c5fb8b7508af1474218c6d50d7510a600e87012d61105609e878f082a1bf42e0801d06ae0d641da8fc304c651549969043136a043439492410a2d10563c786fd003a1ce437583b51f86555413144098daa1b4c5c8424b99362f345a6824b172907dea28958703ee10c4454437d8dfa1b6c94742538cb20c34b0786b283b310c49af401d84a600744bd889104a6546412983e3003a094c1be897b03b2167443684092cc5104e2ce925283b3094c00e837d0dc625ec2ce813f02860cf49aa8945275e4d440ec89f287ef0b741a3437d84a60074b4642d78dde1a32131c3f71235094e129801d055e098c16b8c3d0f224edc052801085af0514131c263003a094c3c88942853304c4507426384a60074157845b28162e7c3c8925321b24edc0c6818b0ce60df416b8f890a1e0a7a129c01d12f60abc3c48253028a10a414c4253803a1e2415782530b362e7c209813d003a0abc4bd81430ad6098c1be94890a16118420a815b0ad222a409981d686fb4c642e8850b091631045ef83c31771098e2b5818d1f860df41db815f02c63b0c70f850b04c64c6220bc13324cd104e008888512250df66e38ff7031a0a66489801084a700743c482af033217f400e884b10321e2412188b5281624cc62c893b05d640a414c86ef2c521d32017c70b0d221b2420984d8803b00bc2ce801c817722348e5401d8176007401782531936166c83d85cd18c20a6429c89a11be1094e129801d0ce60df4b4342538176007401782531936166c83d85cd00c6105a129c01d08ae007483d801d005e02ec1298c9b00c6166c20bc29918c23cb40a78e2684a741ec6508bd3072a326c2b28a0b00c6261c12985670166166c1be8571123e0a6432186490e3a3f4420b88e884a7094c2cd82988923173400843f7928e5714ae6414d9d7a053479343d58dee1bd463b437d8ae21924328864322ca41ec36e85650ace1cb438c837d123e258ca2a87f527ee09e21bec4b508ba17c428c429f931e1a6a081c3cd053e21ea05dc6dd0aca007483d80bb128617cc396871922ca15c44b18649096a14642ec85cc81770074017859b18c241ec3c780bb02061d4442386550279040e2cd96290afa0ef43b488a10f36229441f878f18c241ec4b783d5076e0ed40818c0b1932318c61f95fd228212dc18789b082070be48ee882113c2142c93a40bb805e15f405d837d02060e04978875086fb57f46dc91ca820758a42a7810318f22fdc62a8c3509d215ec7f783f306f902ee2a7849107ee040caeb80ba87ef302c5e895fd07ed124663c8bf718aa30d45e184e907ef0f0c7f7410390b258a437b87972742228c45086af106e1e6c29882f90206552c80c43ed8cfa4b421c8c39112aa30ea1c8ca23089215ec5c242f990b21d3a168c3af192104f6aeb8c0b01770e545d44097827a591201fc41d0c3d007636e8135005e15f42cd814505a200744fb8c79193612845e6886d0dee58a43b58365114241849b38362803b0b440a2802f0b3615940c5818d003a25345e18bd3177e21b488188a5107e00fc15989350d4e450422f8bb8807f2ea45e18bbf2206229442f86dd012e2c3415d83c7007e05947c240978dba143c15390d9208e07ac39687191c820fdc1f68bac807f0aec1e38f851ef23e240af871907ee3aba00ec2d1005e166c2b2944b031a15f400e82b3126a1a9c22f803f01660a6404a80970a164ebc4b18491067a1bf438e8539123238aa01fc6dd06ca04d4841803f0dee1bd45a0829b18ed00fe3cb88a5107e00fc1e18ddb161e4eba01fcbeb22822f7a00ec6dd005e0b441b28143027e166c0c5818d026a15f400e82f917ee27441e1886d21060b4c5a088a10a1e418486c83630e32491a00ecc0d007e02cc36e850f054e436482387310e3247244b189a5017613e414c801c807f02cc5a995c5007e0aec7c48f850e32057c4b18eae86cb0e041c8838719222b4a17cc6f7005e166cb148143027e051436e944b0316063409a857d0f2e420c450906105f2143c15390d9208e012c396871910da47244b182d9134a0d8c1b380bb248a0f0c31d82a3180a4a345f542f996322c3c17c42d1828a04d4017857d05a2326c2508bcd0ffe3262168c145005e166c2b285672896062c0c6857d05a20acc1b28bc317a62ea45e88bbf2c521bdcb4995d70cb222949d0883f0da645043338bc916522ee21b2c78f026a0d946508c0b1406575c258908305922d421b2c78f026a0e5425887210cb224d43c788d71416319460682c906c912c6a5783b702bb057470c43658cfe0e5432c874506ca5714116955d1b2a39ec7f79179096218f2168c78f028a00bc2cd818d0afa0b445e18bd317522f44b1486f72bae2f2c01c86590af61ccc9d08bb90da647e45e442d18f1e00bc2cd818d026a0b4463e8ca1181658a437b87b300722e64399890e85a300bc2cd944b0316063409a857d072a0b44390cbf72bf231fa168c6dd0f1e0e543c08659026a0d94153804b10da235c60680390e424724168885702b5235e1ca95f92c521bdc9d086d5161e2dd23c0c145026a420c6068039007e1ccc487821e86d3418c1b443ed934a49121b2cb53166a589418c402f8ade00bc00083ed06ca32621f6c78726990d9660383a10dba04d437d9597169a27dc38b83ed0286212c5e691c91876) (ReplayFast.packedGroup 6 0x4cb482189b50e5e0434090924103b102de017801d07da098c05b86df0bfe049c63c8bf7168208b406a876521f221bc1ea95a30c36195c63a412784c60fb437b90f7114a22843ee906101aa2d3458c875f067a2aea06ac8a120c20b74484813522ca4b9a05bc7010dc602dc63c8bf716822e3c8dd860f06920f541be873b18ea17fc23440b784c61c0437b824b21f22294450883f20c202dc06a8b9316022dd4b3286b705b241b45c840d58dee43e445090610dc6183c8c9890d16962aec09d940b00c624ac59a8dfd164d02de37b90f91142418438085c1016e2c049239664816f170487c88a120c2229437182db0c1e533c1b1890d026a502c031856f166a15c4593857d0c9206a2031d07b24fa2604364404583d63902017c01d005e01146508bd3072a018c64a83df193619ec6508659077a2d4ca588b9b08c2303412182bb00cb18244de406387be328464d865917a60ef45a994b104a5011601783bd008a2f345e1894d17a219f432c86f721ee2294450883f0f361f2c5b580630892497c1c0875d17922cb493a81e1046a08e420c88f30639018e2bd887f1771011609e802f077a011464c8c7d0dee43e44509061114a217c00e806519260f7c5a880631212090c09a964d261e318a032c02f077a011464c8c7d0dee43e4450906107be213c2844063877a11842844045805e0ef41ca804500c601949b1911d114241843cd88e72079019602281f718f1018e63c86f7005e0ef4b1489330ed621fc450885918761e6cb4c4045872a00bc1de8659061a0f7c5a083190dee5b74447402f808a090c16b802f18fe28145048bd31942326c3a286cd0cb20e543a58897112a217c41f883500c63254304867b2c9a55b4a9695690f5e179434f871318ca07ac10082b3024e0b6c21180d52bb65ad43df8b5280c700bc6508bd3072a011464d806300ca02dc4278ca104861b3432c874b112a20d4175889685e3103424742eb98ca19fc5cd8693107e46cc16b870b208645cca7c82f103ea06a49208233191a14b4620406580c600bc6508bd3008a090c36682d70f12007405b806504a7213c5cd40b794160432032c57d1936196463f884b0a2613e46db87e12049018e0178ca117a60e5402282430d9a326c32c878916a61a04116884f04a604d4987907b18c231942a68063188236dc889402f808a090c16b802f00ca32645e693630d9a1a0c05b96c9180d02de42c865f234a321a032c02f008a090c0328bd1175a18241f48ba880cb00bc02282430f12019463e8c93027a182446e8c6305d6587c452885f107e55b443a81eb08420be45a88699016e536caed865105661374272862e85f30f342cd8ff885d7182446e8c630afa212c9878c3f026a196c1758b510f7244e421084e510ea205495742eb879a58744844065805e011412182d70d9a19641ca874b112e225442f883f106a0bac4e589cf18ee1824ab4956d2a5a21d495787130406049c223806485d70e5436686590e96225441a889710be19f49d096c9180a182443a85230e2500be0178c79193207de4278bcd172a1504603402f808a090c0178bd1027a1c2c32c86cd129a19f42e082d7202a397c2be82eb112a1a4423d930f106a074409f81f716d617fc514871509ca0d2426f88b72a7d00be0228243005e04f44278a0305ae00745cc86d10c1e2d449969043021a17fc9208c5915fe0d24aaa812103b3055c28b402f808a090c1ca86cd0cb219f416b96c9109e2fdc32c867d202a162c385857d061a0b5c36696c90b820d1418282f90d2255d4425930f0dce11ec0a181f70d9200bc405861d03b10d16580892f021a2e22182c70b0d9a397c44a88350cb20c3433e82d72d92405417c86912aea04345a493870a3a0c1217cc6590cfa0d1480a40458852011463f8bd3082a0be45cd80b307b90be664a8ca1072a326c2be8a23112e20ac42f859b18ca109c44980b10bfe24648fc8c4085e34cb48b985ff0466100a022c4290afa007422d83d5008a2f345e18bd1175a19f4b4988a51142217c3cd87cb07062daa022c45b085215f400e804519324d8c1ca916911421e6c8ee8c87110e30ec2bd82f8808b116c1ea84290afa007433e8763114a217c1788c93008a0e0e375840925ee17fcaac404588b610a41788c9318fa0f542be867d0ec6229441f885f236600741c18b99008a0e4464586db094217fc20444a191ba166c63144098e0221aa1c8c6012d3e195c47c86a118c62bb415980b7254d0bc61ea857d0cfa1d8c450879b114a20fc42f801d0cb20e549d091dd089215ec1c8867d0dbe4bdc2ff81eb255e179c2728c8505e230e21c8c391110e102222dc4290afa007422d8bcd17862f44b4988a10f361f2c2308b6a88b710a42be801d08b631e464c86f7072a128436f92f70c3607e464383ed0cbe1a1a250c6f713ee2e5412586d52932043464396291099116e214801d08b611863c792c488b719f42be870f0706116c63e89fd1402280c5cc86f70c1e1d8c5a888a520865264086882b0842322c63180b1019e30fc8508aec88b719f432c830d08b6526420485dd27420f0c37b8bf688b72c045a086d52dc510a63c7813d082a007496283b51fc63f0c7ed8d89094210a463f8bd319422e6c28e85250cb210c2214c13d003a4b141da8fc304c636247ed8d8b1fc61c041ea842906b2515423083c31816)) (q (ReplayFast.packedGroup 6 0x63c5f8855302061674b48856d17b611645f788f50aee0004810418f820601d43c38412820701d408186e312861d6c0a2822282071e44a05801d16e201d45fa86f70b0a25ac04a8755031e15dc5ed907b26de212c09f814310da2e941d98103162a428497384d11351025637196150be6324447a84f929fa02520c7d40b17ea00742c28b710dee01d41368ba502062c544b583b30eaa0914164887f20f6212c850813f0286061c268818129e607cc0e0818e85932fbcb4a88a70f3a229441f867d12d225945ed88f52b020fa48e1426d828a4dbcb4285cd17b623d427c8acf019f024c713407580ea033c5b940d5907e0352067c07516fe0074164857f00ea0b545bc842700ea033ca05801d0b3a1c5c1da8b69072a3f2c136843f087a41047ec82fb0b663f4a16acc7b019d0b26a058b7100eb01d4b4680ce80eb01d45ff83a7019e1c5c47e8ba7162e2fec11686590c4204d4a8c429b8dba493a03ac2c928160a6c0678717076a01d4611801d0afe13ac2ce8fd32d2213e2164c2c9076a0a6c00e85790afe033c1d3859d1fb90b2638b80ce8537502c5f983a72816033cb488bdb0cca167438b83b5174a2fbc00082a309f23f3c7e98d810a4a115a067c0cf16e6033c5bf80cf2816007414d857917022dc45bd910311421e6c92f8b77114e1e74b5396468537502c00e80cf0af22e045b88b6f2206199445288a1104a1e6c249816125990a462bb96ae81ab17fc39140cfa81600742c280cf0f1a0a4414d958b076a01d406a82d511421e6c1b58c27145a154c7e6826d1fb50a6e5ff857908310a46067940b003a1614ac583b500ea03541488be917fe2ff42bc82d685230a445f98c2705d6440c36888a3106a4cb42ff917e85231bdc2bc86d52516225444788352092440c3b18bf10d1645fcabc8b1481ab30ac2bc8782819f502c00e858507aa10a41da80cf01aa15dc2bc8be51856262c60e8a2d0dba21fc425839f20f617a409f81eb039e25141538567275e0b2414840d580ea0ed42c2841905360b5445288a110be1e6c9458bf3183a1b7446e80d51c810b568b4910317d90a6e2c2841900ea2fd46158c1f2516225c42f88931c821b7406ac5ff03d60b5447740cf885201d41ea870f2816007414d80d50aee15e45f28bf3185626244c28bb3242242848818c15019e2b6214dcbe918022ffc344932d17f617fc2758a2881ab502c1ea86fd136a1a4c21483b5003a161406a841517e6440c452845b17ca21fc425907b030e0a6c0e7445b8dfa018c61140d5a8161bf41ea8693085201d41da801d0b0a2fd46158bb50daa4a2c16d8897111e422406a813506ce08ac56d90a117ce018c61240d58dba2094a058bf50b0a41ec5f38665113259442a780d51e4d10a686983d4882b1b5494587cd111e52145f743d5803a10541ea4423884e307a20ccc0117fe2fe4575928a882b15dc2bc8be517fe4dbc17543d5ab160ed403a83d485d730ac59082eb1765102637786cd0fa5100e2bc86cd0f990fb62cd884a87d72da41ca8b7e87d3083c2da85510aaa06cc9ed43d58f1e3f82052c0a32cfe02921e6c34706824fcc419439189722b7215ac2b515c90e0e049869c814f1a14213882b10be13140538e4086fb058c0af8e1f1d860274a268038855b1a4c1564365856e2c5a1a2c381070e3244256431d8ba24ebc00843198ff62f82182c3870959025e5f7809717f50be670c814f1e4d0bae37b891685d31bdc37c8c1e85af23fc159d0eb25b9025e1e6809684c71b6c39a4253a15e10f2125d089077e18e4b114103871a040a11ac6d126d907de2ce83eb0e061b8c2b690971176070c3eb41e18b7a141443e41d98b3a5b5200ecb4f0039032e1df80ca83531e449db415585ca2ac200ec01d024f0514093413d8dc61442093d155220d04861d08448821b21c483087d90ebd018e32d81a8805f109c141401d80c62f0c4a6802f0dc60074a058bbf0a2a04349c193b720f6221c43f927d289a2f244548bd32206229441f885f17521a245e687910cae5a7c5d686fd03ea1cec58685ff2b450436031802f28161b8c00e851124822f0c5dc8ba917a62efc3448bcd124a196c6fe9103175a229441f86692b364abc5648b0d0bfe19cc349957f016f1e4486c406380c600bc371801d281614449208515081a00b43c895df276e250c92990d92456087c1848143030e19cc36480a30e162444311901f1e2a38e481a852915c5018e01786e306ca018a059c21f1115018e05b80b307ba00bc05b8c9b0e0200745cd812116a6043463f8c950df202cc50587010dc60074a0580632392319427c884304fe310428982e9084e11b48678157201a3c0490c85270e7617fc141410d9736282c38086e3003a526499680d5021a32342ff87fb02aa2bba090cc0d0dc650cc15d91bb10060d2441f873b0bfe568c3ac862f0cb6195c57784e5188232349c1906b083a4e7a05bc701005e1b8c00e80b7258a1ce44a190a304fd02de05b83df0e0200bc00e81270dbe4bdc2ff81eb03f20f540908bf718ee0f0c604412182420f0c60288dd28162faa093c7010dc6007406a812707aa2fdc1e18120824f007437180d5024e0f0c60287010dc6502c5f5827f0d7e237407785ff24325a3a093c6f7003a1c04090c6e3281658a445686bf0d9243dc86080ef05b20b9c45080590c0e09da06ac3df0e02) (ReplayFast.packedGroup 6 0x86a00fc089010617cc04e907b008600942e285c10c8216fc363864f0c8e1b0c98593fb1a52504ca3182c702ae0c6440d801f00fe079c0808d6f04e601bc1bd8ca7216233ec0da81de804b022404185f3024a0dac3c980250446166404480830be6027483d84f91f52040c7ea4319855e0c621b5c09d0106086e3c6896e804b020c83d80890dce04942b8821b0c86194424082c7004a079ca0a41258112020c2f987930299022602183b5011252443a9813b010615c424087912bde1dd43b686c9024a44b40ab82230d81049615781250c09088e0978a94820725e4081816681130ed44a180838086009c04183b304461e4c3c889310eea1db404490a9275e01bc9c186e32469088e04183b30236010c0ad8fe10506256a044c0830766010c30c88df291a03c407a95328107010c2b5836b02ae03b485490a3275e0a0c0a5806f00ce01440418089044644d404e82d90f2647cc7d496f506f71c24121436b84462b9c0ad43678c2e35fa1a5cc0b0ee6300a111c3b5027619cc1118753068b1e443b6877115490c66566821a85b3140428186f329d905360a689f905b10c16aab807686034c6403582af24fd0bfe0ba816f1db50bee77b816b1e4102fe060967f017d0be63c485d0804b0084012967d013d0bc64088a9a858f01a403693e8814b41ec052428381da237a0f9c023000105460a882f880ff007c90c807e83c31724643410ba83e10e416340438506042c929804282070d2c08141618dfe1b648d0415182a205846fb404383e6010c0f082f10216056a178c28300864c6c9d795ea85d73ea40b28fb885d303a479342d982a23a9a16aceb502be3e82146c28d1f123d741478e6a859322f471742c5a76e0292153d15d1f7d0a4e0ab89268507165c021407fa79e01fa136c04d080a22a2085c04329021204326859729de042c3c7879108aa1b6446041c9839257545ba425384ba09bc329408586f6021426d40038082000a0dcc92503720f0c0b341f78ce619c4a7e41f38222010a0f0d5f3076907261cc838d1751046e97a811a83830e8c2db8ac483730a4c289409d893202741f5418f8c1218445aa4181ac9e55aa0b3c8f50546301a0a2c4510a85046e182892316d1040e08195f48217010c3d483e302220f942d195c902221c142d180690a9214f439890d6820728645c340cfa7ea055c09790c1079902ce0da801c813b0e1c1d08b6c8087010c00e4095875e4e0a03ac22328810116874863312a5010e0da801d013a010c03a940b17fa0254022878700ea502c00e8095008a0e040218be917f613ac04e8b7302d2161460080b320f64dbc09a8ba70766420c1228b1721422fe437a9169114a2284415883f20c206cc0e440b398022fa45fd84eb17fa1b8c5ee84f90aee36c40598511225a40849208157201e3c1c223811b02161562059c54f0e32416454881c110910276387804317f601d4a058095008a1e44b4880010b3a025e27c838a808b1b8c4a18145043d010e021801d020601d4a05859d0afe15b40fb969108b2410447a9027202215dc8d34043812e01145c08103003a01d4a0580cf16d21bdc36c857f068a2dec04a84eb22960ecc453879d00862dbc27c8577031e4162021c57f0dee2dec8a58245114a13ac490907b026a420c0d781b315f2010c8508b78812f01d409386e32bbe1e441114045824e01d4371801d020615fca058169016602541c083b30eaa04ec0c09103114a228442f90610f8a06e4425887f20f60e7c09a813f0286059c0f98045036606bc0af809d175e025c16d8367163a18ec850928d1831027683d81352206228483088a5107e20ac37b8245039224f4021809c83931a2416d931306ce18d431d8231255e1a94260820f058a02aa04ed10311461fbc452883f10561a2437b8743128224f45d686fd214253648e48b0717560b6484885b90dae195c265884106020784957850708de082c0e486130f29011623a813b07021394275845f175e025c1f8809d163a1a4c1538045183107ce83d813508ea440c453879d070215fc2da964709ca2ebc4bf809708be128c58e826b013a4904a79856282cf41ec09a854f04fe03e485488cb08be023c2d781668373040c03a9103114e1e7445286f72816007404a83b3048a0e042bf88f5037216d40d981af0aee2e8c4af8be305b64c4c0218319162506e600e940b00ea13e447a86e30b5e063a0c0c075024e502c00e8095076604ec12286e301661d541c081030afe2ed44c98991131a309416d867f09d607cc425847510fe41ec09a813f0286061c13682c90b6a06cc0d7815f05aa307c1748253084e06040dc80430fe2200c41c83670a5e18ec35782830c1a0c02021c4270cfe20ac42f883f097a130c4498e410c66182c02186a485ab41ec09a84eb0cfe2ed416d898d13221c3c85094d91646305cb0286d70cae200c400883f0fde59a435282ff0c264332164c849108a20ac83083672c0a18ec59184bd2142108a136d07b13261b8c2a7827f0fe6428c45841f3984a13ac2bf8be709f215dc0c785b52042212438c8a91038320941788518831f153c288827f2482055c0acd00f0a523c1a067c57f028a4dbc61e8571010223d427c846b019e1a2488188a5114e20ac3ce84bd02b216d40a989a682b3153c294827f02ae3c1c6f381591dbd033e5f38adb0aee033a081c01d2816)))) (q (q (q (ReplayFast.packedGroup 6 0x126c288413b8b4e029407f942b0afa050ca5c83a50276101c25289e9081a1f541a58243180e1844601413b82761f5433b81458a1651cca64414383da07c453b86cd14f104fe12191e10b9617d47dc8711206104ee6058bdf15a615ecb6240cf8ad6029407f809b06da27d41f383370e6e033c91595b90d320aac8b794b5020b065c14c934881070294375813f0106026c05286eb076e0b7c2e89689291a545c88b82d5053e04143ea408381360294375813f076e020c2e8948d2a2e57cc09d413f8eae07dc2e840838106026c1c080a50dd615f41db85d1287a5a24a46951705aa04fc01c832f01121f5497982ae827f0e042be82d90faa090c569829f181a302c603865d21de1a644804083813602944fa95b90102174201dc4a500761f5486785ed0f12090c0418e6f09aa26740b18392827704ec00e4105a17e0aba081d0bf2175033e32586450f55026e05283b1013647c43c6409b8206026a003c0c70512001a061c1e90149026e05281e90186026c067801d014a1bac2cd81050faa1d042884105855e244a067c0a503d2508204dc0a501360c2418783b1018609741358265075609141c086eb05de15f409a8737050605a40c681870b2e166c01c86c9003a1bb40a180cf0af22ffc6138bb318562fcc58d855321063054590966b0d9e0ab4843409b820a02941d889e1018609bc1d586eb0b2e00740a1809b05c253a40eb832d0d91026e04d859b0b2e04fc2b581450faa128c4bd826d0a75051603e849d268e427c02e895082874c64205813b855e1f52082c0c3014a0ec44f0807d04ba09bc1d583810dd615f40a593590d52009c07893290ad642941858329011207a42d384cd0faa0c0420b84a28187030c081d1f10149030e061825704ce097c05283b107560e0400882f9289a1cdc08190a50c920414543812989de06342cd81430372059c1be8ff68207004417c80ed026a091405282ef0afa04a42b59613052a07b40448105150e13bc1828102820b038426686e109f1030e00880a5026a0ec41d5824507020bbc2be82f9289a1cdc1898a39020a2a1c0618169031a061c01c84ef02ce168495381030039030e05283b105f20c4c51c8105150e0c241d58737289a04d412283810dd60bbc2be80c3025218fc364813b011207b4287810282770f9c19b9642820b02941d882f9062604ec08240cf819e3ee209dc0ed014a1bac2cb859b028642ec27c841b138e1fcc02b8500820b02941d882f90756009c061866f0cea22e427c8d2f0b2642ec9a441038ba21f54b2e850b0916033c2bc8bbd18a6420c59740cf9eb23c3c7fb81170009030e1d585d1062603b413a864b2c25029600f80c3014a04ec8b2802d081a53f4a8b8472803f1e4c061801f03be191c96440c3819e030c052801f02060b9483d96808207007c0619159019f007c06780c3014a0ebc2e640e782f205bc72c40cf819e030c00f80a500864d6496d804308ba055c3c684f109da41ec03f40cf818641ec052801f018615f4067897d02a9033e0219359258e0eec1328043070227840ab82c709da4c1403f8f351d2a3e847878fb9018e10ec8f083fb14ee29ec16b817e8187029406181f7003e411c1d794fd0ce206a408193b68187010c052807d003e030c3c9815b2152428c9d7856b00de016403382eb2632523433a885d215a498c3bd80cf039e086c1bd40c38086029403e801f26b20e041b69689077609ac061809b0f26051407381050faa41ac121879322f612a40f682230ad604aca448039081a233c1a540e7814a010c9ac81450f26030c1dd826b070215f408287d520d6010c041824303462dd40738c0a820b029400f804326b205141dd826f02ba232c8548104828b1e4c0529689003e0db41c080430afa512c0f681450072295453b8a750da207cc0f8c79303da29d453c8a77011229ec2bc86ef0fa505160f8870d08ed041619280a4818702941dd826b2d12007c1b6804326b24c64205806701864fd48548793066600e416c811d0faa29bc605896d17be07b42bd942b020a40c4814851b02890b66a2582af004607b453a42238b2a50aa10dc5930a021f52041c0830485033e052801f00864d641b6815b02ae5bd40b284d4814b088c10d80a5003e0b945588379075e0b643c8876d096a033cb7942d9a5aa0b3c02192c723ce27c43e08c2114ea28ec52d839714a1086e10d81570446007c16c87910eda033c2eb42d9814a086c0ab89990447488c05280108437029425a41df8b7e170431187911b9a040687681b5119d029608080a482bb131c26695ae814b007c052815d208e510432287910eea419a0aec793024b14d40ae40a5803e0dbc1b681252b4a077c64b80a482071dc408140a586da0dbcad281df014a17420efc7912456174418e90a921461894aa893b7007222e43ea8ad317be0e0c6034125803e0db41b880430f2604a42e8831d2152428c2b585d700ce01bc3c983bb070215f416c87d5048602249129205083e1a64270803912c24784073cc0d1806039c60341038ad656ba018c617006236aa080c1b100a1029685181570bad01fe03f85770af22a0a044c24303da020e54d8a9f07ea2a8203fca7f0af62a7a00fc07f003e02241d980830f2602940a640898106007c1d985f30f26054203fc083003e0ecc2f9402585fe0bea00fc089010617cc04e801f0b2a) (ReplayFast.packedGroup 6 0x194a0cbc0070d91065632c92ae8303001c9c0417f800e4e5a0bdc46d091e13a44118827098105d6198935528da06020b8c007032905be00383dc82db0e5433586ab0d6258420b3c167074228f20b3ca31075229e20aec2dd0685055630481458e1a439a05fc007218a02fc2764143800e472a09fc007025e48cc38f413b872a2f02094c0070f61040e165836515a103ae0b881771db503a642a81710bd63b72067c0cf02fa21e2067c87902e205ec72940cb800e51a2061c00725e502d60039388815f219444483b4815b001c950408d811a297453c408d874e0e8452a407b871e1882002c1170009003e340800e80a70e142a240518dba252a027c2df118d00160ba8004807b0e24065402d888e20a2007c3bf21a900261e781cc800f00240258007020600b4206805112f6146c007803d0b8216fc0758053033a02bc241804f025201340b281af00760d9a029c577027d00f60048049009e001c081804d009600b42068d211b56045c01e8483033a02bc30b403d8012001c028897b0a36003c094857d00ae005c04f808c801f001c081804d086e0124027804b007a00b40198d1d1aae369c6e28117040a10042f181a70f310026016840d001202d40ce40098012003c0298d0b00f616a4046c00702ca058c661803b19a101ee003802d0c9a02342468165198601e601d856c801f030c440400980a2001c0168033081a013c0298131018637142278009090611cc0ce84652176037c402851b00e634b40fe800f1a3a010408b920d01d1003e28d802d0a6e20ec0078dc31b4e01eca1c84bb19dd002602880530262030c6e2800908ca093c03c800900a2030c6e280ad019e01a4a1d40cf80a616fc32085c50b86079c0f280fd0626219a03cc04f005a103406f840b27aa518ca6580731a5a12bc677824503fa0b1c0ee816d00f20bbc89181d51a8d02b6016840d224602b2004c0531b62030c0168145019e00242448ccf0276050a004c0091b8905166e2800721d9050e003803b239904fe00385bf0b8226ac4d18603133d002600385c10b7e00246228d7b189504a60038103009a012436185bf0b8249ac4bd8d1713b627444e989d50c063722061c007279502b632785bf0c8209d45818906811b16fc2e08937187500c602e805709f5001e028802d081a1b0c323864d0d8e16fc32085c10b8a170c061846500a6001c01881b1280603b46a7856109560234398872d049e4ddc138929b00b601a401585010e7e512c264408d800e0494018c00700a64734402853f00a2014c06185c10b865aa406f8007239a4c64241804f100a012c01e802d011a176c0e580af013600740d7803081372cac1f78972811b014c00380c3239a201402d807d1a4a037c323864f209a47b46de8ae0800f1934003809b011a15b204dc02d0b82170c02885612d52014c06180071156110c0d88313061e10343268641095600cc02793e1013604a4396824f13ca02b409f87a30f5a0d6a09fc02d081a448c2e48163197504a60298051000e06c42e0802d01861034326864109561b0c2df84d7129d001e0288053018615842e085c32d5200b406f9165275e353c4028af51a4a5134b449319212a0bbc02582450756013c04d848302520a0c30b8169003a21fc6738d3f1abe36340da8006818701442b0864d018615b2067cdc30b5a36c2061c0c3027e010c067808d0e4d04ee016840d01da0512061c05100a604fc0d894f502761cc40678d4f037e030c2d3413f8286014a09dc051027e04ec48781b08277014c09f890f0275051623993c8827f0144396802d081a1934320814502aa007409f84a7019e5a1c4368dc70a1a15e44d7415580a21cb439991e4827f0514021813f00a50516028872d0e66479402994f500a21cb43998d93262d050e09d813f805a103432680fd08e609a209dc64d0fce15c2094c1290275030e3ba80c282772bc46ad4129840e0804699410580ba015c28141018076411a075c24313ce180c4f7403b807604040758d2522c903ae01d8101011b012469b805101d60232080c0a502020c3c029803a8203029401d81010d8612cc91190c2820316fc2e087930202586a081c05d00b64c42067c31f1a5a058c65c409b822e048c68a403b814a07a404d80cf2a321e4401d409b8076026c06780a528421dd4081830f218a029406194208207173425a40cf814a033c1d6803b0eaa1bac1a240ff9542298c1e18a6e819f026c1db80a500761e343b693a681871c1c861408394ee29b42a98a6e8077026c24880c30076167404140899fde16cc7f940838076026c04193b729fa02941d6859b09f204a2041c03b0136096201dc0a5010603fca1580ed0612026c1c086eb0afa00eca1e828329fa5234a8b87cf075a0dc415786c90a221f54a938777011100ee052808301fe50ac18486eb0076033c1d693b70e6e166436484f90ef207b4277807780ee0bc2067c03b0106029407f942b061e026c2eb83b68077029404180ff28560c24187809b0dd615f42d386c9019e00ec1d68757245656e439b81ed027600e40818105088904ee5368a7b14d229bc53b8a750aa60a4201dc0830b4e029437583090d92033c076856b01fe50ac189830f01360e042be83b706e2052409d8039059e1a6493485f9020604fc4f4803b0fe60b340e2413f8cee051428887d5135a04fa081d16f0206)) (q (ReplayFast.packedGroup 6 0x7ac97b8a588203050c0318aa100a629bc0808a4d078e01944509061114a1f8c36c9615070200f42be8a9b0cfa0aec3dd83490ce21c0453183e7045a003cae794d48203014c5378a9b01220aac03f88a51142298c3ee90610ebe28dc19e907b2aee296207fc05301fe1b6408091b114fd040654d806300a603fc5378aa10556298c24293bf146d03fe029803d019300eca20407f80c6014c469807e8123018c5508053007a15f454d88d32c3e0194121807f8e021b641ec80fe80cb018c550803d0afa0b4c54d406380a600f454d87070b2a16645378001151219fc0318a7f00ee196c03286d90f0e445c9628735149a29642ff82bb07321a8c438886f0fb2092cac78a632b4e28da032c03d037e0292031c053007a4e3c338810080a729bc54f806314c60b941d0825d00a5018e54f839500a61c041ae803d0afa2a6c0b78a5900ca2a842ca8599151e2a24537932f112e223c415885f211250cc52680631532109c449969f016217fc54b91f914fd018e34b803d0b322a242be8a9b29c6018c013907b14fd019636a83951536196401e857d11a619f49d0830d0bba522c37b86f5149a0ef444b8a8f153220fc08740539536196401e857d0486029442781bf06a2405455040518ac2000201eca6f20e22a2401e82e500a628dc54d825d1096090c53f807700a22a7c03f86cd101a189c0e38a4c80a30ebcb31403d953600f4550867d01fe298c1c388d300a22a7c03f865906861d3412186ab0d6a1bb436e923f026a17da028c03d00a628dc339806504860cf486c884b05f615bc02f81090e32231402840658e1e322201eca9b14c601940009543149a2344466805f153e01fc01e4065aa86293403282430dba07a40648331124e0a4c0ba4065953656740f48a5880bf1b8c18e856e80a701945318a9b00a61c1caa18153149a090cace805f14b2095c54f405380ca298c115839d1536197415f824511a2233455080ff024219f42428053021a202454c80910cc21a940c683fd0bfe08442728453100606b499687e31d3e293416783e72a79054e0328a631536091446888cd2a8629340b083bf153e00f40a9954c82c305843c39201076618fc1dc41219536298c55080ff223a418c0c6406595360afc122812100ca0b3c002879105561e3a032c065038f0ac454c406595360484550867d073a0afc12281c7153e1e3c03280050486189476083d307764b0c17c41c79542071c1558242838f1bd454d867d0cba0afc30484f5038d0486ad883d71536091413e82cf0d02048454f865d057e4d5454c80050f0e090c30486f12da6071e54d8a590e1208d2090ca9b057e09143a381f9149a0b3c00287930df6017e54d8747073a197403f8121112e1f7441f805f0f7e58ec0e38a7f20d62a5c3008a990d1e4d541de822883f31a5c88a83db23221e4a0fac2e5034d01fe425807e831b0f0c1a2410f8e1a45cc0fc90430d2607d411f84330c2a202c08792ce83130c449dc4185838a05420b2c1110039058e177804282470c444f5409f895e5112002cfa106ee0b540b2815302c63e0478f8e09289a03b403e8f77031239ac063812304ce1f3c35488df00720d049d193b30d7a29dc00282ef21524ebc03680670a223e7c208809e800b513407687cf0072099c7778f7706ee29541898f45049a0012091cfa102ca3e040a98f1f02c6382416a944d1eee062473580c702460ddc02182ef062609340c68eef030e06147d180390b5240720c6c2d51f42054c78f81651f0251347bb8043062609347a282ef02c638240c48e6b018e00140c68fa30b520d360f4801c800b3ddc091837700723e241a680050fee09143e49517137e06da0c4c1c51b0e50f4021818303123d1412282ef1dde00147c4437782d20ddc4cb81c51c12058c7d0437782d2099c16a42b7844a20c2114c229056e1ba21b8c1e900850dae34b877e86cf3b4414a4185830a099a094c0490a8d042e094826702150d96295851f1e190d6e80b85211e0905863c38357258a0584000434b8dfe065a1a2c053029e49b21a1c6cd0dde227a19bcbdd036a30d2043d25d010e0302199d16926c50cc637f81a6865f221c56a84d2863f1bfc2b084bf032e152c1848156863b1f7c28a431982de010a18ac56d0c8615bc9d780ed0cc6042217bc2f7215237820c7c18f1af62d6c3088b5c831f2d640c78b56847308e43ed43059ff205dc77f42f98e021bac14a8b0e81d321540be80e885d70be4175430390a65b0c0154087810e0672180c4b911da0e4217fcc6f17e60aec59e402f8df200ba17dc0272c150be62c7859117d10bc6181819685d730042c68bf485c3032c2e742d984ce0f8216bd67b17cd001e00390a484a7001c12942cd800e10aa165c0070de50b1e003837683a3001c0e842ad800e4eb2155c00725290a660039612852f001c4b14295800e51aa148c00709c1096e003825a84f7001c1cd4271800e2a42136c00704f5002e003800a84d3001c2ea4267800e4312132c007065d097e003855a81f7001c07d41e9800e07a212ec00725cd096600388c084af001caf3424f800e5292111c007266d086e003955683ef001ca7541f1800e4e9a0efc007052d075e003946483ab001c99441cd800e4d6a0e5c00720ed07160039358837f001c8f841b9800e0c520d8c0072655069e00391c881df001c077419d800e) (ReplayFast.packedGroup 6 0xb400680030b4a11443a08fd4810b049401e81651df605acb7a81d71e4d000e0b28efb001a000c2d2852924823f32016c00b1f8e049407e8085005a3f92042c20f041608147c08f491ec209840c4402d80163f1c07e8fe10b5e04940b2846311e25bd40ae400b8a9e00f4063812502ca3bec08b840d089a03447c080dd005a002c7d4812f019a0adc0428fcd23e614a4200913327823c9c2419318819b3f9410582051e92048c7b040c781a6031c7ea8e75099e0332005c12501ba084410482031fca3d247b08261037a0a7400590b881a30344016820d030e3ea2016c125007a00b42d78fe0805b059477d81170082505c41e844d006600b40e78fcd02d20c5cb7a4187841e081c1008f491ec20c440dc921880b7112c20789830f5a07f43e3882f008e06dc27b80dd0582001201ecfe3039a059477d8fe302ee00f400e8043024a52040cc884b220a016c32180dd24b105960ad8267030e0592066c0d1019a031c7c08e191cea518c6ac8497093e077a0c3c1871fc607362d48fe081fb3ea410480fd1e91061e0ad8267030e25ba07ecfa9040608341088f611f023f94a30826905c603f485b41b99fca0cb42e981d503720734a3e41cf8aae146c0ae41c782be3ae2047c08f1c3a0fe2085cbf70b1e303204acb4f012a56d40078792812b02545a7810a82ff317c15d8bea82971bac0bf4129836a0032090c0ef243104563c3817503e61f5207bc6570e91038607b802a81930bb40cb40b78dc6001a04cc6cd0aa60262050c0c924a502662bf8898812b51b42cf86dd0196249a045cb0d036a2c1a01ac4830069015e1b48120806b02dc02b80950ce611d419e808b0ae21b6438080a103aa237c0a582992b2612ac370933501c200d420e81e68117029442540578116015c04c80b7867a010a04dc371003902669dd8b8d044611c49db87910db21c0404a83e7022a4e0ca48809901de0a5c425884302520b2c12840578116025404582230352071c1f380b70e021b643399491013203bc0d3884b20f604a404d8057099a544204cd4911bb602640f141c787da022a05bc11505ea071a045c673039e077405b86d90e02022c021847b0ae258dc2b682d104be075446f83e7049e13340fc8ddb04e209420fcc479038d078e02b8196816f19cc05b41dd83ba022c5c241dd97be0bbc02181a30019073e620833d00860694542418f831e0aec46741c7822a46bc53d41ada16a138c13c419d86a607743cf418d9d1a21a490b89b282eb1e1c44541738b020032090c68b25c9022e95a82c70f21001ea77856f0ada065c045800680c31bfc090806082c341ec0a49265000d050637587c2827f04fc13f41218dba479409f84be800f001c0904101800e0402094c007047104160038302815f001c057403f800e00fa062c007039d02ae00382768137001c13d4085800e0312027c007009d01ce003890480bb001c45f405b800e22ea02cc007115d015e003880a809b001c44e4049800e220a015c0070055011e0038072803f203c7c9401b901e3e5a00ccf0d002f16cc78540078032026c021801702e60574003805900ba1f540a085688033006404d805b0085006604d80490085005e29f84ff0f22001c0268019002e006c023801f007602140948023067e270200fd44103d2001c0b9804d0032005c00d80470086007c042833f1191001e003805700ba14042c98174800f05cc003816102b9001e003805700ba14042cd950e800f015c02e8501020a0fb4003405b82821e42003c105109605cc46d805900b6015c02e804d008e14040c687a511c6006400b814b06ea04141de857d099a0b4c00380ab114219c433688b30f36238454e88d4831b41ec08241759096041207dc0fb216d05ce0b48b2b034a25ca0b0c1b51185057600e800c82b31604b4a8332806300c4a10404b86ca0d6a024c04b00921c1c1f183f682a71b7439a414180960124380835702b904e616c80128217165442585610dba042c493412da04209fc42194f524820562090c0f50432052a087c2cf13e20012086c10d072a0e845d8410d984e0e1c5eb410997f60ad45a140ab88e202aa080c6eb1106065a055c675033902460008c2080ff25d479540318ae211fc24086e320de41ec2b7859504b200c40f1406582d63be2031c56704d9014eaa18b18801f0034371800f067a44d4b428381014a212c2b6856f00be11ec08481d500c6014caf786ac80c71bb40d18c0d17522fac0a08b74801f003cb31856d08f6212c040856f0dc6018c03283ad00be042418a81d500fe3782032c00f2cc60ecc031800f2cc615b423d856f0dc602b4032807f8e1a1f42032c00d001e15bcb31836d00c615b423d884b0102378417b826700ce47bc3f281730a720f441e481d31631018e006800f0ada19244258081224e014e2b6847b0ade1b8c02f95ef287e0abc18a91ef0259003e05281bf007611f2006ca9b007a15f4029806315420034121803b0dde587c37189310f862a5a006ca9b00c62a8433e8053007a15f446888cd14de040453f865b001e09f404882ab00fe22944508a63105620fc8308485070e28dc339823304362a242d3807708da02c48a095e903d2130421082c3046208bc52c904301564b6454c87b502721094006400f80a629bc0318aa1153629341e38065114a22843f190610556298c1f3800f2866))) (q (q (ReplayFast.packedGroup 6 0x2f920b1c00916bd05860048b20827b0024639413580123262098c009178d04be0048c26825b002460e41298012324a091c009194104860048bd0823700245a8411980122fca08bc009167904560048b66821f00245ff410b801231ba084c0091855040e0048c2281ff00245bf40fd80122cba07dc00915d903e600483b481eb1c9439885150e361c9409040ef80121e3a050c32729ea218a04dc009048d018e29b8062810300241dd403f801200fa00fc009174e0e545ff401b803616ac00f405780024b12007d4c1127d0026004804302de003c3b080a0801f003c04d8008801f06d400480430dd6003cb0a816f01dd003e0048b4f0012010c02b8bf517ce139c2bb833d05ae020427c8e268013039c02d800916ea05bc00740ef8076212a06dc76f0fa102de5cd858f171d015e8a690710b3602dc06d805712ba1bac0b7803b2bbd036ea05805a816f502c02d800881471bac92d81712a6102460f692171331017e16d83cf06c50026077800904860bbc02f400985de002402fc043034a001a004c05f180e0aac606867d05de010c00381c917520b6c09b96110012036c37a8bf70b22301421a8bea80eb042c2c185891801017e05180ef05de01d40528043016e017c382809080eb1e1c03a40a381461bec3c381a712860dbca2040a382c6001c07782ef048602942b7914d0146161c5f840ef85de010c387800f81ce003a051d685014a0524425856d0146116417b8de102620e2a073c1a501a902863c880a081bf0ecc08d800281ab04a4003403f848e00fa055c17d102d029e3258213283209d204fc11902fa05e4734409385be099c18d408d82661ccca39408386460ab203fc6eb05e101de38c873101f50186b058573090200aa02dc1a302510156110863080a30714276404d8652074201fc3b7000500d60c284ec8067039c03f403184ce2782006c0a71809001e0188035000e1b7437d81a7001a1e1c0ba805506de087a006c031000e29d4028800d04fe1bec0d386dd006a45345358a790066215c2bc84490e76035444b4007806200fcada80070dc61e4a003c5950e0a001a01fc03114ea00045368a77229a29ac006808309d606ec53891a514d213e42bb9020806b29d4018914d14d615bc2b8907b0afa1654235845914d201dc0068a6d000200d453b808301320a1c8128a7914e61db4371912d0fae065c07781c3015500d60188a750ade16540008a6d001a453483d807714d215c422c81150f6e04b2019c03303e21252018c03100ae29d453d800d0f1e171c53c857901fa1024536806114ed00c601a8a6900ae29ac53a8031007e44d40498a30806300c42b7403f806a016c371805704ba03d4173804d0b4e158425f813d289a0c7c21c96a2806b016c0468057109641ec9c1803f026a169c25f809f01f200d4179405b80b606a4534405b8f22016a046c6e305a228c402b8a6b14ea024c534884b011a169a049c483012613a4040800d09f215dc71340578206015c0a18a5e80af04240068a7514f641cc53696951142418423d8571026a15b42be810301fe0b6c02b8a452c6e037a084d07314da29d40068a7b14f215e407eca790f9a23ac369849501fa059a081ca77020629e4366800d08f629d453d90730ada29b4041857d0f9a4bec2ba8a71234a29a2081c79114ee11ec53a8a7b0ada41cc915857d01064bec53840ff82de295207ec03311b229c206fd26f1461037691881f481a71ae42b640d18f12000a066d1f9083a19b489b84ab08ce4d1a063c6c50cda0cba04fc331061212fa04ec7010f2102369db86e302c20d2c3c84079a6de05840d3403d8e8e1e3c1da803d000500fe23a803f0ace221a036c6fb04c5016e9df848300aa01b42e880110906510402d8055008642a49d7806f00ce003428187d480b7120c02a805b00db53f416289e080b7174402d81a50dc60154021922b001e250c0a390a9015a251403689290f15016e1d980558dd61d5c31f86e500b60154383803b0ef9016e16e95b9067a1b949158701121e4b1414b889b11f60794010830680ab1b9401d805b067a023402a83df00f10156167810f000a0a7c2bb90370b0207a402a408d80b656e419e807907be0b3c180800480f356e40f4808d001d016e915833d00b61bac3ab864300f21b92046c62d10320a8202dc70100b5021627181ad01ba09ca02dd2c5005a245202ac1030211011e33f817a8083071c153403d8e8e0272019c043011900b609882cc8017060c901400382b600f40428003005a002c7e3850b23e6165c006400b805a3f540018085007a031c09281651df6045c020800b1fb604c4299855f1fc23f342d884870802016a016c0030a3600f4063812502ca3bec08b804101be01547e38033001600b47ed81310a66157c0238fcd03fa185c3cc84830f7a102c174405580060214092803d0a161d047ed8fe10b4216bc07f402d889a110c7ed85331f99000e092803d00063f6c2858fc71fc200b42d88fd501be015422784431fca18a47e6405580063f6c09881251fc200b42d88fd501be119402381fd0a163f1c019803d018e059477d811700821e9c02a87b5100e027c2419479081e3f341ff9456813f000c7ed8fe1005a16c47ea8465007a031c09281651df6518c20593d51cea027c793402d810a0572001c085007a031c092854f00163f1c7f080c50b5e) (ReplayFast.packedGroup 6 0xf5c0004037829602944854033831e2672017c3a1223d00860218960803300bc02581e901aa00842ca805b1096550c00c8b7b00662c745f181750cca1b7405a80368043008400c81e90079008606a81e90042068c5bd402180320e9c06186cb030230841ae81a1173a006402d8c2518221bbc32f93a12c1a1a2434180211831012e00c81e9024e2d3c01e40458e0e0b940f88196805f00bc63c8045034a2a4a022cbfb0032049c5e2801d008615e40df884f03a2320c9b186ed0fd100be00c903f008a4dbc38b937b01de00bc1d08003224a02ec01d402f80322f8c6038bef017600ba022c0b3169e309400c8043003a04ec427816f0af205641598c20806f57fc5d74033a22e2c740df8b7b180e0064425890b17c62ebc2ba842e805f02646104029879e04c2010c43505622cea00cc103036a04d2007c00f1ce605e47e04017961e03d42eb400f82fa39c2000c00f2b821bec3bf8695252e0dac000800525ae4cc400b807100322fdc58b8be9038616740548006803302cc06a8091259600ca000c00f2b821bec3bf869506d600a400c8001004100a64ac8be88033003cae086fb0032008663c8bfb28fe06ac54940198df60064a3f95c1001e1bec1b58b17168206ac5254019801e570437d877f0d2a4a5c1b582bb17ee13ac2ce8007003202a40c640198efe1a541b5800723c602440788032801f1bec94b857d006e003c00b8021005e1bec1b5877f0d2a57040228019002e4b14010800f0df216ec325863f252e45ec02b835d01be012c014821300da4d1410a80f9010901b606f80f904e5012e0388005057606ec5b88659102610c406a81910095015e0108017008a1bec3bf869506d64a5c02b806d258e2e9415d800500e303649a2406d8316485a02bc6fb06d61dfc34a95c1008a006400b8021006e00a402b811706565ac202bc2130d2a192c31f86fb00ae001415d890305122e9413a827303861b74b5880c9258e513c19240578d2a4cc43ea4029802e00dc02286fb0efe1a541b5828d2662070c044828f00f1008600b800f008a570437d877f0d2a0dac94b801900423fcc80b81d5078a167406a4021802e4b1400795c10df61dfc34a8021084e075408583a1034e000c17280f880431bec1b5877f0d2a57040228019002e4b147f38037008a570437d877f0d2a0dac94b917b0032008400293310b66404a010c6fb00da07d406f4019a2f6508c21f843d005201c4a6081fb0519005e37d947f01aa570400092ea801f1bec3bf869522f657040078001252e0dac36e85670b3a0a540488aa6801f00dc02295c10df61dfc34a836b252e015c36e96b10e6a08941ac8017000a284c871800f01120b240e18021051e3d9c00c8f6c80431bec19081a6803314a400c811f0656053c78b401780ae1bec36e87352d6200dc022836b0efe4a5c8bd8265022e0a14144808b0d2a02342948e4f1dce30a400b8021294d023634a863f1d223db45038213014e23947ab83f304922b5a045c6fb06d61dfc94b917b00da072a03ccf6d0b663daa02bc0452b821bec3bf869506d645eca11843f087a4d04014873d042e53041464037a2f6015c64795c100021bec14d8057008a57048bd8c8f000204a49628b93006e3012036c6950c7e0a141448f671d0a281c0534057ab821bec3bf869522f6015c9a0806c80af015c0ee86fb0dba04fc39a405780ae570437d877f0d2a192494b800118be109c80f808d232e52541404057808a570437d877f0d2a45ec2ff8057084e01b47f38079239e000437d86950bfe01b431f872b0266471c0458f670642084c0d885df1ea20784800408b850a0a3c00280bd1d0901e62ff86fb02a501b68e3843c80af17fc62f80010c0201b462e4045ab82077c00086fb008a0dac3bf863f0c92046c8bd8b4b0d2a2cd402b889310b6214494b857d084e218441680b1164e19e432c90e910e61a7c2728079019a2d2203cc6d32a162af202bc5ff0c0201b45a44045ab82077c00086fb0efe19e494b857d06d645ec03c808b01fa011402b802f853600ba02bc4eb02c62c141c7829b14510116ae0805703bd00be275802f008a224a07ec6fb06d601e404595c103be00043bf86950cf24a5c8bd8b3901fa4b1457e4117a4263f9a07ec00101fa1be42dd81170cb21beca458431112e217c2f2859d0dba0d9c1b240fd8bfe18040368b3680f3077cae086fb0efe1a541b5929722f607940c2811709d6078c2bb807901f907960ef86fb0efe1a541b5857903ca01e449541e583be1bec94b95c100021dfc34a864922f640a446594c7292a17ea0f1d01b298e40a20efc6fb06d64a5c2ce805b163903c6078811311961f520eec6fb2d61075e2c4960881b7036c48e41d597f6109c5f741cf82ea000a0e6c1f1109601e405240ab81560c120e3c1c702cd072e38086dd03a2072c06f41c783e202020e1ce910b663a320e0c78523f904c61b088a1071e18dc8ba905e81d703ac90b837e81d708f492e401f803e0e841c3813080cb03ac0328f2481a30d5c07a4009801203420dec009108d0436004810c8377002417f40af801202ba0dcc009038106de0048750835b002418541a98012289a0ccc00913e9065e0048ab08313002440f418780122f620c2c0091689060e00491e082f700243c6417580121e4a0b8c009191505ae0048c1482cf00241db41658012)) (q (ReplayFast.packedGroup 6 0x4dc12186ef000e0b742be803b0ece228483082fd01f62c6c0b880f70031007600e8bd3072a212c01d8008803b006412186ef000e1e4432c867d003a03540b681e9018e2f0c5e481412d550076003801d007e1c340888b1b005e0e542cb800300461522017cba901ca2f22015c0ef09d900a60d683e0804f00d406a4021824a0a0c0ad401385060014a464001837e0002008c16900620144008400f8ae6003c009847b0c92190cb0580d50042041c0e2881d010e0a9401380af00524b4c077402989021944321800702ce09d4a74831301c1009e03280592552026a00bc1e9000d004e06a8013001f003c079825d002e001c02c80050101005e23d84810c921944b0580d50dd60404065833b22ce0304067400f84ce1204b05802b001e001c0f481132a2a01bc0958016801f582c240802b05ce017419c807300b2003c040401789021bac024831b03b6145a00ac1bf000d00060008006801f0974002c0012b060354002800f001206940de400f800a0294ac18175002a003c1e9800101aa062405f813900261784135833501b609043d08060802b00140529070801f0004ac180d505ca001411b837f001e09f401380a502f6005c05581c5002a4894a568157085a01ac03493f5003200e45238075086a18aa013c00f04fa0b940009583000a03ac00bc0d5014a00ca007c0272b060354014802f004e00a411b90670702560c0028017006e2c7c00c86ef001d00deac1805a805f068c0b04029846e419c1c080012b0600140148037007a005c15880d50032397c0c98897112a223c42f8835209200bc02086ef2c3e581c175815517d9010660d8bf10b2245a2017ce5f111e412432c83c9005e5a6c1a18c6a807b00dc0028029002e560c15882e5046e0dfc833838101aa1a640a381490032074c10d8e5f083e096c14882a9112e223ca7981eb10be20fc82496ab034627b40ca887709ca04145fc4037846e00ec8334029846e419c01d80292b060ac406a801902ea074c20f81a90c463fec0be903a80530004ac1800500320ac406a8175005204bc09e83c90b223fe2014c19301aa016c07f8119025a1b442c888ff0c12229445188dd10be20d40a2810e804f560c0138001005100ce0bd85ce8053016c5914027846e419cac1803b03a615b2002c005014605ea002c3ab05be001402a8026800b001411b83ab218e034c76090e103d2501c06a80a1017100161d58655000a0714092400587560674760865501aa006411b90c711b254c40138005024a01f40f480a1028e013c38586230065009e76090e30249009602181b502ea00fc0878109025e1604b4a8553114a4bec41f816b0bde17fc8e180c702c90086074819b01a9003621681770439001e02180d5034a060c02180d5007a04dc0e480190cb2001c1de835f0041001e0228029039203e402180d5007a04dc01b800d1e4a46447e0805b0796001a006c029008a1becaf081c901f2000c00c804301aa00f409b8095006e1dc40128027001a010404782831c19003632c83c107962dd45fb8beb1632288c03d94e3112e089c31d800c804b00a40e480f90086035404a802529ea1172022c1c901f2073a01ec043008d00a60218037007a1b5406a804705b600a402283c118190116b1a865f0cca32340638c40807b03545b58bcf173500de0e4804301aa00dc04a803d16d62e6c09b80450b220f3c5c4843517261bd4341911d172e584201ec037012a072402180d5008a4a2c01e888f17a641242c88bbf086a2eb488e83c9175101162be857b20e6212c6168591188100f606a8137012a4a2c44790892256017c60640378afa072402180d5007a011405b928b111e422402580371785012e945888f2112163c5e9912b18190116010803d00860354022804781aa068c5d44045a516223c844857d085e44ac029403d808603542bd857d109615b419b847b0b1a30b201bc13700be0a2c63f95431681003e007855c80371c1c04e40178d9a1b545be400f802e003c8398a48801f005c000801914a6006c2be8b530b0e2cfc21a884b001d006e0c080178002005c5298b470b062d4a00bc1d702e6292a007c11516ca2d4c5b08b310cb21b3433d8609038100061eb804507ae006c00b800f003207cc0008707006e546ca1a8097163100de007803b001e1b7438380ac80371c1c0e640178e2e016a003c697000e05841d38af8801f53940a18174800f000c0b486950ee2485c0074001800e09f416793990e2e0f5c003827d00024b5c0ba80dd002d001e1eb8707000e00040ba805d2a0a0dbc0d34007806e006c38b80072c56165408994f520a6535c033948d0c31001e00081750e2e020c03180190576001c38787710afa09f438395e10b2a53d4434803d03ee489c1518047034a05fa023c11d05720af415d80a91d0e38f4736834f034a057c3fc897117be505c023403d8e0e071a01bc00102ea03444a4401b800209f401b8169007a006c3ba84fd143e166490b401b807a00dc0b4800104fa1c1c27981ff242e0054a1a836d06e605d412a94d7037206dc03b801a807b00dc13e803d02d20f5c172952b01d6027a01ec0010eea1dc401b816904ce09f4172803d0106018c3fe804b00ae535c82b80e30041015e0b482e5032e15ac133808104a608ea025c09303d21b7c0f7861b09c500f60ba8000806f1c5c06a4001806e) (q (ReplayFast.packedGroup 4 0x5d40cc85cf287a10b40be90f0800f0014003808102de00140038081061e059c00083130126175c06a803b02f6003c0cc80aa800f000400280d50006001c0ba8151007e50f496d82670055001e0018007000a002c00480c503d206e2005c1750002539401040078006000400393af005a07a40df801b055e00240098534800f000406a81750021001600180050002002a001c16f0286001a000c1270086000c18c8001003a005c16e81ad003e06d40d981af0dd601341328043002e0b7400181ad06a60d540b3826f04d60c6400c8015048a1bac1778347001a1c2c06b905513da11043118f5b0fda3dba00fc32d00fd007600a85d1002f00540018043003a006400a801700060004150862d004642ea00ec701052e4b1200bc0150006010c16e803b0e020d5c96287eb052e00a200ac04303b203ba001c0430006483c0ba815a8007010c0018015037e03ba00ac701005a4b12001c01922a2010c0ba800100060dc40df8187021a007c2018024801b010c587803b033d002e07380018002005c0ae400182d20004133800d001600ec010814c801700340b48001000e1bac007800b05c1003600a817a800300540bd800102d2007400780b92d4a518c076800c803b05a400a803b0f22008401340018002001c1a6884b003a048409180d5079e) (ReplayFast.packedGroup 0 0x605d4000800702b500060038001000a0354001803b001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30702 : (runProg 6 (evenMask 217) (s30702,get4 s30702 0) p30702).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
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
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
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
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h64 h78 h91 h96 h106 h109 h110 h112 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s30702 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,(R Z7802 u64 64),(R u1 Z4 1)⟩,⟨(R u4 Z976 4),(R Z4667 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u1 Z1663 1),(R Z5624 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2667,Z6820,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z208 65),Z3858,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1131,(R Z4998 u120 120),Z1131,Z1131⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5804,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2810 53),Z7013,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4202 u96 96),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1313,(R Z5201 u112 112),Z1313,Z1313⟩,⟨(R (R Z2081 u112 112) u120 120),Z6130,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7272,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z723,(R Z4458 u96 96),Z723,Z723⟩,⟨Z1500,(R Z5351 u96 96),Z1500,Z1500⟩,⟨Z2407,Z6545,Z2407,Z2407⟩,⟨(R Z3260 u125 125),(R Z7651 u64 64),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,(R Z7833 u110 110),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),Z4706,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1765,(R (R Z5647 u96 96) u120 120),Z1765,Z1765⟩,⟨Z2707,(R Z6862 u64 64),Z2707,Z2707⟩⟩,⟨⟨Z277,Z3882,Z277,Z277⟩,⟨Z1164,(R Z5041 u112 112),Z1164,Z1164⟩,⟨Z1969,(R Z5852 u112 112),Z1969,Z1969⟩,⟨(R Z2881 u64 64),Z7058,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4261 u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1369 91),(R Z5245 u96 96),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2193,Z6226,Z2193,Z2193⟩,⟨Z3088,Z7353,Z3088,Z3088⟩⟩,⟨⟨Z757,Z4494,Z757,Z757⟩,⟨(R u14 Z1516 14),Z5416,(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨Z2445,(R Z6626 u64 64),Z2445,Z2445⟩,⟨Z3341,(R (R Z7684 u64 64) u110 110),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3756,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),Z4921,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1818,(R Z5692 u112 112),Z1818,Z1818⟩,⟨(R u117 Z2738 117),(R Z6900 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z333,(R Z4070 u96 96),Z333,Z333⟩,⟨Z1200,Z5074,Z1200,Z1200⟩,⟨Z2001,Z5986,Z2001,Z2001⟩,⟨(R u121 Z2934 121),(R Z7141 u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z639,(R Z4371 u96 96),Z639,Z639⟩,⟨(R u91 Z1390 91),(R Z5278 u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2233,Z6377,Z2233,Z2233⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7506,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4540 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1556,(R Z5538 u120 120),Z1556,Z1556⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6686 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3427,Z7738,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3791,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1114,Z4967,Z1114,Z1114⟩,⟨(R u68 Z1859 68),(R Z5735 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2759 53),Z6965,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4116,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1270 121),Z5147,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2028,Z6058,Z2028,Z2028⟩,⟨(R u121 Z2977 121),Z7185,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 (R u14 Z666 14) 16),(R Z4422 u96 96),(R u16 (R u14 Z666 14) 16),(R u16 (R u14 Z666 14) 16)⟩,⟨Z1469,Z5306,Z1469,Z1469⟩,⟨(R u106 Z2271 106),Z6469,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3211,(R Z7596 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z908,Z4620,Z908,Z908⟩,⟨(R u91 Z1597 91),(R Z5593 u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2613,Z6745,Z2613,Z2613⟩,⟨Z3536,(R (R Z7765 u64 64) u110 110),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3614,(R (R Z7814 u64 64) u110 110),(R u1 Z14 1)⟩,⟨(R u4 Z984 4),(R Z4671 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1698 65),(R (R Z5635 u96 96) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2671,(R Z6828 u64 64),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z218 65),Z3862,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1137,(R Z5005 u112 112),Z1137,Z1137⟩,⟨Z1937,(R Z5840 u112 112),Z1937,Z1937⟩,⟨(R u53 Z2820 53),(R Z7023 u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z517 u27 27),Z4212,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1320,Z5223,Z1320,Z1320⟩,⟨(R u106 Z2176 106),Z6146,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z3039 121),Z7280,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z745,(R Z4463 u96 96),Z745,Z745⟩,⟨Z1504,(R Z5366 u112 112),Z1504,Z1504⟩,⟨Z2411,(R Z6565 u64 64),Z2411,Z2411⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z7659 u64 64),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3683,(R (R Z7839 u64 64) u110 110),(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),Z4722,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1787,(R Z5651 u96 96),Z1787,Z1787⟩,⟨Z2716,Z6871,Z2716,Z2716⟩⟩,⟨⟨Z301,Z3886,Z301,Z301⟩,⟨Z1177,Z5048,Z1177,Z1177⟩,⟨(R Z1974 u110 110),Z5860,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2885 u64 64),Z7083,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4272,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1374 91),Z5252,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2198,Z6254,Z2198,Z2198⟩,⟨Z3093,Z7367,Z3093,Z3093⟩⟩,⟨⟨(R u16 Z766 16),Z4502,(R u16 Z766 16),(R u16 Z766 16)⟩,⟨(R u14 Z1520 14),(R (R Z5514 u96 96) u112 112),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u16 Z2458 16),Z6642,(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3355,(R Z7696 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3761,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,Z4926,Z1088,Z1088⟩,⟨(R u4 Z1828 4),Z5696,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2744 117),Z6907,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4080,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1209,(R Z5108 u112 112),Z1209,Z1209⟩,⟨Z2008,Z6002,Z2008,Z2008⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),Z7155,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R u109 Z645 109),Z4388,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1394,(R Z5292 u112 112),Z1394,Z1394⟩,⟨(R Z2238 u105 105),Z6394,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨(R Z3179 u64 64),(R Z7530 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z873,Z4552,Z873,Z873⟩,⟨Z1563,(R Z5566 u112 112),Z1563,Z1563⟩,⟨Z2576,Z6702,Z2576,Z2576⟩,⟨Z3471,(R Z7750 u110 110),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3806,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1118,(R Z4979 u96 96),Z1118,Z1118⟩,⟨(R u68 Z1864 68),(R Z5743 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2763 53),Z6979,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4124,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5174 u112 112) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2033,Z6077,Z2033,Z2033⟩,⟨(R u121 Z2981 121),Z7228,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z705,(R Z4427 u96 96),Z705,Z705⟩,⟨Z1473,(R Z5327 u96 96),Z1473,Z1473⟩,⟨(R Z2293 u112 112),(R Z6478 u110 110),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3235 u64 64),Z7620,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z915,(R Z4653 u112 112),Z915,Z915⟩,⟨Z1607,(R Z5599 u96 96),Z1607,Z1607⟩,⟨Z2639,(R Z6760 u110 110),Z2639,Z2639⟩,⟨Z3547,Z7782,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,Z7820,(R u65 Z21 65)⟩,⟨(R u4 Z990 4),(R Z4678 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1736 u42 42),(R (R Z5639 u96 96) u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2677,Z6842,Z2677,Z2677⟩⟩,⟨⟨(R u14 Z242 14),Z3874,(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1151,Z5023,Z1151,Z1151⟩,⟨Z1947,(R Z5844 u112 112),Z1947,Z1947⟩,⟨(R u117 Z2844 117),(R Z7030 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u91 Z538 91),Z4232,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1328,Z5234,Z1328,Z1328⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u110 110),Z6162,(R (R u106 (R Z2183 u105 105) 106) u110 110),(R (R u106 (R Z2183 u105 105) 106) u110 110)⟩,⟨Z3072,Z7290,Z3072,Z3072⟩⟩,⟨⟨Z749,(R Z4467 u96 96),Z749,Z749⟩,⟨(R u14 Z1508 14),(R Z5397 u112 112),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2421,Z6582,Z2421,Z2421⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),Z7667,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3691,(R (R Z7845 u64 64) u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1043 53),(R Z4908 u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1803,Z5660,Z1803,Z1803⟩,⟨(R u53 Z2722 53),(R Z6878 u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z321,(R Z3958 u120 120),Z321,Z321⟩,⟨Z1181,Z5059,Z1181,Z1181⟩,⟨Z1981,(R Z5871 u120 120),Z1981,Z1981⟩,⟨(R u57 Z2918 57),Z7112,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4291,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1379 91),Z5257,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2212,(R Z6290 u64 64),Z2212,Z2212⟩,⟨Z3097,(R Z7387 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),Z4510,(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨Z1544,(R Z5518 u96 96),Z1544,Z1544⟩,⟨(R u16 Z2469 16),(R Z6658 u110 110),(R u16 Z2469 16),(R u16 Z2469 16)⟩,⟨Z3375,Z7720,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3776,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1100,(R Z4933 u120 120),Z1100,Z1100⟩,⟨(R u4 Z1836 4),(R Z5704 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2751 117),Z6920,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R Z4095 u112 112),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R Z1231 u120 120),(R Z5118 u96 96),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2014,Z6018,Z2014,Z2014⟩,⟨(R u57 Z2950 57),(R Z7167 u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 (R u14 Z655 14) 16),(R Z4406 u120 120),(R u16 (R u14 Z655 14) 16),(R u16 (R u14 Z655 14) 16)⟩,⟨Z1420,(R Z5296 u112 112),Z1420,Z1420⟩,⟨Z2247,Z6422,Z2247,Z2247⟩,⟨Z3183,(R Z7551 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z887,(R Z4596 u112 112),Z887,Z887⟩,⟨Z1573,(R Z5570 u112 112),Z1573,Z1573⟩,⟨Z2598,Z6725,Z2598,Z2598⟩,⟨Z3491,(R Z7755 u110 110),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3827,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1123,(R Z4985 u96 96),Z1123,Z1123⟩,⟨(R u117 Z1900 117),(R Z5749 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2787 117),Z6992,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4162 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1291,Z5182,Z1291,Z1291⟩,⟨Z2046,Z6094,Z2046,Z2046⟩,⟨(R u57 Z3001 57),Z7242,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u16 Z709 16),(R (R Z4443 u96 96) u112 112),(R u16 Z709 16),(R u16 Z709 16)⟩,⟨Z1481,(R Z5341 u96 96),Z1481,Z1481⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z6502,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,⟨Z3245,Z7633,Z3245,Z3245⟩⟩,⟨⟨(R u91 Z948 91),(R (R Z4657 u112 112) u120 120),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u16 Z1612 16),(R Z5605 u96 96),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨Z2658,Z6773,Z2658,Z2658⟩,⟨Z3568,(R Z7787 u110 110),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R Z7827 u110 110),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),Z4690,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z1746 106),(R (R Z5643 u96 96) u120 120),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2690,(R Z6847 u64 64),Z2690,Z2690⟩⟩,⟨⟨Z264,Z3878,Z264,Z264⟩,⟨Z1160,(R Z5037 u112 112),Z1160,Z1160⟩,⟨Z1957,(R (R Z5848 u112 112) u120 120),Z1957,Z1957⟩,⟨(R u117 Z2848 117),(R Z7036 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4242,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1337,(R (R Z5240 u96 96) u112 112),Z1337,Z1337⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u110 110),Z6210,(R (R u106 (R Z2187 u105 105) 106) u110 110),(R (R u106 (R Z2187 u105 105) 106) u110 110)⟩,⟨Z3084,Z7334,Z3084,Z3084⟩⟩,⟨⟨(R Z753 u80 80),(R Z4486 u112 112),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u14 Z1512 14),(R Z5401 u112 112),(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨(R u109 Z2441 109),Z6602,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3321,Z7676,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3721,(R (R Z7851 u64 64) u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1059 117),Z4916,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1814,(R Z5688 u112 112),Z1814,Z1814⟩,⟨(R u53 Z2732 53),(R Z6883 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z328,Z4058,Z328,Z328⟩,⟨Z1189,Z5064,Z1189,Z1189⟩,⟨Z1990,Z5966,Z1990,Z1990⟩,⟨(R u57 Z2927 57),Z7128,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u14 Z605 14),Z4308,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u91 Z1386 91),Z5263,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2223,Z6362,Z2223,Z2223⟩,⟨Z3101,(R Z7397 u64 64),Z3101,Z3101⟩⟩,⟨⟨Z811,(R Z4528 u112 112),Z811,Z811⟩,⟨(R Z1551 u78 78),(R Z5525 u112 112),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6670 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3417,(R (R Z7729 u64 64) u110 110),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3784,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1105,(R Z4945 u112 112),Z1105,Z1105⟩,⟨(R u68 Z1851 68),Z5723,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2755 53),(R Z6931 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4106 u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1235,(R Z5125 u96 96),Z1235,Z1235⟩,⟨Z2024,Z6038,Z2024,Z2024⟩,⟨(R u121 Z2973 121),Z7176,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u14 Z661 14),Z4414,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u91 Z1430 91),Z5300,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2266 u42 42),Z6442,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3206 u125 125),(R (R Z7563 u64 64) u110 110),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z897,(R Z4608 u120 120),Z897,Z897⟩,⟨Z1593,Z5586,Z1593,Z1593⟩,⟨Z2608,Z6738,Z2608,Z2608⟩,⟨Z3528,Z7760,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3832,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1127,(R Z4989 u96 96),Z1127,Z1127⟩,⟨(R u117 Z1909 117),(R (R Z5798 u112 112) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2806,Z7006,Z2806,Z2806⟩⟩,⟨⟨Z440,Z4182,Z440,Z440⟩,⟨Z1305,(R Z5195 u96 96),Z1305,Z1305⟩,⟨(R (R Z2077 u112 112) u120 120),Z6114,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z3013 57),Z7254,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u16 Z713 16),(R Z4450 u96 96),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R Z1496 u125 125),(R Z5347 u96 96),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u14 Z2364 14),Z6526,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3256,Z7643,Z3256,Z3256⟩⟩,⟨⟨(R u91 Z961 91),(R Z4662 u112 112),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u16 Z1620 16),(R Z5620 u96 96),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2662,Z6800,Z2662,Z2662⟩,⟨Z3585,(R Z7795 u64 64),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3594,Z7805,(R u1 Z5 1)⟩,⟨(R u4 Z978 4),(R Z4668 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u1 Z1668 1),(R (R Z5632 u96 96) u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2668,Z6821,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z212 65),Z3859,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1132,Z5000,Z1132,Z1132⟩,⟨Z1924,(R Z5813 u120 120),Z1924,Z1924⟩,⟨(R u53 Z2817 53),(R Z7015 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z493,(R Z4204 u96 96),Z493,Z493⟩,⟨Z1315,Z5202,Z1315,Z1315⟩,⟨(R (R Z2082 u112 112) u120 120),Z6138,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 Z3036 121),Z7275,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z742,(R Z4460 u96 96),Z742,Z742⟩,⟨Z1501,Z5352,Z1501,Z1501⟩,⟨Z2408,Z6546,Z2408,Z2408⟩,⟨(R Z3261 u125 125),Z7654,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3671,Z7834,(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),(R Z4714 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1773,(R (R Z5648 u96 96) u120 120),Z1773,Z1773⟩,⟨(R Z2713 u120 120),Z6863,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R Z279 u78 78),Z3883,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1165,Z5042,Z1165,Z1165⟩,⟨(R Z1971 u110 110),Z5854,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2882,Z7062,Z2882,Z2882⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z4262 u96 96),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u91 Z1370 91),(R Z5246 u96 96),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2194,(R Z6230 u64 64),Z2194,Z2194⟩,⟨Z3090,(R Z7358 u110 110),Z3090,Z3090⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),Z4496,(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨(R u14 Z1517 14),(R Z5509 u96 96),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2446,Z6630,Z2446,Z2446⟩,⟨Z3351,(R Z7686 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3758,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),Z4923,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1822 4),Z5693,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2740 117),Z6901,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z334,(R Z4072 u96 96),Z334,Z334⟩,⟨Z1202,(R Z5075 u96 96),Z1202,Z1202⟩,⟨Z2002,Z5990,Z2002,Z2002⟩,⟨(R u121 Z2936 121),(R Z7144 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u109 Z640 109),(R Z4372 u96 96),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R u91 Z1391 91),(R Z5281 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2235,Z6378,Z2235,Z2235⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7508 u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4546,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1557,(R Z5552 u112 112),Z1557,Z1557⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6690 u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3430,(R Z7740 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3794,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1115,(R Z4972 u112 112),Z1115,Z1115⟩,⟨(R u68 Z1860 68),(R Z5736 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2760 53),(R Z6970 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z384 u80 80),Z4118,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u121 Z1271 121),(R Z5158 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2029,Z6062,Z2029,Z2029⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7187 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u16 (R u14 Z667 14) 16),(R Z4424 u96 96),(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨Z1470,(R Z5309 u120 120),Z1470,Z1470⟩,⟨(R u106 Z2272 106),Z6470,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3232 u64 64),(R Z7604 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z911,(R Z4650 u112 112),Z911,Z911⟩,⟨(R u91 Z1598 91),(R (R Z5594 u96 96) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2623,(R Z6747 u64 64),Z2623,Z2623⟩,⟨Z3540,(R Z7767 u64 64),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,(R Z7817 u64 64),(R u1 Z15 1)⟩,⟨(R u4 Z986 4),(R Z4672 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1706 u105 105),(R (R Z5636 u96 96) u112 112),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2672,Z6833,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z219 65),Z3866,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1141,(R Z5008 u120 120),Z1141,Z1141⟩,⟨Z1939,(R Z5841 u112 112),Z1939,Z1939⟩,⟨(R u53 Z2821 53),Z7024,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4226 u112 112),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1322,Z5226,Z1322,Z1322⟩,⟨(R u106 Z2177 106),Z6150,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7282 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z746,(R Z4464 u96 96),Z746,Z746⟩,⟨Z1505,(R Z5369 u120 120),Z1505,Z1505⟩,⟨Z2418,(R Z6566 u64 64),Z2418,Z2418⟩,⟨(R (R Z3312 u96 96) u120 120),Z7661,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,(R Z7841 u64 64),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),Z4726,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1788,(R Z5652 u96 96),Z1788,Z1788⟩,⟨(R Z2717 u120 120),Z6872,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨Z302,Z3930,Z302,Z302⟩,⟨Z1178,Z5050,Z1178,Z1178⟩,⟨(R Z1975 u110 110),Z5861,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2914 57),Z7107,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4278,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1375 91),(R Z5254 u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2204,Z6274,Z2204,Z2204⟩,⟨Z3094,(R Z7369 u64 64),Z3094,Z3094⟩⟩,⟨⟨(R u16 Z768 16),Z4504,(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1531,(R Z5515 u96 96),Z1531,Z1531⟩,⟨(R u16 Z2461 16),Z6646,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3357,Z7699,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3762,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1090,Z4928,Z1090,Z1090⟩,⟨(R u4 Z1831 4),(R Z5698 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2745 117),Z6908,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4088,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1211,Z5113,Z1211,Z1211⟩,⟨Z2010,Z6006,Z2010,Z2010⟩,⟨Z2946,(R Z7159 u110 110),Z2946,Z2946⟩⟩,⟨⟨(R Z646 u78 78),(R Z4394 u112 112),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1407,(R Z5293 u112 112),Z1407,Z1407⟩,⟨(R Z2239 u105 105),(R Z6398 u64 64),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R Z3180 u64 64),Z7533,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z879,(R Z4593 u112 112),Z879,Z879⟩,⟨Z1567,(R Z5567 u112 112),Z1567,Z1567⟩,⟨Z2581,(R Z6706 u64 64),Z2581,Z2581⟩,⟨Z3475,Z7751,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3809,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1119,(R Z4980 u96 96),Z1119,Z1119⟩,⟨Z1871,Z5744,Z1871,Z1871⟩,⟨(R u117 Z2784 117),(R Z6981 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4138 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R Z5175 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2038,Z6078,Z2038,Z2038⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7229,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u16 Z706 16),(R Z4428 u96 96),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1474,(R Z5333 u112 112),Z1474,Z1474⟩,⟨(R u109 Z2336 109),Z6486,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3237,(R Z7622 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z917,(R Z4654 u112 112),Z917,Z917⟩,⟨Z1608,(R (R Z5601 u96 96) u112 112),Z1608,Z1608⟩,⟨Z2646,Z6761,Z2646,Z2646⟩,⟨Z3550,(R Z7783 u110 110),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R Z7822 u64 64),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),Z4683,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1738 u42 42),(R Z5640 u96 96),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2678,(R Z6844 u110 110),Z2678,Z2678⟩⟩,⟨⟨(R u14 Z248 14),Z3875,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1153,(R Z5025 u120 120),Z1153,Z1153⟩,⟨Z1948,(R Z5845 u112 112),Z1948,Z1948⟩,⟨(R u117 Z2845 117),(R Z7031 u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z541,Z4234,Z541,Z541⟩,⟨Z1331,(R Z5235 u96 96),Z1331,Z1331⟩,⟨(R (R u106 (R Z2184 u105 105) 106) u110 110),(R Z6166 u64 64),(R (R u106 (R Z2184 u105 105) 106) u110 110),(R (R u106 (R Z2184 u105 105) 106) u110 110)⟩,⟨(R Z3073 u64 64),(R Z7291 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z750,(R Z4468 u96 96),Z750,Z750⟩,⟨Z1509,(R Z5398 u112 112),Z1509,Z1509⟩,⟨(R u109 Z2438 109),Z6594,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),Z7673,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3694,(R Z7847 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1053 117),Z4910,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1805,Z5662,Z1805,Z1805⟩,⟨(R u53 Z2724 53),(R Z6879 u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z322,Z4052,Z322,Z322⟩,⟨Z1182,(R Z5060 u96 96),Z1182,Z1182⟩,⟨Z1982,Z5954,Z1982,Z1982⟩,⟨(R u57 Z2920 57),(R Z7114 u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4298 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1381 91),Z5259,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2220,Z6350,Z2220,Z2220⟩,⟨Z3098,(R Z7392 u110 110),Z3098,Z3098⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),Z4518,(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5519 u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u16 Z2472 16),Z6662,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3382,Z7721,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3778,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1101,Z4936,Z1101,Z1101⟩,⟨(R u4 Z1837 4),Z5707,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6923,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z4096 u112 112),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5120 u96 96) u112 112),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2018,Z6022,Z2018,Z2018⟩,⟨(R u57 Z2951 57),(R (R Z7169 u64 64) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R Z4408 u120 120),(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨(R u91 Z1422 91),(R Z5297 u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2248,Z6425,Z2248,Z2248⟩,⟨Z3197,Z7554,Z3197,Z3197⟩⟩,⟨⟨Z888,Z4600,Z888,Z888⟩,⟨(R u91 Z1590 91),(R Z5571 u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2601,Z6728,Z2601,Z2601⟩,⟨Z3498,Z7756,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3828,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1124,(R Z4986 u96 96),Z1124,Z1124⟩,⟨(R u117 Z1903 117),Z5750,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2788 117),Z6998,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4164 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1299,Z5186,Z1299,Z1299⟩,⟨Z2050,(R Z6098 u64 64),Z2050,Z2050⟩,⟨(R u57 Z3002 57),(R Z7244 u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u16 Z710 16),(R (R Z4444 u96 96) u112 112),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1485,(R Z5343 u96 96),Z1485,Z1485⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z6509,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3246,Z7637,Z3246,Z3246⟩⟩,⟨⟨(R u91 Z954 91),(R (R Z4658 u112 112) u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u16 Z1614 16),(R Z5606 u96 96),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2659,(R Z6775 u110 110),Z2659,Z2659⟩,⟨Z3581,(R Z7790 u64 64),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,(R (R Z7829 u64 64) u110 110),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),Z4692,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 Z1749 106),(R Z5644 u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2694,Z6850,Z2694,Z2694⟩⟩,⟨⟨Z270,Z3879,Z270,Z270⟩,⟨Z1161,(R (R Z5038 u112 112) u120 120),Z1161,Z1161⟩,⟨Z1962,(R (R Z5849 u112 112) u120 120),Z1962,Z1962⟩,⟨(R Z2857 u120 120),(R Z7049 u110 110),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u4 Z555 4),Z4246,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1338,(R Z5241 u96 96),Z1338,Z1338⟩,⟨Z2189,Z6214,Z2189,Z2189⟩,⟨Z3085,Z7337,Z3085,Z3085⟩⟩,⟨⟨(R Z754 u80 80),(R Z4488 u112 112),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1513,(R Z5402 u112 112),Z1513,Z1513⟩,⟨(R u109 Z2442 109),Z6606,(R u109 Z2442 109),(R u109 Z2442 109)⟩,⟨Z3331,(R Z7677 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3725,(R Z7852 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4917 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1815,(R (R Z5689 u112 112) u120 120),Z1815,Z1815⟩,⟨(R u53 Z2735 53),Z6884,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z329,Z4060,Z329,Z329⟩,⟨Z1191,(R Z5066 u112 112),Z1191,Z1191⟩,⟨Z1995,Z5974,Z1995,Z1995⟩,⟨(R u57 Z2929 57),(R Z7133 u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u14 Z607 14),Z4310,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R u91 Z1387 91),(R Z5264 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2224,Z6366,Z2224,Z2224⟩,⟨Z3102,Z7495,Z3102,Z3102⟩⟩,⟨⟨(R u1 Z814 1),Z4530,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5528 u120 120),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6674 u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3418,(R Z7732 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3786,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1107,(R Z4948 u120 120),Z1107,Z1107⟩,⟨(R u68 Z1853 68),Z5724,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2756 53),Z6947,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4108 u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1242 57),(R Z5126 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2025,Z6046,Z2025,Z2025⟩,⟨(R u121 Z2974 121),Z7178,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z4416,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨(R Z1446 u96 96),(R Z5303 u120 120),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2267,Z6450,Z2267,Z2267⟩,⟨(R (R Z3207 u110 110) u125 125),(R Z7566 u64 64),(R (R Z3207 u110 110) u125 125),(R (R Z3207 u110 110) u125 125)⟩⟩,⟨⟨Z899,Z4612,Z899,Z899⟩,⟨Z1594,(R Z5587 u96 96),Z1594,Z1594⟩,⟨Z2609,Z6739,Z2609,Z2609⟩,⟨Z3530,(R Z7762 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3833,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1128,(R Z4990 u96 96),Z1128,Z1128⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5799 u112 112),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2807 53),(R Z7008 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z464 u42 42),Z4190,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1308,Z5196,Z1308,Z1308⟩,⟨(R Z2078 u112 112),Z6118,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z3026 121),(R Z7256 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u16 Z714 16),(R Z4452 u96 96),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨(R Z1497 u125 125),(R (R Z5348 u96 96) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u14 Z2368 14),(R Z6530 u64 64),(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3257,Z7646,Z3257,Z3257⟩⟩,⟨⟨Z966,(R Z4664 u112 112),Z966,Z966⟩,⟨(R u16 Z1623 16),(R (R Z5621 u96 96) u120 120),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2663,(R Z6805 u64 64),Z2663,Z2663⟩,⟨Z3586,(R Z7796 u64 64),Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3596,Z7806,(R u1 Z8 1)⟩,⟨(R u4 Z980 4),(R Z4669 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1689 65),(R (R Z5633 u96 96) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2669,Z6823,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z213 65),Z3860,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1134,Z5001,Z1134,Z1134⟩,⟨Z1928,(R Z5838 u112 112),Z1928,Z1928⟩,⟨(R u53 Z2818 53),(R Z7021 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z514 u27 27),Z4206,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1317,Z5203,Z1317,Z1317⟩,⟨(R u57 Z2097 57),Z6142,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3037 121),(R Z7277 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z743,(R Z4461 u96 96),Z743,Z743⟩,⟨Z1502,(R Z5356 u112 112),Z1502,Z1502⟩,⟨Z2409,(R Z6554 u110 110),Z2409,Z2409⟩,⟨(R Z3263 u125 125),(R Z7656 u110 110),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R Z7836 u64 64),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),(R Z4718 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1777,(R (R Z5649 u96 96) u120 120),Z1777,Z1777⟩,⟨(R Z2714 u120 120),(R Z6868 u64 64),(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R Z280 u78 78),Z3884,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1172,Z5044,Z1172,Z1172⟩,⟨(R Z1972 u110 110),Z5855,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2883 u64 64),(R Z7064 u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4264 u96 96),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R u91 Z1372 91),Z5247,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2195,Z6246,Z2195,Z2195⟩,⟨Z3091,Z7359,Z3091,Z3091⟩⟩,⟨⟨(R u16 (R u14 Z762 14) 16),(R Z4498 u120 120),(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨Z1518,(R Z5510 u96 96),Z1518,Z1518⟩,⟨Z2447,Z6634,Z2447,Z2447⟩,⟨Z3352,(R Z7687 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3759,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,(R Z4924 u96 96),Z1076,Z1076⟩,⟨(R u4 Z1825 4),(R Z5694 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2741 117),Z6904,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4076,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1203,Z5086,Z1203,Z1203⟩,⟨Z2003,Z5994,Z2003,Z2003⟩,⟨(R u121 Z2938 121),Z7146,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u109 Z641 109),Z4376,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u91 Z1392 91),Z5283,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2236 u105 105),Z6379,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7511 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z859,Z4548,Z859,Z859⟩,⟨Z1561,(R Z5555 u120 120),Z1561,Z1561⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6694 u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3452,(R Z7744 u110 110),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3801,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1116,(R Z4975 u120 120),Z1116,Z1116⟩,⟨(R u68 Z1862 68),(R Z5737 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2761 53),Z6973,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z387,Z4120,Z387,Z387⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5161 u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2030,Z6066,Z2030,Z2030⟩,⟨(R u121 Z2979 121),Z7209,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u16 (R u14 Z668 14) 16),(R Z4425 u96 96),(R u16 (R u14 Z668 14) 16),(R u16 (R u14 Z668 14) 16)⟩,⟨Z1471,Z5311,Z1471,Z1471⟩,⟨(R u106 Z2282 106),Z6471,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3233 u64 64),Z7606,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z913,(R Z4651 u112 112),Z913,Z913⟩,⟨Z1599,(R Z5596 u96 96),Z1599,Z1599⟩,⟨Z2634,Z6754,Z2634,Z2634⟩,⟨Z3545,(R Z7768 u64 64),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,Z7818,(R u1 Z18 1)⟩,⟨(R u4 Z987 4),Z4674,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1712,(R (R Z5637 u96 96) u112 112),Z1712,Z1712⟩,⟨Z2673,Z6839,Z2673,Z2673⟩⟩,⟨⟨Z225,Z3868,Z225,Z225⟩,⟨Z1143,Z5011,Z1143,Z1143⟩,⟨Z1942,(R Z5842 u112 112),Z1942,Z1942⟩,⟨(R u53 Z2822 53),(R Z7026 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4228 u112 112),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1325,(R Z5228 u112 112),Z1325,Z1325⟩,⟨(R u106 Z2178 106),(R Z6154 u110 110),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7286 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z747,(R Z4465 u96 96),Z747,Z747⟩,⟨(R u14 Z1506 14),Z5372,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2419,Z6574,Z2419,Z2419⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7663 u110 110),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3686,(R Z7842 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),Z4730,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1789,(R Z5656 u112 112),Z1789,Z1789⟩,⟨(R Z2718 u120 120),(R Z6873 u64 64),(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨Z303,Z3950,Z303,Z303⟩,⟨Z1179,(R Z5053 u120 120),Z1179,Z1179⟩,⟨(R Z1976 u110 110),Z5866,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2916 57),Z7108,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4286 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1376 91),Z5255,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2207,(R Z6278 u110 110),Z2207,Z2207⟩,⟨Z3095,(R Z7384 u110 110),Z3095,Z3095⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z4506,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1533,(R Z5516 u96 96),Z1533,Z1533⟩,⟨(R u16 Z2463 16),(R Z6650 u64 64),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3359,(R Z7704 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3763,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1093,(R Z4930 u112 112),Z1093,Z1093⟩,⟨(R u4 Z1833 4),Z5699,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2747 117),Z6914,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4093 u112 112),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R Z1229 u96 96),(R Z5115 u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2011,Z6010,Z2011,Z2011⟩,⟨(R u57 Z2947 57),Z7160,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R Z4396 u112 112),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R Z1415 u27 27),(R (R Z5294 u112 112) u120 120),(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨(R Z2241 u105 105),Z6402,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R Z3181 u64 64),Z7540,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z882,(R Z4594 u112 112),Z882,Z882⟩,⟨Z1568,(R (R Z5568 u112 112) u120 120),Z1568,Z1568⟩,⟨Z2582,(R Z6710 u64 64),Z2582,Z2582⟩,⟨Z3488,(R Z7753 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3823,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1120,(R Z4982 u96 96),Z1120,Z1120⟩,⟨(R u53 Z1874 53),Z5746,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2785 117),Z6986,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4140 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R Z5176 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2040,Z6082,Z2040,Z2040⟩,⟨Z2999,Z7235,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z707 16),(R (R Z4441 u96 96) u112 112),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1476,Z5338,Z1476,Z1476⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z6490 u64 64),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,⟨Z3243,(R Z7626 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R Z938 u27 27),(R Z4655 u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u16 Z1609 16),(R Z5603 u96 96),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2647,(R Z6763 u64 64),Z2647,Z2647⟩,⟨Z3563,Z7785,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,Z7824,(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),Z4686,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u106 Z1743 106),(R Z5641 u96 96),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2679,Z6845,Z2679,Z2679⟩⟩,⟨⟨Z251,Z3876,Z251,Z251⟩,⟨Z1157,Z5028,Z1157,Z1157⟩,⟨Z1951,(R Z5846 u112 112),Z1951,Z1951⟩,⟨(R u117 Z2846 117),(R (R Z7033 u64 64) u110 110),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4236,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1334,(R Z5236 u96 96),Z1334,Z1334⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u110 110),Z6190,(R (R u106 (R Z2185 u105 105) 106) u110 110),(R (R u106 (R Z2185 u105 105) 106) u110 110)⟩,⟨(R Z3074 u64 64),(R Z7292 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z751,Z4470,Z751,Z751⟩,⟨(R u14 Z1510 14),(R (R Z5399 u112 112) u120 120),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u109 Z2439 109),(R Z6597 u64 64),(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3317,(R Z7674 u110 110),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3696,(R Z7848 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1056 117),Z4912,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1808,(R Z5673 u112 112),Z1808,Z1808⟩,⟨(R u53 Z2725 53),(R (R Z6880 u64 64) u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z323,Z4054,Z323,Z323⟩,⟨Z1184,Z5061,Z1184,Z1184⟩,⟨Z1984,Z5958,Z1984,Z1984⟩,⟨(R u57 Z2922 57),(R Z7117 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z599,Z4303,Z599,Z599⟩,⟨(R u91 Z1384 91),(R Z5261 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2221,Z6354,Z2221,Z2221⟩,⟨Z3099,(R (R Z7394 u64 64) u110 110),Z3099,Z3099⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z4520,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5520 u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R Z2475 u64 64),Z6666,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3385,(R Z7722 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3780,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1103,(R Z4939 u96 96),Z1103,Z1103⟩,⟨(R u4 Z1838 4),(R Z5718 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2753,Z6929,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z353 4),Z4100,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5121 u96 96),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2021,Z6030,Z2021,Z2021⟩,⟨(R u57 Z2953 57),(R Z7171 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u14 Z657 14),Z4410,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u91 Z1423 91),Z5298,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2249,Z6426,Z2249,Z2249⟩,⟨Z3199,(R Z7556 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z890,Z4604,Z890,Z890⟩,⟨(R u91 Z1591 91),(R Z5583 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2602,Z6732,Z2602,Z2602⟩,⟨Z3505,(R Z7758 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z175,Z3829,Z175,Z175⟩,⟨Z1125,(R (R Z4987 u96 96) u120 120),Z1125,Z1125⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5796 u112 112),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2789 117),(R Z7000 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4166,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1300,(R Z5189 u120 120),Z1300,Z1300⟩,⟨Z2052,Z6102,Z2052,Z2052⟩,⟨(R u57 Z3010 57),(R Z7247 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u16 Z711 16),(R Z4446 u96 96),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1487,(R (R Z5345 u96 96) u112 112),Z1487,Z1487⟩,⟨Z2362,Z6510,Z2362,Z2362⟩,⟨Z3247,(R Z7639 u110 110),Z3247,Z3247⟩⟩,⟨⟨Z956,(R (R Z4659 u112 112) u120 120),Z956,Z956⟩,⟨Z1617,(R Z5607 u96 96),Z1617,Z1617⟩,⟨Z2660,Z6776,Z2660,Z2660⟩,⟨Z3582,(R Z7792 u110 110),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R Z7831 u64 64),(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),Z4702,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u106 Z1755 106),(R Z5645 u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2695,(R Z6852 u110 110),Z2695,Z2695⟩⟩,⟨⟨(R Z275 u78 78),Z3880,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1162,(R Z5039 u112 112),Z1162,Z1162⟩,⟨Z1963,(R Z5850 u112 112),Z1963,Z1963⟩,⟨Z2878,(R Z7052 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),Z4250,(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1339,(R (R Z5243 u96 96) u120 120),Z1339,Z1339⟩,⟨Z2190,(R Z6218 u110 110),Z2190,Z2190⟩,⟨Z3086,Z7340,Z3086,Z3086⟩⟩,⟨⟨(R Z755 u80 80),Z4490,(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u14 Z1514 14),Z5407,(R u14 Z1514 14),(R u14 Z1514 14)⟩,⟨(R u109 Z2443 109),(R Z6614 u110 110),(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3337,Z7679,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3729,Z88,Z88⟩,⟨(R u117 Z1064 117),Z4919,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1816,(R Z5690 u112 112),Z1816,Z1816⟩,⟨(R u53 Z2736 53),Z6895,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z330,Z4066,Z330,Z330⟩,⟨Z1192,Z5067,Z1192,Z1192⟩,⟨Z1998,Z5978,Z1998,Z1998⟩,⟨(R u121 Z2930 121),(R Z7136 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z637,(R Z4369 u96 96),Z637,Z637⟩,⟨(R u91 Z1388 91),Z5266,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2225,Z6370,Z2225,Z2225⟩,⟨Z3103,Z7501,Z3103,Z3103⟩⟩,⟨⟨(R u65 Z840 65),Z4536,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1553,Z5530,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6678,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3422,Z7735,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3787,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1110,Z4950,Z1110,Z1110⟩,⟨(R u68 Z1854 68),(R Z5732 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2757 53),Z6953,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4112,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5134 u120 120),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2026,Z6050,Z2026,Z2026⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7179,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u16 (R u14 Z664 14) 16),Z4420,(R u16 (R u14 Z664 14) 16),(R u16 (R u14 Z664 14) 16)⟩,⟨Z1447,Z5304,Z1447,Z1447⟩,⟨(R Z2268 u42 42),Z6458,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R (R Z3208 u110 110) u125 125),(R Z7577 u64 64),(R (R Z3208 u110 110) u125 125),(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨Z901,Z4616,Z901,Z901⟩,⟨Z1595,(R Z5589 u96 96),Z1595,Z1595⟩,⟨Z2610,Z6742,Z2610,Z2610⟩,⟨Z3531,(R Z7763 u110 110),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3837,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1129,Z4991,Z1129,Z1129⟩,⟨(R u117 Z1913 117),(R Z5800 u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2808 53),Z7009,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u106 Z476 106),Z4192,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1310,Z5197,Z1310,Z1310⟩,⟨(R Z2079 u120 120),Z6122,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3027 121),Z7262,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u16 Z715 16),(R (R Z4454 u96 96) u120 120),(R u16 Z715 16),(R u16 Z715 16)⟩,⟨(R Z1498 u125 125),(R Z5349 u96 96),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2401,Z6538,Z2401,Z2401⟩,⟨(R Z3258 u125 125),(R Z7648 u110 110),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z970,(R Z4665 u112 112),Z970,Z970⟩,⟨(R Z1628 u64 64),(R Z5622 u96 96),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2665,Z6812,Z2665,Z2665⟩,⟨Z3589,Z7797,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3613,(R Z7807 u64 64),(R u1 Z13 1)⟩,⟨(R u4 Z982 4),(R Z4670 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1692 65),(R (R (R Z5634 u96 96) u112 112) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2670,(R Z6825 u110 110),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z214 65),Z3861,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1135,Z5003,Z1135,Z1135⟩,⟨Z1935,(R (R Z5839 u112 112) u120 120),Z1935,Z1935⟩,⟨(R u53 Z2819 53),Z7022,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z515,Z4210,Z515,Z515⟩,⟨Z1319,(R Z5222 u96 96),Z1319,Z1319⟩,⟨(R u57 Z2099 57),Z6145,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7279 u110 110),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z744,(R Z4462 u96 96),Z744,Z744⟩,⟨(R u14 Z1503 14),(R Z5359 u120 120),(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨Z2410,Z6562,Z2410,Z2410⟩,⟨Z3291,Z7657,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,(R Z7837 u110 110),(R u65 Z32 65)⟩,⟨Z1023,(R Z4720 u120 120),Z1023,Z1023⟩,⟨Z1782,(R Z5650 u96 96),Z1782,Z1782⟩,⟨(R Z2715 u120 120),(R Z6870 u110 110),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z281,Z3885,Z281,Z281⟩,⟨Z1176,(R Z5047 u120 120),Z1176,Z1176⟩,⟨Z1973,Z5856,Z1973,Z1973⟩,⟨(R Z2884 u64 64),(R Z7067 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4270,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1373 91),(R Z5251 u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2196,Z6250,Z2196,Z2196⟩,⟨Z3092,(R Z7361 u64 64),Z3092,Z3092⟩⟩,⟨⟨(R u16 Z765 16),(R Z4500 u120 120),(R u16 Z765 16),(R u16 Z765 16)⟩,⟨(R u14 Z1519 14),(R Z5512 u96 96),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R Z2452 u112 112),(R Z6638 u110 110),(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3353,Z7691,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3760,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1087,Z4925,Z1087,Z1087⟩,⟨(R u4 Z1827 4),Z5695,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2742 117),Z6905,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z4078,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1206,(R Z5102 u96 96),Z1206,Z1206⟩,⟨Z2005,Z5998,Z2005,Z2005⟩,⟨(R u121 Z2943 121),Z7152,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u109 Z644 109),Z4380,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u91 Z1393 91),Z5284,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2237 u105 105),(R Z6386 u110 110),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3158,(R Z7518 u110 110),Z3158,Z3158⟩⟩,⟨⟨Z864,Z4550,Z864,Z864⟩,⟨Z1562,Z5557,Z1562,Z1562⟩,⟨Z2560,(R (R Z6698 u64 64) u110 110),Z2560,Z2560⟩,⟨Z3470,(R Z7747 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3803,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1117,Z4977,Z1117,Z1117⟩,⟨(R u68 Z1863 68),Z5740,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2762 53),Z6976,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4122,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5172 u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2032,Z6074,Z2032,Z2032⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7226 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u14 Z677 14),(R Z4426 u96 96),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1472,Z5312,Z1472,Z1472⟩,⟨(R u106 Z2284 106),Z6474,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3234 u64 64),(R Z7617 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z914,(R Z4652 u112 112),Z914,Z914⟩,⟨(R Z1603 u96 96),(R Z5597 u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2635,Z6758,Z2635,Z2635⟩,⟨Z3546,(R Z7781 u64 64),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R Z7819 u110 110),(R u65 Z20 65)⟩,⟨(R u4 Z989 4),Z4676,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1734 u42 42),(R Z5638 u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2675,Z6841,Z2675,Z2675⟩⟩,⟨⟨Z228,Z3873,Z228,Z228⟩,⟨Z1146,(R Z5022 u112 112),Z1146,Z1146⟩,⟨Z1945,(R (R Z5843 u112 112) u120 120),Z1945,Z1945⟩,⟨(R u117 Z2843 117),Z7028,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u91 Z535 91),Z4230,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1326,Z5229,Z1326,Z1326⟩,⟨(R u106 Z2182 106),Z6158,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3052,(R (R Z7289 u64 64) u110 110),Z3052,Z3052⟩⟩,⟨⟨Z748,(R Z4466 u96 96),Z748,Z748⟩,⟨Z1507,(R Z5383 u112 112),Z1507,Z1507⟩,⟨Z2420,Z6577,Z2420,Z2420⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7666 u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3690,(R Z7843 u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1041 53),Z4904,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1802,Z5657,Z1802,Z1802⟩,⟨(R u53 Z2721 53),(R Z6877 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z304,Z3954,Z304,Z304⟩,⟨Z1180,Z5055,Z1180,Z1180⟩,⟨Z1977,Z5867,Z1977,Z1977⟩,⟨(R u57 Z2917 57),Z7109,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4288 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1377 91),Z5256,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2210,Z6286,Z2210,Z2210⟩,⟨Z3096,Z7385,Z3096,Z3096⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z4508,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1535,(R (R Z5517 u96 96) u120 120),Z1535,Z1535⟩,⟨(R u16 Z2467 16),Z6654,(R u16 Z2467 16),(R u16 Z2467 16)⟩,⟨Z3373,Z7706,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3775,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1098,Z4931,Z1098,Z1098⟩,⟨(R u4 Z1834 4),Z5701,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2748 117),(R Z6916 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4094 u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5116 u96 96),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2012,(R Z6014 u110 110),Z2012,Z2012⟩,⟨(R u57 Z2948 57),(R Z7162 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z4400,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R Z1419 u27 27),(R Z5295 u112 112),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨Z2242,Z6418,Z2242,Z2242⟩,⟨(R Z3182 u64 64),Z7546,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z885,(R Z4595 u112 112),Z885,Z885⟩,⟨Z1569,(R Z5569 u112 112),Z1569,Z1569⟩,⟨Z2585,Z6721,Z2585,Z2585⟩,⟨Z3489,Z7754,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3826,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1122,(R (R Z4984 u96 96) u112 112),Z1122,Z1122⟩,⟨(R u53 Z1887 53),(R Z5748 u120 120),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2786 117),(R Z6991 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4146,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,(R Z5177 u112 112),Z1288,Z1288⟩,⟨Z2044,(R Z6086 u110 110),Z2044,Z2044⟩,⟨(R u57 Z3000 57),(R Z7237 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u16 Z708 16),(R (R Z4442 u96 96) u112 112),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨Z1479,(R Z5340 u96 96),Z1479,Z1479⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z6494,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,⟨Z3244,(R Z7632 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R Z941 u27 27),(R Z4656 u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1611,(R (R Z5604 u96 96) u120 120),Z1611,Z1611⟩,⟨Z2649,Z6769,Z2649,Z2649⟩,⟨Z3566,(R Z7786 u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R Z7826 u64 64),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),Z4688,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1744,(R Z5642 u96 96),Z1744,Z1744⟩,⟨Z2681,Z6846,Z2681,Z2681⟩⟩,⟨⟨Z257,Z3877,Z257,Z257⟩,⟨Z1158,(R Z5036 u112 112),Z1158,Z1158⟩,⟨Z1954,(R (R Z5847 u112 112) u120 120),Z1954,Z1954⟩,⟨(R u117 Z2847 117),(R Z7035 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4238 u120 120),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1336,(R Z5238 u96 96),Z1336,Z1336⟩,⟨(R u106 (R Z2186 u105 105) 106),Z6206,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R Z3075 u64 64),(R Z7331 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z752 u80 80),Z4472,(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1511,(R Z5400 u112 112),Z1511,Z1511⟩,⟨(R u109 Z2440 109),(R Z6598 u64 64),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3319,Z7675,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3719,(R (R Z7850 u64 64) u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1058 117),(R Z4914 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1813,(R Z5687 u112 112),Z1813,Z1813⟩,⟨(R u53 Z2729 53),(R Z6882 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z327,Z4056,Z327,Z327⟩,⟨Z1186,Z5062,Z1186,Z1186⟩,⟨Z1986,Z5962,Z1986,Z1986⟩,⟨(R u57 Z2926 57),Z7123,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u14 Z602 14),Z4306,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u91 Z1385 91),Z5262,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2222,Z6358,Z2222,Z2222⟩,⟨Z3100,(R Z7396 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u16 Z783 16),(R Z4526 u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5521,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2507,(R Z6669 u64 64),Z2507,Z2507⟩,⟨Z3388,(R Z7728 u110 110),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3783,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1104,Z4940,Z1104,Z1104⟩,⟨(R u68 Z1848 68),(R Z5721 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2754 53),Z6930,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4104,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5122 u96 96),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2023,Z6034,Z2023,Z2023⟩,⟨(R u57 Z2955 57),(R Z7172 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u14 Z659 14),Z4412,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u91 Z1424 91),(R Z5299 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2264 u42 42),(R Z6434 u110 110),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R Z3205 u110 110) u125 125),(R Z7560 u64 64),(R (R Z3205 u110 110) u125 125),(R (R Z3205 u110 110) u125 125)⟩⟩,⟨⟨Z895,(R Z4606 u120 120),Z895,Z895⟩,⟨(R u91 Z1592 91),Z5584,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2607,Z6736,Z2607,Z2607⟩,⟨Z3527,(R Z7759 u110 110),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3830,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1126,(R Z4988 u96 96),Z1126,Z1126⟩,⟨(R u117 Z1907 117),(R Z5797 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2805 u120 120),Z7003,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R Z436 u105 105),(R Z4174 u120 120),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1302,Z5194,Z1302,Z1302⟩,⟨Z2056,Z6106,Z2056,Z2056⟩,⟨(R u57 Z3011 57),Z7248,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u16 Z712 16),(R Z4448 u96 96),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨(R Z1495 u125 125),(R Z5346 u96 96),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u14 Z2363 14),(R Z6518 u110 110),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3254,(R Z7642 u64 64),Z3254,Z3254⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z4660 u112 112) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u16 Z1618 16),(R (R Z5618 u96 96) u112 112),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2661,(R Z6778 u64 64),Z2661,Z2661⟩,⟨Z3583,(R (R Z7793 u64 64) u110 110),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3649,(R Z7832 u64 64),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),Z4704,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1761,(R Z5646 u96 96),Z1761,Z1761⟩,⟨Z2706,(R Z6855 u64 64),Z2706,Z2706⟩⟩,⟨⟨(R Z276 u78 78),Z3881,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1163,(R Z5040 u112 112),Z1163,Z1163⟩,⟨Z1966,(R Z5851 u112 112),Z1966,Z1966⟩,⟨(R Z2880 u64 64),Z7056,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4260,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1368 91),(R Z5244 u96 96),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2191,Z6222,Z2191,Z2191⟩,⟨Z3087,(R Z7342 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R Z756 u80 80),Z4492,(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1515,Z5411,Z1515,Z1515⟩,⟨Z2444,Z6622,Z2444,Z2444⟩,⟨Z3339,(R Z7681 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3732,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1065 117),Z4920,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1817,(R Z5691 u112 112),Z1817,Z1817⟩,⟨(R u117 Z2737 117),Z6898,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z332,Z4068,Z332,Z332⟩,⟨Z1197,Z5072,Z1197,Z1197⟩,⟨Z2000,Z5982,Z2000,Z2000⟩,⟨(R u121 Z2932 121),Z7139,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u109 Z638 109),(R Z4370 u96 96),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u91 Z1389 91),Z5267,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2232,Z6374,Z2232,Z2232⟩,⟨Z3104,Z7502,Z3104,Z3104⟩⟩,⟨⟨(R u65 Z843 65),(R Z4538 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1555,(R Z5535 u112 112),Z1555,Z1555⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6682,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3425,(R Z7737 u110 110),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3789,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1113,(R Z4966 u96 96),Z1113,Z1113⟩,⟨(R u68 Z1857 68),(R (R Z5734 u112 112) u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2758 53),(R Z6958 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4114,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1268 121),Z5137,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2027,Z6054,Z2027,Z2027⟩,⟨(R u121 Z2976 121),Z7182,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R Z4421 u96 96),(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1450,Z5305,Z1450,Z1450⟩,⟨(R u106 Z2270 106),Z6466,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3209 u110 110) u125 125),(R Z7593 u110 110),(R (R Z3209 u110 110) u125 125),(R (R Z3209 u110 110) u125 125)⟩⟩,⟨⟨Z903,Z4618,Z903,Z903⟩,⟨(R u91 Z1596 91),(R (R Z5591 u96 96) u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2611,(R Z6744 u110 110),Z2611,Z2611⟩,⟨Z3534,(R Z7764 u110 110),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3854,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1130,(R Z4995 u112 112),Z1130,Z1130⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5801 u112 112),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2809 53),Z7010,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u106 Z482 106),Z4200,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1311,Z5199,Z1311,Z1311⟩,⟨(R (R Z2080 u112 112) u120 120),Z6126,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u121 Z3028 121),(R Z7264 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z716,(R (R Z4456 u96 96) u120 120),Z716,Z716⟩,⟨(R Z1499 u125 125),(R Z5350 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2406,Z6542,Z2406,Z2406⟩,⟨(R Z3259 u125 125),Z7649,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4666 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1659,(R Z5623 u96 96),Z1659,Z1659⟩,⟨Z2666,Z6819,Z2666,Z2666⟩,⟨Z3591,Z7800,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30702 ok30702)
