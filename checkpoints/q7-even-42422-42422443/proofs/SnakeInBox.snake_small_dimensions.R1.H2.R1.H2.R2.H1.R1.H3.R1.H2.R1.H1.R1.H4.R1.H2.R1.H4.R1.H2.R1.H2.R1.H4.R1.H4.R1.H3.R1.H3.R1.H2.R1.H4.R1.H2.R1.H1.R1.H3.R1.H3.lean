import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s33865 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408255) (lf 8117504229121800667168) (lf 90117)) (node (lf 125906229469349) (lf 8043744285419708792884) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821732469624815622) (lf 1044959918455324698) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909355) (lf 8191183109130111352846) (lf 909355) (lf 909355))) (node (node (lf 1646745) (lf 12483354682) (lf 8560289140584953397286) (lf 1646745)) (node (lf 33538393350157) (lf 126456320278586) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306155323533) (lf 1022438074040942648) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023651) (lf 855765297222090772) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 95669054717996) (lf 999913472794427452) (lf 10403094675)) (node (lf 11879686313) (lf 981902372954128470) (lf 11879686313) (lf 11879686313)) (node (lf 135804250415303) (lf 8190993956846249820172) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227913) (lf 828744798835245078) (lf 3227913) (lf 3227913))) (node (node (lf 14832328853) (lf 95665833558062) (lf 14832328853) (lf 14832328853)) (node (lf 105015911211163) (lf 1022424877082640398) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690051105) (lf 5903624714399380570126) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195205) (lf 8117423161029972967450) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335431) (lf 1035922479140667399) (lf 8117360116132747804708) (lf 1335431)) (node (lf 127005338443943) (lf 98964503134260) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973286981) (lf 1022438072430329888) (lf 5973286981) (lf 5973286981)) (node (lf 2056363) (lf 8117504219226196017166) (lf 2056363) (lf 2056363))) (node (node (lf 13624369291) (lf 1089632) (lf 8117450194722365145136) (lf 13624369291)) (node (lf 1062944631225090188) (lf 1026922978078392378) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845521) (lf 127558583386172) (lf 16040845521) (lf 16040845521)) (node (lf 16443547829) (lf 8560289130689348747284) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147957909) (lf 94564442882092) (lf 8560280146579838173246) (lf 12147957909)) (node (lf 33538930286613) (lf 1026940570130219098) (lf 33538930286613) (lf 33538930286613)) (node (lf 1549287205854838808) (lf 7010456379322219577356) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3162391) (lf 7969849206241004863510) (lf 3162391) (lf 3162391))) (node (node (lf 4228128791) (lf 126455514972206) (lf 4228128791) (lf 4228128791)) (node (lf 4228341807) (lf 1022421578950361108) (lf 4228341807) (lf 4228341807)) (node (lf 1859779) (lf 7674521152677973508110) (lf 1859779) (lf 1859779)) (node (lf 3227993) (lf 7674584212968361459744) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1613957) (lf 95666438127662) (lf 8191210142822503530532) (lf 1613957)) (node (lf 7046832169) (lf 786486) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 1044959919126413348) (lf 1663051) (lf 1663051)) (node (lf 130307430383788) (lf 8191048004439824875540) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 3154255887) (lf 1106046) (lf 7674701319752812838968) (lf 3154255887)) (node (lf 105015240155279) (lf 112158508318796) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192781) (lf 1022431477910601798) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007225) (lf 720658407778156566) (lf 2007225) (lf 2007225))) (node (node (lf 5972893717) (lf 117659287601196) (lf 8191345275000580702288) (lf 5972893717)) (node (lf 1098979476296204436) (lf 126452293927014) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 121510733439131) (lf 7969732107153134878732) (lf 121510733439131) (lf 121510733439131)) (node (lf 3260711) (lf 8560280124589605617686) (lf 3260711) (lf 3260711))) (node (node (lf 10551960982613844508686) (lf 95665968250926) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 1515697) (lf 1022413882503069718) (lf 1515697) (lf 1515697)) (node (lf 9003056068993060733092) (lf 6493974567954688507918) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424613) (lf 8117360113933724549152) (lf 3424613) (lf 3424613)))) (node (node (node (lf 335889) (lf 98964973010996) (lf 8191183122324250886182) (lf 335889)) (node (lf 3020251147) (lf 125352647884854) (lf 3020251147) (lf 3020251147)) (node (lf 44535388872717) (lf 1022424879364341808) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510795824) (lf 8117306064141126238228) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9731956877) (lf 126450683084807) (lf 8560280143281303289912) (lf 9731956877)) (node (lf 62125695688749) (lf 14630748250) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569875) (lf 1044959922616074328) (lf 14698569875) (lf 14698569875)) (node (lf 14020088513050675347516) (lf 747680005542428694) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6107127827) (lf 1035922480617537580) (lf 6107127827) (lf 6107127827)) (node (lf 12416622761) (lf 1022431474018287628) (lf 12416622761) (lf 12416622761)) (node (lf 14832845004) (lf 1044912086343712780) (lf 14832845004) (lf 14832845004)) (node (lf 3211577) (lf 6789194537325686030362) (lf 3211577) (lf 3211577))) (node (node (lf 12013887651) (lf 112162266251316) (lf 12013887651) (lf 12013887651)) (node (lf 97926681079912863791333380) (lf 1022405086678351898) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273498697) (lf 7010510423617259749390) (lf 57731273498697) (lf 57731273498697)) (node (lf 3482023) (lf 7231979448788838760480) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548871) (lf 3539327) (lf 8191327234213792120864) (lf 548871)) (node (lf 8412526037914533249156) (lf 981883681256456244) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503794375) (lf 1022418281220735008) (lf 15503794375) (lf 15503794375)) (node (lf 1958125) (lf 972855590743670798) (lf 1958125) (lf 1958125))) (node (node (lf 1006739467) (lf 102262903357447) (lf 8117396151526836600880) (lf 1006739467)) (node (lf 90673421238057828838834188) (lf 8043744288718243676218) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306960629901) (lf 1044959920468590648) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056403) (lf 1044916484390223892) (lf 2056403) (lf 2056403))) (node (node (lf 12013723795) (lf 810742494550982700) (lf 999920069864292412) (lf 12013723795)) (node (lf 3691421747) (lf 1026938369496318038) (lf 3691421747) (lf 3691421747)) (node (lf 122609976533143) (lf 5903633720499123699724) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195149) (lf 8117396137233185439766) (lf 3195149) (lf 3195149))) (node (node (lf 14832377997) (lf 837765195719196718) (lf 14832377997) (lf 14832377997)) (node (lf 1126004372998013082) (lf 1022438071222370318) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332555800657) (lf 8191020979543525720078) (lf 53332555800657) (lf 53332555800657)) (node (lf 3342661) (lf 8560172040397571784730) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597579) (lf 94566456066055) (lf 7674674287159932289060) (lf 1597579)) (node (lf 1035920284480454790) (lf 981886979388424246) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047159881) (lf 1044959918857977888) (lf 7047159881) (lf 7047159881)) (node (lf 7584194661) (lf 8560289127390813863950) (lf 7584194661) (lf 7584194661))) (node (node (lf 9887652990688889487364) (lf 15301927012) (lf 8117504237917893689392) (lf 9887652990688889487364)) (node (lf 34637904994343) (lf 117661435084876) (lf 34637904994343) (lf 34637904994343)) (node (lf 14966939791) (lf 1022435875420307518) (lf 14966939791) (lf 14966939791)) (node (lf 8523800631) (lf 693636810013884438) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517546404981246148614) (lf 7527109346167288709164) (lf 7969930296323065118788) (lf 84023517546404981246148614)) (node (lf 93091568025196665124454420) (lf 119855224160346) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564384921) (lf 6493974566855176880140) (lf 14564384921) (lf 14564384921)) (node (lf 3490079) (lf 7674728322658879438870) (lf 3490079) (lf 3490079))) (node (node (lf 6375858209) (lf 963865984212058158) (lf 6375858209) (lf 6375858209)) (node (lf 69823216672815) (lf 1130517865612050452) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598678076773038304280644) (lf 8559964868217642598414) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359067) (lf 6789149504627947126816) (lf 3359067) (lf 3359067)))) (node (node (node (lf 319495) (lf 98965106638900) (lf 8191327236412815376420) (lf 319495)) (node (lf 12416524455) (lf 1015862) (lf 12416524455) (lf 12416524455)) (node (lf 12175256454401242972170) (lf 1022421580158320678) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 7584210991) (lf 720657308266528788) (lf 7584210991) (lf 7584210991))) (node (node (lf 783705509597364358) (lf 117656200593413) (lf 8560145035292481929272) (lf 783705509597364358)) (node (lf 96218744414351) (lf 112158508449868) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396644407632368042000) (lf 1044959921408114758) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 15638143161) (lf 7674566193072293806102) (lf 15638143161) (lf 15638143161))) (node (node (lf 10268893333) (lf 11543642156) (lf 8560289168072744091736) (lf 10268893333)) (node (lf 31339772698647) (lf 1022399588180606988) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610245001371) (lf 8117315066942334484492) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457325) (lf 720660606801412122) (lf 3457325) (lf 3457325))) (node (node (lf 6509830169) (lf 98962489393204) (lf 6509830169) (lf 6509830169)) (node (lf 1597507) (lf 855766399216762902) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 7231844330904412749838) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408231) (lf 7010591498306157215776) (lf 3408231) (lf 3408231)))) (node (node (node (lf 598057) (lf 102258474139655) (lf 972868784883204134) (lf 598057)) (node (lf 12550774955) (lf 8456634422) (lf 12550774955) (lf 12550774955)) (node (lf 100344237589254090412032012) (lf 1022435874480783408) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 958547) (lf 8191102047635353419796) (lf 958547) (lf 958547))) (node (node (lf 11879456909) (lf 9060712544) (lf 936853181466918972) (lf 11879456909)) (node (lf 62125695672337) (lf 917600) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106488855) (lf 1130531064583618652) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544902529118) (lf 7969741119849947774998) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12550627475) (lf 6862999539014284247086) (lf 12550627475) (lf 12550627475)) (node (lf 12416622745) (lf 1022439170599796748) (lf 12416622745) (lf 12416622745)) (node (lf 6510338139) (lf 7674728317161321299980) (lf 6510338139) (lf 6510338139)) (node (lf 3326265) (lf 8117360110635189665818) (lf 3326265) (lf 3326265))) (node (node (lf 55528894341157) (lf 8486421107193269551156) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571876035) (lf 1022413882771505178) (lf 125907571876035) (lf 125907571876035)) (node (lf 13282128667113555558440) (lf 792711603769704462) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3449251) (lf 8117423164328507850784) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286739) (lf 837764097616855084) (lf 8560289137286418513952) (lf 286739)) (node (lf 56628540153895) (lf 98964368785460) (lf 56628540153895) (lf 56628540153895)) (node (lf 15503909063) (lf 1022421579755667488) (lf 15503909063) (lf 15503909063)) (node (lf 1941675) (lf 7674701296663068655630) (lf 1941675) (lf 1941675))) (node (node (lf 9597722763) (lf 13691297868) (lf 936845484885508144) (lf 9597722763)) (node (lf 97318390243469) (lf 963872583295090746) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 124807857881148) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1728691) (lf 8191246162823429537812) (lf 1728691) (lf 1728691))) (node (node (lf 7748434236364146507923) (lf 7896017206044386557996) (lf 8191237178713918963774) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 8486529212276024311894) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061571222) (lf 7231799293808627335180) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326221) (lf 882787994900594710) (lf 3326221) (lf 3326221))) (node (node (lf 120957017735308) (lf 8043699246124900122670) (lf 120957017735308) (lf 120957017735308)) (node (lf 68723570860085) (lf 1022399588717477908) (lf 68723570860085) (lf 68723570860085)) (node (lf 12986944728738600517712) (lf 6051207674188580175886) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3342663) (lf 8191327230915257237530) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7158066364012550996100) (lf 837765197128482862) (lf 882795691481989156) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 102263037575222) (lf 2751782949) (lf 2751782949)) (node (lf 15638012103) (lf 124805576097828) (lf 15638012103) (lf 15638012103)) (node (lf 8389501029) (lf 6789077440436839301140) (lf 8389501029) (lf 8389501029))) (node (node (lf 9887797121270329483268) (lf 1106032) (lf 8191327243009885143088) (lf 9887797121270329483268)) (node (lf 91277957943850287122169894) (lf 126457528238156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040845455) (lf 1130525565012131902) (lf 16040845455) (lf 16040845455)) (node (lf 2023655) (lf 7674539171474529533974) (lf 2023655) (lf 2023655))) (node (node (lf 117657878806662) (lf 837764096207568940) (lf 8560262135479863541828) (lf 117657878806662)) (node (lf 101716973625493) (lf 8322416736) (lf 101716973625493) (lf 101716973625493)) (node (lf 51133398212635) (lf 7674566187574735667212) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178789) (lf 8117459187627968741398) (lf 3178789) (lf 3178789))) (node (node (lf 4228079631) (lf 981880384734838830) (lf 4228079631) (lf 4228079631)) (node (lf 12819316910) (lf 1130525562193559572) (lf 12819316910) (lf 12819316910)) (node (lf 130307766132933) (lf 7010456380421731205134) (lf 130307766132933) (lf 130307766132933)) (node (lf 3318163) (lf 8191102054232423186464) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1368199) (lf 98962489376775) (lf 7969786164642314584102) (lf 1368199)) (node (lf 15637749925) (lf 117656200593462) (lf 15637749925) (lf 15637749925)) (node (lf 13758980235) (lf 1022435873809694758) (lf 13758980235) (lf 13758980235)) (node (lf 1958119) (lf 8117288049742616723476) (lf 1958119) (lf 1958119))) (node (node (lf 3288473615) (lf 119855089664005) (lf 8191246182614638837816) (lf 3288473615)) (node (lf 131404458745999) (lf 125358687682646) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432081) (lf 1130524466708447312) (lf 14027432081) (lf 14027432081)) (node (lf 1007707) (lf 8560009908611962896406) (lf 1007707) (lf 1007707))) (node (node (lf 10805780629) (lf 963864884700430380) (lf 10805780629) (lf 10805780629)) (node (lf 93696104730988573316399126) (lf 1022408384273760268) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224362949183415074970) (lf 7231916387398939181068) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244337) (lf 7674566195271317061658) (lf 3244337) (lf 3244337))) (node (node (lf 1319057) (lf 98964502659124) (lf 1319057) (lf 1319057)) (node (lf 13356277955) (lf 1022431474689376278) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 8191075022739054264334) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342697) (lf 8191183119025716002848) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1384583) (lf 126452897726518) (lf 7969849215037097885734) (lf 1384583)) (node (lf 11745452171) (lf 918836585008037946) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082829) (lf 1130525564072607792) (lf 114912724082829) (lf 114912724082829)) (node (lf 679987) (lf 7231916391796985692180) (lf 679987) (lf 679987))) (node (node (lf 14027202705) (lf 125353386279012) (lf 1044939574134423612) (lf 14027202705)) (node (lf 11216124826914795126800) (lf 15301836900) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511432038939215052822) (lf 5903597691702104670220) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 115457101795695841518534718) (lf 792716001816215574) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14698373275) (lf 810743598760230958) (lf 14698373275) (lf 14698373275)) (node (lf 34638710399019) (lf 1022399588314824718) (lf 34638710399019) (lf 34638710399019)) (node (lf 69825364451415) (lf 7969930265536739541004) (lf 69825364451415) (lf 69825364451415)) (node (lf 3506491) (lf 8191183115727181119514) (lf 3506491) (lf 3506491))) (node (node (lf 88255274414894044227608580) (lf 117659824472116) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8412634141899923931268) (lf 1022424877887946778) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257833) (lf 8117360104038119899150) (lf 15638257833) (lf 15638257833)) (node (lf 3391869) (lf 8117450185926272122912) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138821) (lf 11543830572) (lf 6789194542823244169252) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 1026919679543509044) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416071) (lf 1022431475360464928) (lf 5436416071) (lf 5436416071)) (node (lf 1958059) (lf 8560145012202737745934) (lf 1958059) (lf 1958059))) (node (node (lf 10403045515) (lf 112157702848519) (lf 8117423173124600873008) (lf 10403045515)) (node (lf 792728653582860428) (lf 1026922976333529146) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027415695) (lf 124809334456380) (lf 14027415695) (lf 14027415695)) (node (lf 8389566517) (lf 8560226080294565445652) (lf 8389566517) (lf 8389566517))) (node (node (lf 10182836929063844724740) (lf 810742498443296812) (lf 8191291221909447508030) (lf 10182836929063844724740)) (node (lf 12550824083) (lf 117656200904790) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 8191029985643268849676) (lf 1777753) (lf 1777753)) (node (lf 3227925) (lf 990874387568099350) (lf 3227925) (lf 3227925))) (node (node (lf 2214813711) (lf 117659421818926) (lf 2214813711) (lf 2214813711)) (node (lf 1564735) (lf 1022413882368851988) (lf 1564735) (lf 1564735)) (node (lf 827491) (lf 675618013457858574) (lf 827491) (lf 827491)) (node (lf 3244369) (lf 6493992592248802672672) (lf 3244369) (lf 3244369)))) (node (node (node (lf 565253) (lf 11678048302) (lf 999889283538452516) (lf 565253)) (node (lf 3288670245) (lf 112158508154934) (lf 3288670245) (lf 3288670245)) (node (lf 14564335817) (lf 1022431475628900388) (lf 14564335817) (lf 14564335817)) (node (lf 8389500973) (lf 7969669061156398088212) (lf 8389500973) (lf 8389500973))) (node (node (lf 13758505101) (lf 1106044) (lf 936849882932019256) (lf 13758505101)) (node (lf 97318524510351) (lf 963882478899740748) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071978771065159822) (lf 1022435875822960708) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2023641) (lf 8559982887014198624278) (lf 2023641) (lf 2023641))) (node (node (lf 3825410071) (lf 918828888426643500) (lf 8191345269503022563398) (lf 3825410071)) (node (lf 1098979476296319140) (lf 1035953267077333092) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 104576584825607806998102042) (lf 8560009903114404757516) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3309861) (lf 8191291199919214952470) (lf 3309861) (lf 3309861))) (node (node (lf 6375530511) (lf 1026916381008625710) (lf 6375530511) (lf 6375530511)) (node (lf 12819243169) (lf 1022405086409916438) (lf 12819243169) (lf 12819243169)) (node (lf 134705543946405) (lf 7969687072256372719630) (lf 134705543946405) (lf 134705543946405)) (node (lf 3490145) (lf 7010555469509138186272) (lf 3490145) (lf 3490145)))) (node (node (node (lf 204807) (lf 1035926877187244039) (lf 828753594928267302) (lf 204807)) (node (lf 8560118009301034123428) (lf 125351037239350) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698504387) (lf 1044959919260631078) (lf 14698504387) (lf 14698504387)) (node (lf 62129856913457) (lf 738671706776043540) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5435957261) (lf 119855223881735) (lf 8560226100085774745656) (lf 5435957261)) (node (lf 8781505959783715651726) (lf 14630518874) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698602707) (lf 1022438076188426328) (lf 14698602707) (lf 14698602707)) (node (lf 68727329366109) (lf 7010501420816051503126) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14563942553) (lf 981879285223211052) (lf 14563942553) (lf 14563942553)) (node (lf 1405154423445291032) (lf 1022421578413490188) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 68725987057755) (lf 8191147079233580695564) (lf 68725987057755) (lf 68725987057755)) (node (lf 3473717) (lf 6493992588950267789338) (lf 3473717) (lf 3473717))) (node (node (lf 11476967587) (lf 8043618184630142189620) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 1130524462816133142) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076843046387410583718) (lf 7969732108252646506510) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375473) (lf 972865486348320800) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1253521) (lf 9060728886) (lf 8191246172719034187814) (lf 1253521)) (node (lf 1417261) (lf 117660227125306) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 1022424879901212728) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007267) (lf 7010591491709087449108) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 126452897923174) (lf 936857579513495612) (lf 1812111379)) (node (lf 11879702701) (lf 15436071014) (lf 11879702701) (lf 11879702701)) (node (lf 119311441748119) (lf 639588116927201292) (lf 119311441748119) (lf 119311441748119)) (node (lf 3514795) (lf 7969786155846221561878) (lf 3514795) (lf 3514795))) (node (node (lf 10805797013) (lf 11677384750) (lf 10805797013) (lf 10805797013)) (node (lf 94905178124558541550600218) (lf 1022408384407977998) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14967070935) (lf 8191327223218675843084) (lf 14967070935) (lf 14967070935)) (node (lf 3309885) (lf 990876586591354906) (lf 3309885) (lf 3309885))) (node (node (lf 125905692565667) (lf 126455917625396) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 1022435873004388378) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 7010591488410552565774) (lf 909421) (lf 909421)) (node (lf 3506557) (lf 8117459193125526880288) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 90119) (lf 3441023) (lf 8191291205416773091360) (lf 90119)) (node (lf 125906229502117) (lf 963869282746941492) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504451858438) (lf 1022407286104293408) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 811083) (lf 8560117990604973473806) (lf 811083) (lf 811083))) (node (node (lf 1646761) (lf 981886979388424199) (lf 828759092486406192) (lf 1646761)) (node (lf 33538124849165) (lf 12483166266) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306960629957) (lf 1130524465097834552) (lf 130306960629957) (lf 130306960629957)) (node (lf 2023635) (lf 936830091722719252) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 783720899605282860) (lf 1044949469739221052) (lf 12013707411)) (node (lf 11879686289) (lf 8412697199984778100822) (lf 11879686289) (lf 11879686289)) (node (lf 119311441649815) (lf 6051198665889813790732) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260681) (lf 7010591492808599076886) (lf 3260681) (lf 3260681))) (node (node (lf 14832328845) (lf 95665967775790) (lf 14832328845) (lf 14832328845)) (node (lf 102816351084699) (lf 1022425976594284558) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690018385) (lf 666610814203101198) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227973) (lf 8191210137324945391642) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597575) (lf 94565516541959) (lf 8191147092427720228900) (lf 1597575)) (node (lf 127005338427555) (lf 98964503232564) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047028805) (lf 1130524463487221792) (lf 7047028805) (lf 7047028805)) (node (lf 1663147) (lf 8191291195521168441358) (lf 1663147) (lf 1663147))) (node (node (lf 7453250302387237781643) (lf 786439) (lf 8560172052492199690288) (lf 7453250302387237781643)) (node (lf 1062946280693858444) (lf 102262903799866) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966988943) (lf 1022424880303865918) (lf 14966988943) (lf 14966988943)) (node (lf 2023543) (lf 5903651740395191353366) (lf 2023543) (lf 2023543))) (node (node (lf 810731505810817156) (lf 1035922479140749356) (lf 8560289153779092930622) (lf 810731505810817156)) (node (lf 31339638464533) (lf 1026940570264436826) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691792317210438467608) (lf 8117261023746805940236) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3211543) (lf 8117423158830949711894) (lf 3211543) (lf 3211543))) (node (node (lf 6375612439) (lf 11677859886) (lf 6375612439) (lf 6375612439)) (node (lf 69823216705583) (lf 1022424877485293588) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859747) (lf 7969669057857863204878) (lf 1859747) (lf 1859747)) (node (lf 3277145) (lf 8117306070738196004896) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1105927) (lf 95665967710215) (lf 8191246171619522560036) (lf 1105927)) (node (lf 7046897705) (lf 15301640246) (lf 7046897705) (lf 7046897705)) (node (lf 6107537483) (lf 1022413883576811558) (lf 6107537483) (lf 6107537483)) (node (lf 1957999) (lf 6051252713483388846100) (lf 1957999) (lf 1957999))) (node (node (lf 9961448974183116652550) (lf 981902375571374166) (lf 7969849224932702535736) (lf 9961448974183116652550)) (node (lf 131404458762415) (lf 112158642536524) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843418129) (lf 1022435875957178438) (lf 62127843418129) (lf 62127843418129)) (node (lf 1908953) (lf 7010483406417541988374) (lf 1908953) (lf 1908953))) (node (node (lf 3825475609) (lf 119858310889516) (lf 8560280156475442823248) (lf 3825475609)) (node (lf 31339772796967) (lf 8456732784) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733373595) (lf 8191093036038052151308) (lf 121510733373595) (lf 121510733373595)) (node (lf 3309863) (lf 8560289131788860375062) (lf 3309863) (lf 3309863))) (node (node (lf 10551960982613844475918) (lf 95665968349230) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 1515681) (lf 1022418280549646358) (lf 1515681) (lf 1515681)) (node (lf 9003074083391570215076) (lf 6789122473134578204686) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457381) (lf 8191147090228696973344) (lf 3457381) (lf 3457381)))) (node (node (node (lf 598033) (lf 98964502642695) (lf 8560118003799113007142) (lf 598033)) (node (lf 3959808043) (lf 125352782102582) (lf 3959808043) (lf 3959808043)) (node (lf 51132727140365) (lf 1022425978875985968) (lf 51132727140365) (lf 51132727140365)) (node (lf 13577312605488242360368) (lf 6494001592850987663380) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10805715087) (lf 126452897726560) (lf 8560289150480558047288) (lf 10805715087)) (node (lf 62125695688745) (lf 14630764634) (lf 62125695688745) (lf 62125695688745)) (node (lf 981902380672499858) (lf 1022439175968505948) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 14020088513050675216444) (lf 7010510428015306260502) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3959644171) (lf 1035922480751755308) (lf 3959644171) (lf 3959644171)) (node (lf 12416622745) (lf 1022435872064864268) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 7969849200743446724620) (lf 1826911) (lf 1826911)) (node (lf 3227961) (lf 792718200839471130) (lf 3227961) (lf 3227961))) (node (node (lf 8338730055520019054755) (lf 8043699249423435006004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940559313576148996) (lf 1130491477735243802) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454243913) (lf 8117315068041846112270) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391859) (lf 7305766425083811184672) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 155659) (lf 1105925) (lf 8560262115688654241824) (lf 155659)) (node (lf 8412526040113556504708) (lf 981883682330198068) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430036163) (lf 1130504672277626912) (lf 14430036163) (lf 14430036163)) (node (lf 1941731) (lf 990869989521588238) (lf 1941731) (lf 1941731))) (node (node (lf 1812045835) (lf 102263642095674) (lf 8191183127821809025072) (lf 1812045835)) (node (lf 97318390292645) (lf 963872581281824826) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 124807320944700) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056371) (lf 7969849205141493235732) (lf 2056371) (lf 2056371))) (node (node (lf 14161207443) (lf 6862999537914772619308) (lf 1044956066809086012) (lf 14161207443)) (node (lf 3959857203) (lf 117655261151318) (lf 3959857203) (lf 3959857203)) (node (lf 135804116066455) (lf 6493929530858903093260) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244301) (lf 8191183113528157863958) (lf 3244301) (lf 3244301))) (node (node (lf 14832279693) (lf 837765196524503086) (lf 14832279693) (lf 14832279693)) (node (lf 1126002723126591642) (lf 1022439170734014478) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332555800609) (lf 8559955861018387841038) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162439) (lf 8191246166121964421146) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 94567060717612) (lf 8117396144929766834212) (lf 1335443)) (node (lf 1035923583082487942) (lf 102261024309302) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13490512069) (lf 1022408385884373028) (lf 13490512069) (lf 13490512069)) (node (lf 8389533805) (lf 5903633724897170210836) (lf 8389533805) (lf 8389533805))) (node (node (lf 9887797105876965343236) (lf 15435874309) (lf 8191291214212866113584) (lf 9887797105876965343236)) (node (lf 26941189316623) (lf 119860458373196) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040845511) (lf 1022438074443595838) (lf 16040845511) (lf 16040845511)) (node (lf 7986798679) (lf 7010456384819777716246) (lf 7986798679) (lf 7986798679))) (node (node (lf 83573018345606) (lf 102266124582956) (lf 8191291225207982391364) (lf 83573018345606)) (node (lf 101716973740197) (lf 125351842578528) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311374549144) (lf 720652910220017676) (lf 119311374549144) (lf 119311374549144)) (node (lf 3211553) (lf 8191237156723686408214) (lf 3211553) (lf 3211553))) (node (node (lf 1812127759) (lf 963865986225324078) (lf 1812127759) (lf 1812127759)) (node (lf 8523341879) (lf 1022435872601735188) (lf 8523341879) (lf 8523341879)) (node (lf 107598678076773038304280612) (lf 5903651735997144842254) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391835) (lf 7010510433512864399392) (lf 3391835) (lf 3391835)))) (node (node (node (lf 581639) (lf 12080685108) (lf 8560280132286187012132) (lf 581639)) (node (lf 15637749927) (lf 1032246) (lf 15637749927) (lf 15637749927)) (node (lf 1679563) (lf 1022424878693253158) (lf 1679563) (lf 1679563)) (node (lf 8523735143) (lf 7010483405318030360596) (lf 8523735143) (lf 8523735143))) (node (node (lf 1187857) (lf 117656200593415) (lf 7674728341350577111096) (lf 1187857)) (node (lf 105015105904783) (lf 112158642765900) (lf 105015105904783) (lf 105015105904783)) (node (lf 12396716473473078722576) (lf 1022435876628267088) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1108019664322756792) (lf 7969714098252183502870) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 10805780631) (lf 11543740460) (lf 8560289170271767347292) (lf 10805780631)) (node (lf 34638307581975) (lf 1022401787203895308) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675210) (lf 8191102043237306908684) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522861) (lf 7010483408616565243930) (lf 3522861) (lf 3522861))) (node (node (lf 6509830161) (lf 1035926877187260468) (lf 6509830161) (lf 6509830161)) (node (lf 4765294659) (lf 1022421579084578838) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 7305631307199385174030) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424615) (lf 7674674284960909033504) (lf 3424615) (lf 3424615)))) (node (node (node (lf 79791760605869320014184452) (lf 102263641554998) (lf 999890383050080294) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 8456732726) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 1022438073504071728) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 958515) (lf 8560036929110215540756) (lf 958515) (lf 958515))) (node (node (lf 14026940557) (lf 1035953267547095140) (lf 972881979022753852) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 1015904) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232641372183) (lf 1044959923018727518) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544902529086) (lf 8117315072439892623382) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14698111123) (lf 98967723868206) (lf 14698111123) (lf 14698111123)) (node (lf 1515689) (lf 1130525561656688652) (lf 1515689) (lf 1515689)) (node (lf 69825498701911) (lf 8191237151226128269324) (lf 69825498701911) (lf 69825498701911)) (node (lf 3359035) (lf 8191147086930162090010) (lf 3359035) (lf 3359035))) (node (node (lf 88253503491431971867082756) (lf 918833287546896436) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840311491) (lf 124804905009178) (lf 125907840311491) (lf 125907840311491)) (node (lf 13282160193960214593576) (lf 7010555459613533536270) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3187075) (lf 8191210140623480274976) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548883) (lf 837764092583575559) (lf 7010510435711887654948) (lf 548883)) (node (lf 56628540137507) (lf 98964503003188) (lf 56628540137507) (lf 56628540137507)) (node (lf 8486466154191170060422) (lf 1130507970812559392) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958115) (lf 7969849201842958352398) (lf 1958115) (lf 1958115))) (node (node (lf 10403029131) (lf 13691314252) (lf 972874282441343024) (lf 10403029131)) (node (lf 130304007577765) (lf 981886979791339578) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 124808529051708) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056518695862450) (lf 7969930269934786052116) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1220629) (lf 8043591158634331406380) (lf 8191246185913173721150) (lf 1220629)) (node (lf 12148170915) (lf 1026938371106963542) (lf 12148170915) (lf 12148170915)) (node (lf 9076770979996205891734) (lf 7674521151578461880332) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162383) (lf 891795194289553430) (lf 3162383) (lf 3162383))) (node (node (lf 120956615032972) (lf 918829987938271278) (lf 120956615032972) (lf 120956615032972)) (node (lf 68723570860077) (lf 1022405086275698708) (lf 68723570860077) (lf 68723570860077)) (node (lf 12986944728738600517664) (lf 6124994650483552600078) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3195211) (lf 8191345245313766752282) (lf 3195211) (lf 3195211)))) (node (node (node (lf 106501) (lf 837765192095219719) (lf 936838887815741476) (lf 106501)) (node (lf 3288670247) (lf 13690830902) (lf 3288670247) (lf 3288670247)) (node (lf 14027399365) (lf 1022424878559035428) (lf 14027399365) (lf 14027399365)) (node (lf 7315693645) (lf 675621311992741908) (lf 7315693645) (lf 7315693645))) (node (node (lf 11610988683) (lf 1015813) (lf 8191345257408394657840) (lf 11610988683)) (node (lf 91277957943850287122169870) (lf 13691125836) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071978771065159878) (lf 1044959920871243838) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2023639) (lf 7969687076654419230742) (lf 2023639) (lf 2023639))) (node (node (lf 1253401) (lf 837764097012875308) (lf 8191345268403510935620) (lf 1253401)) (node (lf 134702591025317) (lf 8456634464) (lf 134702591025317) (lf 134702591025317)) (node (lf 104576584825608357357961290) (lf 7969714092754625363980) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195173) (lf 8191246163922941165590) (lf 3195173) (lf 3195173))) (node (node (lf 6375563279) (lf 1026916379263762478) (lf 6375563279) (lf 6375563279)) (node (lf 12819308721) (lf 1044959918052671508) (lf 12819308721) (lf 12819308721)) (node (lf 130307766132901) (lf 7231817309306648477710) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375457) (lf 8560036935707285307424) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1630343) (lf 98965106982964) (lf 8117360117232259432486) (lf 1630343)) (node (lf 12416589993) (lf 119853210615862) (lf 12416589993) (lf 12416589993)) (node (lf 1663171) (lf 1022438072832983078) (lf 1663171) (lf 1663171)) (node (lf 16040911023) (lf 8191075026037589147668) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957263) (lf 119855089664007) (lf 8560181064089500958776) (lf 5435957263)) (node (lf 7010555477762724118670) (lf 14362214486) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912656949392) (lf 1022439175163199568) (lf 114912656949392) (lf 114912656949392)) (node (lf 1007675) (lf 6493992586751244533782) (lf 1007675) (lf 1007675))) (node (node (lf 12416393365) (lf 963864886713696300) (lf 12416393365) (lf 12416393365)) (node (lf 1515577) (lf 1022413881831981068) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 7674638245168773726220) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260721) (lf 8117288053041151606810) (lf 3260721) (lf 3260721))) (node (node (lf 1335331) (lf 7527109350565335220276) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 1130517865746268182) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394310) (lf 8560009904213916385294) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391851) (lf 8560118000500578123808) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1646727) (lf 7516635143) (lf 8117423167627042734118) (lf 1646727)) (node (lf 12550758563) (lf 8412634134196832010298) (lf 12550758563) (lf 12550758563)) (node (lf 112713566560397) (lf 1044959919931719728) (lf 112713566560397) (lf 112713566560397)) (node (lf 111830139851395718072385586) (lf 7674638249566820237332) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7674638256168252850316) (lf 126452159528967) (lf 936856480001851452) (lf 7674638256168252850316)) (node (lf 11216124826914795094032) (lf 15301853284) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511432038389123694614) (lf 6051171644292049518604) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3162371) (lf 7010555464011580047382) (lf 3162371) (lf 3162371))) (node (node (lf 120409073868947) (lf 810743598894448686) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638710399003) (lf 1022401787338113038) (lf 34638710399003) (lf 34638710399003)) (node (lf 6376087639) (lf 8117504218126684389388) (lf 6376087639) (lf 6376087639)) (node (lf 3522875) (lf 8560117997202043240474) (lf 3522875) (lf 3522875))) (node (node (lf 99517145063587) (lf 119858847760436) (lf 99517145063587) (lf 99517145063587)) (node (lf 1026930679425286276) (lf 1022425977399590938) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241481) (lf 8191147080333092323342) (lf 15638241481) (lf 15638241481)) (node (lf 3416479) (lf 8191237162221244547104) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 981879282806915079) (lf 792723698397610020) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 1035926878664048692) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286983) (lf 1130517866417356832) (lf 5973286983) (lf 5973286983)) (node (lf 1859787) (lf 7674728318260832927758) (lf 1859787) (lf 1859787))) (node (node (lf 11476787339) (lf 14362001415) (lf 8191210149419573297200) (lf 11476787339)) (node (lf 1062946280693907620) (lf 102262903668794) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966988999) (lf 138003473989692) (lf 14966988999) (lf 14966988999)) (node (lf 7852564533) (lf 8117540251321749930004) (lf 7852564533) (lf 7852564533))) (node (node (lf 1243022086067363844) (lf 810742499382820908) (lf 8117540274411494113342) (lf 1243022086067363844)) (node (lf 837768498751226002) (lf 1026940568519573594) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332287348809) (lf 8559964867118130970636) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277077) (lf 999881586957058070) (lf 3277077) (lf 3277077))) (node (node (lf 4228128795) (lf 119858445107246) (lf 4228128795) (lf 4228128795)) (node (lf 34638576148527) (lf 1130500273425743892) (lf 34638576148527) (lf 34638576148527)) (node (lf 843875) (lf 7010438366023221690382) (lf 843875) (lf 843875)) (node (lf 3342673) (lf 6789140497428692369440) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1155205) (lf 981880385338818606) (lf 1044925280483246116) (lf 1155205)) (node (lf 3825541157) (lf 112158642372662) (lf 3825541157) (lf 3825541157)) (node (lf 15638077641) (lf 1022435873675477028) (lf 15638077641) (lf 15638077641)) (node (lf 15906676941) (lf 8191029990041315360788) (lf 15906676941) (lf 15906676941))) (node (node (lf 13758734477) (lf 1032197) (lf 990893079265771576) (lf 13758734477)) (node (lf 105015240155303) (lf 981896876469731404) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071978771065127054) (lf 1022438074846249028) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2023609) (lf 6125039690877872898070) (lf 2023609) (lf 2023609))) (node (node (lf 5972893719) (lf 8486421102795223040044) (lf 8117540284307098763344) (lf 5972893719)) (node (lf 1098979476296319124) (lf 125352782200932) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610379350227) (lf 7010501415318493364236) (lf 122610379350227) (lf 122610379350227)) (node (lf 3326245) (lf 8117540252421261557782) (lf 3326245) (lf 3326245))) (node (node (lf 6375858199) (lf 1035923579323858990) (lf 6375858199) (lf 6375858199)) (node (lf 1564849) (lf 1130491477466808342) (lf 1564849) (lf 1564849)) (node (lf 9003074085041039229124) (lf 8117261024846317568014) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3514795) (lf 7231916398394055458848) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335879) (lf 1035926879402246196) (lf 7674674288259443916838) (lf 335879)) (node (lf 1400875) (lf 8322285622) (lf 1400875) (lf 1400875)) (node (lf 14698504331) (lf 1022418282294476848) (lf 14698504331) (lf 14698504331)) (node (lf 62129454063665) (lf 7010501419716539875348) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288604689) (lf 119855828156506) (lf 8117540271112959230008) (lf 3288604689)) (node (lf 8781505959783715618958) (lf 125358956118106) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134467) (lf 1130524467245318232) (lf 14430134467) (lf 14430134467)) (node (lf 68727329235005) (lf 8191093041535610290198) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14564139161) (lf 94566322274348) (lf 14564139161) (lf 14564139161)) (node (lf 11511025036863824265240) (lf 1022424876948422668) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 68725718605901) (lf 855760899175579660) (lf 68725718605901) (lf 68725718605901)) (node (lf 3522869) (lf 8191093043734633545754) (lf 3522869) (lf 3522869))) (node (node (lf 12013838499) (lf 837768493180338228) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 1022439171270885398) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 8191093037137563779086) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408241) (lf 990879885126238240) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1384593) (lf 918836587625283642) (lf 8191291208715307974694) (lf 1384593)) (node (lf 33538393350187) (lf 119859250413626) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912724033677) (lf 1022431476971077688) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007251) (lf 7674674278363839266836) (lf 2007251) (lf 2007251))) (node (node (lf 3422724115) (lf 8456634375) (lf 999907975236206652) (lf 3422724115)) (node (lf 97318524526737) (lf 1015920) (lf 97318524526737) (lf 97318524526737)) (node (lf 122610110881991) (lf 7010402336126691033100) (lf 122610110881991) (lf 122610110881991)) (node (lf 3383707) (lf 8117360108436166410262) (lf 3383707) (lf 3383707))) (node (node (lf 10805797005) (lf 981880382318624814) (lf 10805797005) (lf 10805797005)) (node (lf 94905178115550791936065562) (lf 1022413881966198798) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14967062742) (lf 8191345237617185357836) (lf 14967062742) (lf 14967062742)) (node (lf 3350935) (lf 999883785980313626) (lf 3350935) (lf 3350935))) (node (node (lf 125906229436579) (lf 12080513076) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687899719) (lf 1022438072027676698) (lf 56630687899719) (lf 56630687899719)) (node (lf 893003) (lf 7674674275065304383502) (lf 893003) (lf 893003)) (node (lf 3539325) (lf 8191246169420499304480) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 155655) (lf 3473791) (lf 8560226086891635212320) (lf 155655)) (node (lf 6641602578041397330052) (lf 8412679166894570913844) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490512067) (lf 1022408385615937568) (lf 13490512067) (lf 13490512067)) (node (lf 614443) (lf 855761998687207438) (lf 614443) (lf 614443))) (node (node (lf 7379454317793767374980) (lf 981886982408585274) (lf 7010591507102250238000) (lf 7379454317793767374980)) (node (lf 90673421238059478307651620) (lf 12483264570) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793800333) (lf 1022439173552586808) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023603) (lf 990873288056471572) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 8486285994806401679404) (lf 990910671452045372) (lf 14161191059)) (node (lf 797232803100295312) (lf 981902374833176662) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 135804250415255) (lf 666609714691473420) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293449) (lf 7674674279463350894614) (lf 3293449) (lf 3293449))) (node (node (lf 10805747853) (lf 102266258800686) (lf 10805747853) (lf 10805747853)) (node (lf 1126004372998078634) (lf 1022431474152505358) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332690018337) (lf 7010429358823966933006) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260741) (lf 8560145018799807512602) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1204363) (lf 94567060701228) (lf 8560081973902582349860) (lf 1204363)) (node (lf 783718705347707014) (lf 918836583665713206) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973352521) (lf 1022439171941974048) (lf 5973352521) (lf 5973352521)) (node (lf 9224444023323630321834) (lf 8191345238716696985614) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1155085) (lf 1106016) (lf 8117459201921619902512) (lf 1155085)) (node (lf 1433647) (lf 102263038017594) (lf 1433647) (lf 1433647)) (node (lf 16040730767) (lf 1022431477373730878) (lf 16040730767) (lf 16040730767)) (node (lf 8523800679) (lf 6493947550754970746902) (lf 8523800679) (lf 8523800679))) (node (node (lf 1237015) (lf 94566321930284) (lf 7674737355146901635140) (lf 1237015)) (node (lf 33538661720085) (lf 1035947769384976474) (lf 33538661720085) (lf 33538661720085)) (node (lf 1549291054346862616) (lf 6051252709085342334988) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3326231) (lf 8191210135125922136086) (lf 3326231) (lf 3326231))) (node (node (lf 4228128783) (lf 11677958190) (lf 4228128783) (lf 4228128783)) (node (lf 8523341883) (lf 1022425976996937748) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 8117243010447808053262) (lf 1876069) (lf 1876069)) (node (lf 3293529) (lf 8191093047033168429088) (lf 3293529) (lf 3293529)))) (node (node (node (lf 122887) (lf 95666572345390) (lf 8117504231320823922724) (lf 122887)) (node (lf 11342766245) (lf 15435874358) (lf 11342766245) (lf 11342766245)) (node (lf 6107521091) (lf 1022418281623388198) (lf 6107521091) (lf 6107521091)) (node (lf 7584211047) (lf 6493974571253223391252) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745239183) (lf 1035945570965700694) (lf 8117423177522647384120) (lf 11745239183)) (node (lf 131403519221903) (lf 1026932872743518284) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192777) (lf 1022438074980466758) (lf 62128917192777) (lf 62128917192777)) (node (lf 1908921) (lf 7231844335302459260950) (lf 1908921) (lf 1908921))) (node (node (lf 5972959257) (lf 11543511084) (lf 8191345279398627213400) (lf 5972959257)) (node (lf 34638441930791) (lf 1022395190134030348) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610245066955) (lf 7010510422517748121612) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326247) (lf 6493974574551758274586) (lf 3326247) (lf 3326247))) (node (node (lf 10551960982613441822734) (lf 837768490630168628) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 1450145) (lf 124804636573718) (lf 1450145) (lf 1450145)) (node (lf 1892455) (lf 720654009731645454) (lf 1892455) (lf 1892455)) (node (lf 3506533) (lf 8560081971703559094304) (lf 3506533) (lf 3506533)))) (node (node (node (lf 335897) (lf 98965107228724) (lf 855775192826740774) (lf 335897)) (node (lf 11745468587) (lf 126452159529014) (lf 11745468587) (lf 11745468587)) (node (lf 51132458639373) (lf 1130512369932877872) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577312604388730732592) (lf 6789149498030877360148) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11879456911) (lf 7516979207) (lf 882809985133166652) (lf 11879456911)) (node (lf 62125695688721) (lf 15301640288) (lf 62125695688721) (lf 62125695688721)) (node (lf 1761367) (lf 1130525567025397852) (lf 1761367) (lf 1761367)) (node (lf 14020088513050138345532) (lf 7305658333195195957270) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6107127819) (lf 94566456721452) (lf 6107127819) (lf 6107127819)) (node (lf 1515701) (lf 1022438071088152588) (lf 1515701) (lf 1515701)) (node (lf 53332690034775) (lf 8117423153333391573004) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277113) (lf 7010555466210603302938) (lf 3277113) (lf 3277113))) (node (node (lf 1351717) (lf 918833286473154612) (lf 1351717) (lf 1351717)) (node (lf 11953940561512800755716) (lf 1022407285701640218) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 62129454243881) (lf 8191102044336818536462) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424627) (lf 7674701306558673305632) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286731) (lf 810742499852582956) (lf 8191345248612301635616) (lf 286731)) (node (lf 8412526040113757855876) (lf 981883683135504436) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15503777987) (lf 124805307662368) (lf 15503777987) (lf 15503777987)) (node (lf 2056429) (lf 999877188910546958) (lf 2056429) (lf 2056429))) (node (node (lf 2885787659) (lf 102263037575173) (lf 8560118009296671146032) (lf 2885787659)) (node (lf 97318390292621) (lf 963872582355566650) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 138001460478012) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859795) (lf 8117423157731438084116) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 7527082324569524437036) (lf 1044957166320730172) (lf 12013756563)) (node (lf 3959873587) (lf 117656066457686) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571270) (lf 675616913946230796) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260685) (lf 8560117995003019984918) (lf 3260685) (lf 3260685))) (node (node (lf 87971266199692) (lf 837765196658720814) (lf 87971266199692) (lf 87971266199692)) (node (lf 9224227823600260169882) (lf 1130525561790906382) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555735073) (lf 5682272792713718054926) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211591) (lf 8117504225823265783834) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 95666437537838) (lf 8560118002699601379364) (lf 1597587)) (node (lf 1035923583015338118) (lf 102262098051126) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399367) (lf 1022413883442593828) (lf 14027399367) (lf 14027399367)) (node (lf 7584194637) (lf 6124994653782087483412) (lf 7584194637) (lf 7584194637))) (node (node (lf 81000834017446539126980612) (lf 15436144742) (lf 8560226095687728234544) (lf 81000834017446539126980612)) (node (lf 34637904994319) (lf 13690994764) (lf 34637904994319) (lf 34637904994319)) (node (lf 14966907023) (lf 1130524465500487742) (lf 14966907023) (lf 14966907023)) (node (lf 7986798647) (lf 7231817313704694988822) (lf 7986798647) (lf 7986798647))) (node (node (lf 963853893275631750) (lf 8043618180232095678508) (lf 8560226106682844512324) (lf 963853893275631750)) (node (lf 101716973740181) (lf 125352782102624) (lf 101716973740181) (lf 101716973740181)) (node (lf 1794139) (lf 7231844329804901122060) (lf 1794139) (lf 1794139)) (node (lf 3244321) (lf 8560172038198548529174) (lf 3244321) (lf 3244321))) (node (node (lf 4228079639) (lf 981880382721572910) (lf 4228079639) (lf 4228079639)) (node (lf 8523341871) (lf 1022438071625023508) (lf 8523341871) (lf 8523341871)) (node (lf 107598382910851810972958756) (lf 6493947546356924235790) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3490139) (lf 7674593220167616217120) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1171591) (lf 12080021511) (lf 6789194543922755797030) (lf 1171591)) (node (lf 11879653541) (lf 117654187327542) (lf 11879653541) (lf 11879653541)) (node (lf 13758980291) (lf 1022425978204897318) (lf 13758980291) (lf 13758980291)) (node (lf 7449927727) (lf 7674566191972782178324) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973581) (lf 119855827910746) (lf 8117450199120411656248) (lf 1140973581)) (node (lf 105015105872015) (lf 119861129461846) (lf 105015105872015) (lf 105015105872015)) (node (lf 101553901350691461164236816) (lf 1130522267685158992) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1024123) (lf 8117288050842128351254) (lf 1024123) (lf 1024123))) (node (node (lf 12416393367) (lf 11543756844) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730989123407855654) (lf 1022405085738827788) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675162) (lf 792710504258076684) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3457327) (lf 7231844337501482516506) (lf 3457327) (lf 3457327))) (node (node (lf 1297089471455625232) (lf 98963563135028) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5033730115) (lf 1022424877619511318) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563297027211302) (lf 7674566188674247294990) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457383) (lf 7969822190140798730272) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1187975) (lf 1089590) (lf 1044926379994873894) (lf 1187975)) (node (lf 11745452195) (lf 112162668904506) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939109294114897932) (lf 1130524464560963632) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 974931) (lf 6789194534027151147028) (lf 974931) (lf 974931))) (node (node (lf 11879587985) (lf 1035953267681312868) (lf 990896377800671292) (lf 11879587985)) (node (lf 11216124826914795126824) (lf 1032288) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 103366625961301253300994070) (lf 1130531064717836382) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 14093884496544902398014) (lf 8191102048734865047574) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12550627467) (lf 8043591159733843034158) (lf 12550627467) (lf 12550627467)) (node (lf 1515673) (lf 1044959917515800588) (lf 1515673) (lf 1515673)) (node (lf 6510338135) (lf 8560172032700990390284) (lf 6510338135) (lf 6510338135)) (node (lf 3391803) (lf 7010591495007622332442) (lf 3391803) (lf 3391803))) (node (node (lf 88255274378863047984037892) (lf 918833288352202804) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840344261) (lf 1022421579353014298) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257893) (lf 7674638246268285353998) (lf 15638257893) (lf 15638257893)) (node (lf 3219847) (lf 8560145022098342395936) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548899) (lf 918828887084204039) (lf 8191102056431446442020) (lf 548899)) (node (lf 56628540203047) (lf 8486529193584326639668) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 1022424878290599968) (lf 1646665) (lf 1646665)) (node (lf 2056431) (lf 8117423154432903200782) (lf 2056431) (lf 2056431))) (node (node (lf 11476770955) (lf 112156629106695) (lf 990888681219260464) (lf 11476770955)) (node (lf 130304007577741) (lf 981886981670387770) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898083468) (lf 138002668585020) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007157) (lf 8117504222524730900500) (lf 2007157) (lf 2007157))) (node (node (lf 10182836929063844724740) (lf 810742497369554988) (lf 7969930293024530235454) (lf 10182836929063844724740)) (node (lf 12148170899) (lf 1026938371241181270) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061472918) (lf 7969669056758351577100) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178773) (lf 936831191234347030) (lf 3178773) (lf 3178773))) (node (node (lf 120957017686156) (lf 918829989817319470) (lf 120957017686156) (lf 120957017686156)) (node (lf 68723570810925) (lf 1022407285298987028) (lf 68723570810925) (lf 68723570810925)) (node (lf 12986944728738600452128) (lf 6493929531958414721038) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3457357) (lf 8560280126788628873242) (lf 3457357) (lf 3457357)))) (node (node (node (lf 172037) (lf 918829990555516974) (lf 972867685371576356) (lf 172037)) (node (lf 3825541159) (lf 981896874993221686) (lf 3825541159) (lf 3825541159)) (node (lf 14564270277) (lf 1022425978070679588) (lf 14564270277) (lf 14564270277)) (node (lf 7315693613) (lf 7010438369321756573716) (lf 7315693613) (lf 7315693613))) (node (node (lf 13758472331) (lf 1089660) (lf 8560280138883256778800) (lf 13758472331)) (node (lf 97318524510375) (lf 13691224140) (lf 97318524510375) (lf 97318524510375)) (node (lf 999913480043151502) (lf 1022425980218163268) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16577781975) (lf 8117261029244364079126) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910037) (lf 837764097147093036) (lf 7969930297422576746566) (lf 1677910037)) (node (lf 134702591025301) (lf 8456732768) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584825608357357961242) (lf 8117288045344570212364) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227941) (lf 7969930271034297679894) (lf 3227941) (lf 3227941))) (node (node (lf 6375858203) (lf 95665833902126) (lf 6375858203) (lf 6375858203)) (node (lf 12819308705) (lf 1130531059751780372) (lf 12819308705) (lf 12819308705)) (node (lf 128108474179749) (lf 7305604285601620901902) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408225) (lf 6789194540624220913696) (lf 3408225) (lf 3408225)))) (node (node (node (lf 57349) (lf 1026919677798285319) (lf 8191147093527231856678) (lf 57349)) (node (lf 15637815465) (lf 119855089664054) (lf 15637815465) (lf 15637815465)) (node (lf 1794251) (lf 1022439172344627238) (lf 1794251) (lf 1794251)) (node (lf 1958063) (lf 8560009907512451268628) (lf 1958063) (lf 1958063))) (node (node (lf 2214731789) (lf 119855828140122) (lf 8117504242315940200504) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 14362312790) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 1130525566220091472) (lf 1728595) (lf 1728595)) (node (lf 2056411) (lf 6789140491931134230550) (lf 2056411) (lf 2056411))) (node (node (lf 14563877013) (lf 981879283209945132) (lf 14563877013) (lf 14563877013)) (node (lf 31339772813353) (lf 1022418279878557708) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810525) (lf 7969786150348663422988) (lf 1810525) (lf 1810525)) (node (lf 3309873) (lf 8191075029336124031002) (lf 3309873) (lf 3309873))) (node (node (lf 2617548835) (lf 102266661453876) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 1022435872735952918) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394278) (lf 738668408241160206) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457387) (lf 855771894291857440) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1187973) (lf 8926511158) (lf 8191210143922015158310) (lf 1187973)) (node (lf 12550758539) (lf 918836586887086138) (lf 12550758539) (lf 12550758539)) (node (lf 121509793849485) (lf 124806918275128) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023669) (lf 8117360107336654782484) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 126452897906790) (lf 999906875724562492) (lf 1204243)) (node (lf 11216124826914660876304) (lf 15435956326) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122610110882003) (lf 6124958620587021942796) (lf 122610110882003) (lf 122610110882003)) (node (lf 3293443) (lf 7305703369191469744150) (lf 3293443) (lf 3293443))) (node (node (lf 120409073868939) (lf 837765192095285294) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178124558541550665770) (lf 1022405085873045518) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523604059) (lf 8191291194421656813580) (lf 8523604059) (lf 8523604059)) (node (lf 3195197) (lf 855768595756974106) (lf 3195197) (lf 3195197))) (node (node (lf 125905424130211) (lf 12080382004) (lf 125905424130211) (lf 125905424130211)) (node (lf 1026932878448541828) (lf 1022431474957811738) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638241449) (lf 8560081961807954444302) (lf 15638241449) (lf 15638241449)) (node (lf 3441021) (lf 8560172043696106668064) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1138823) (lf 94564442800135) (lf 7010555471708161441828) (lf 1138823)) (node (lf 88859811120685952419553286) (lf 1035926878798266420) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047028807) (lf 1022435873407041568) (lf 7047028807) (lf 7047028807)) (node (lf 1859755) (lf 8191237152325639897102) (lf 1859755) (lf 1859755))) (node (node (lf 13624270987) (lf 14362402902) (lf 8560145030894435418160) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 102263037886522) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040730823) (lf 124809468690492) (lf 16040730823) (lf 16040730823)) (node (lf 2007269) (lf 8191327227616722354196) (lf 2007269) (lf 2007269))) (node (node (lf 10268876947) (lf 837764092583657516) (lf 8191327250706466537534) (lf 10268876947)) (node (lf 1482805) (lf 119855089713242) (lf 1482805) (lf 1482805)) (node (lf 53332287348761) (lf 6051225687487578062860) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293461) (lf 1044917583901851670) (lf 3293461) (lf 3293461))) (node (node (lf 6375612443) (lf 11677728814) (lf 6375612443) (lf 6375612443)) (node (lf 4228341815) (lf 1022418280415428628) (lf 4228341815) (lf 4228341815)) (node (lf 1876195) (lf 7231799294908138962958) (lf 1876195) (lf 1876195)) (node (lf 3424599) (lf 738678303845810208) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1220741) (lf 1035923580867362862) (lf 7969849213937586257956) (lf 1220741)) (node (lf 7046766629) (lf 14362001462) (lf 7046766629) (lf 7046766629)) (node (lf 15638143177) (lf 1022438072698765348) (lf 15638143177) (lf 15638143177)) (node (lf 15906676909) (lf 8559964871516177481748) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046280383705464964) (lf 1089662) (lf 999900278654730296) (lf 7527046280383705464964)) (node (lf 97318524477583) (lf 981896877409255500) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978770662473870) (lf 1022439174357893188) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2007273) (lf 6493974572352735019030) (lf 2007273) (lf 2007273))) (node (node (lf 2214797333) (lf 918828889500385324) (lf 8191327260602071187536) (lf 2214797333)) (node (lf 9002839869819446395028) (lf 125352782299236) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610379350219) (lf 7231862344203410636812) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162407) (lf 8191327228716233981974) (lf 3162407) (lf 3162407))) (node (node (lf 6375858191) (lf 1035923580129165358) (lf 6375858191) (lf 6375858191)) (node (lf 1564833) (lf 1022407285433204758) (lf 1564833) (lf 1564833)) (node (lf 9003074085041039229092) (lf 8191048001141289992206) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375461) (lf 7674638256163890004000) (lf 3375461) (lf 3375461)))) (node (node (node (lf 598023) (lf 98964368424967) (lf 7969822193439333613606) (lf 598023)) (node (lf 3154485291) (lf 8456503350) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 124806381404208) (lf 1679437) (lf 1679437)) (node (lf 13577312605488510992464) (lf 7231862348601457147924) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5436088337) (lf 125351037239301) (lf 8191327247407931654200) (lf 5436088337)) (node (lf 8781505959233624260750) (lf 126458467762266) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 1022439175700070488) (lf 14430134419) (lf 14430134419)) (node (lf 68726792364093) (lf 8560027923010472411158) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7969822190145161576596) (lf 94566456492076) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1405154423445192728) (lf 1022425976460066828) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 68725987057741) (lf 972854491232043020) (lf 68725987057741) (lf 68725987057741)) (node (lf 3424567) (lf 7010510430214329516058) (lf 3424567) (lf 3424567))) (node (node (lf 11476983971) (lf 837768494254080052) (lf 11476983971) (lf 11476983971)) (node (lf 55530505183301) (lf 1130525562327777302) (lf 55530505183301) (lf 55530505183301)) (node (lf 1908841) (lf 6789149494732342476814) (lf 1908841) (lf 1908841)) (node (lf 3441009) (lf 999887084515196960) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1646737) (lf 12482723845) (lf 8191327237512327004198) (lf 1646737)) (node (lf 33538393350181) (lf 12483035194) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306960662733) (lf 1130517868027969592) (lf 130306960662733) (lf 130306960662733)) (node (lf 2007219) (lf 8117396136133673811988) (lf 2007219) (lf 2007219))) (node (node (lf 5570207763) (lf 783720896786710572) (lf 972891874627551292) (lf 5570207763)) (node (lf 11879702697) (lf 1032304) (lf 11879702697) (lf 11879702697)) (node (lf 135804653084887) (lf 7674485122781442850828) (lf 135804653084887) (lf 135804653084887)) (node (lf 3178761) (lf 8191147084731138834454) (lf 3178761) (lf 3178761))) (node (node (lf 14832378011) (lf 95663954509870) (lf 14832378011) (lf 14832378011)) (node (lf 94905178124557991190806554) (lf 1022418280012775438) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690051161) (lf 8560280119092047478796) (lf 53332690051161) (lf 53332690051161)) (node (lf 3547567) (lf 7674701303260138422298) (lf 3547567) (lf 3547567))) (node (node (lf 99517413531813) (lf 12080611380) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027664485213765386246) (lf 1022439171539320858) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 892971) (lf 7969822180245194080270) (lf 892971) (lf 892971)) (node (lf 3359103) (lf 8560181050895361425440) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 286727) (lf 3506559) (lf 8117540257918819696672) (lf 286727)) (node (lf 8412490009117514285188) (lf 963869284760207412) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14430052551) (lf 1022413883174158368) (lf 14430052551) (lf 14430052551)) (node (lf 109412288176133264657432618) (lf 936826793187835918) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1138699) (lf 102261024309255) (lf 7674674293757002055728) (lf 1138699)) (node (lf 90673421184014633310388236) (lf 12483280954) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130305886822541) (lf 1130525564609478712) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056419) (lf 999880487445430292) (lf 2056419) (lf 2056419))) (node (node (lf 10403111059) (lf 783720901618548780) (lf 999917870841004092) (lf 10403111059)) (node (lf 1466419) (lf 981902374967394390) (lf 1466419) (lf 1466419)) (node (lf 122609976631447) (lf 7231790286609372577804) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326217) (lf 7969822184643240591382) (lf 3326217) (lf 3326217))) (node (node (lf 14832378005) (lf 837765194645454894) (lf 14832378005) (lf 14832378005)) (node (lf 1126004372998078618) (lf 1022435872199081998) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332689952801) (lf 7674512145478718750734) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293509) (lf 7674728324857902694426) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1335435) (lf 94566926499884) (lf 7010591500505180471332) (lf 1335435)) (node (lf 8486285992611741450374) (lf 12482723894) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047094345) (lf 1130525562998865952) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 8560280120191559106574) (lf 1941613) (lf 1941613))) (node (node (lf 42334217707533) (lf 15301910628) (lf 7969930285327948841008) (lf 42334217707533)) (node (lf 26941189349391) (lf 102263038115898) (lf 26941189349391) (lf 26941189349391)) (node (lf 13624729743) (lf 1130517868430622782) (lf 13624729743) (lf 13624729743)) (node (lf 8523800663) (lf 6789095455934860443670) (lf 8523800663) (lf 8523800663))) (node (node (lf 5838921751) (lf 94566456148012) (lf 8560181070686570725444) (lf 5838921751)) (node (lf 93091568025198314593337380) (lf 1035947769519194202) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564384969) (lf 6125039685380314759180) (lf 14564384969) (lf 14564384969)) (node (lf 3408159) (lf 8560145016600784257046) (lf 3408159) (lf 3408159))) (node (node (lf 6375612431) (lf 11677974574) (lf 6375612431) (lf 6375612431)) (node (lf 4228309039) (lf 1022431474555158548) (lf 4228309039) (lf 4228309039)) (node (lf 57731139018789) (lf 8191029986742780477454) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342681) (lf 6494001599448057430048) (lf 3342681) (lf 3342681)))) (node (node (node (lf 188423) (lf 98959670804487) (lf 8117540260117842952228) (lf 188423)) (node (lf 11879653543) (lf 917558) (lf 11879653543) (lf 11879653543)) (node (lf 6107521035) (lf 124805710315558) (lf 6107521035) (lf 6107521035)) (node (lf 8523751535) (lf 6789122476433113088020) (lf 8523751535) (lf 8523751535))) (node (node (lf 11745222795) (lf 117656804884566) (lf 8191210153817619808312) (lf 11745222795)) (node (lf 105015105904807) (lf 1026932873548824652) (lf 105015105904807) (lf 105015105904807)) (node (lf 62128917192721) (lf 1130525565549002822) (lf 62128917192721) (lf 62128917192721)) (node (lf 1777849) (lf 7305631311597431685142) (lf 1777849) (lf 1777849))) (node (node (lf 5973155865) (lf 125355869110316) (lf 8560280160873489334360) (lf 5973155865)) (node (lf 34638441930775) (lf 1022398488668962828) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610245066907) (lf 7969741114352389636108) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440941) (lf 6789122479731647971354) (lf 3440941) (lf 3440941))) (node (node (lf 1318945) (lf 12080037940) (lf 1318945) (lf 1318945)) (node (lf 104465954111648) (lf 137998776107030) (lf 104465954111648) (lf 104465954111648)) (node (lf 57731273252903) (lf 7010483402019495477262) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539301) (lf 828750296393383968) (lf 3539301) (lf 3539301)))) (node (node (node (lf 598041) (lf 102263507337270) (lf 936839987327369254) (lf 598041)) (node (lf 11611234467) (lf 126452293746742) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939109294114947140) (lf 1022431476434206768) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974965) (lf 7010510426915794632724) (lf 974965) (lf 974965))) (node (node (lf 14026940559) (lf 9060614240) (lf 891817184522125372) (lf 14026940559)) (node (lf 62125695672361) (lf 15435874400) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775720983) (lf 1044959922884509788) (lf 52232775720983) (lf 52232775720983)) (node (lf 114852565098911132447113276) (lf 7674593214670058078230) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6107389979) (lf 810743594062610478) (lf 6107389979) (lf 6107389979)) (node (lf 12416622761) (lf 1130524462145044492) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701915) (lf 8191210129628363997196) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309881) (lf 7674638252865355120666) (lf 3309881) (lf 3309881))) (node (node (lf 55528894308389) (lf 8412634130898297126964) (lf 55528894308389) (lf 55528894308389)) (node (lf 112713432342723) (lf 1022408385213284378) (lf 112713432342723) (lf 112713432342723)) (node (lf 108807456308923179341512744) (lf 6789194530728616263694) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3252619) (lf 7969849211738563002400) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548875) (lf 810742494416699399) (lf 8560280130087163756576) (lf 548875)) (node (lf 1368103) (lf 981883683269722164) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 137999447195680) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941707) (lf 1044913185855340558) (lf 1941707) (lf 1941707))) (node (node (lf 5033271307) (lf 102263037575175) (lf 855780690384879664) (lf 5033271307)) (node (lf 95119232770189) (lf 963872583160873018) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 124807723647036) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859763) (lf 8191210134026410508308) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 98967589650476) (lf 8117450202418946539582) (lf 14161240211)) (node (lf 3959840803) (lf 117656200675414) (lf 3959840803) (lf 3959840803)) (node (lf 8191327264458147414166) (lf 7010438364923710062604) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293453) (lf 855766396733718550) (lf 3293453) (lf 3293453))) (node (node (lf 120957017735316) (lf 112161863598126) (lf 120957017735316) (lf 120957017735316)) (node (lf 33539064504365) (lf 1044959917650018318) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332287299617) (lf 5903633721598635327502) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293511) (lf 8191291202118238208026) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597603) (lf 95661135872007) (lf 855774093315112996) (lf 1597603)) (node (lf 1384489) (lf 102262903357494) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 1022418281489170468) (lf 14564270279) (lf 14564270279)) (node (lf 7584194605) (lf 6493929535256949604372) (lf 7584194605) (lf 7584194605))) (node (node (lf 9887797121270128132100) (lf 1089648) (lf 8117540266714912718896) (lf 9887797121270128132100)) (node (lf 34637770711055) (lf 125358016593996) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040648847) (lf 1022439173955239998) (lf 16040648847) (lf 16040648847)) (node (lf 7986667575) (lf 7305604289999667413014) (lf 7986667575) (lf 7986667575))) (node (node (lf 117657945956486) (lf 837764095133827116) (lf 8191327254005001420868) (lf 117657945956486)) (node (lf 99517816152213) (lf 126452293746784) (lf 99517816152213) (lf 99517816152213)) (node (lf 52233044189211) (lf 7305631306099873546252) (lf 52233044189211) (lf 52233044189211)) (node (lf 3277089) (lf 7969885235038023893014) (lf 3277089) (lf 3277089))) (node (node (lf 6375563287) (lf 981880384600621102) (lf 6375563287) (lf 6375563287)) (node (lf 12819325103) (lf 1022439171136667668) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076771388835266596) (lf 6789095451536813932558) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3539291) (lf 7969741125347505913888) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1237127) (lf 12080701492) (lf 792724797909237798) (lf 1237127)) (node (lf 12416524453) (lf 1035945568885194806) (lf 12416524453) (lf 12416524453)) (node (lf 14698520779) (lf 1022431475763118118) (lf 14698520779) (lf 14698520779)) (node (lf 8523735087) (lf 7969714097152671875092) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214731791) (lf 1035947770123173978) (lf 8560172056890246201400) (lf 2214731791)) (node (lf 131403384938639) (lf 14362083414) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432137) (lf 1022438075651555408) (lf 14027432137) (lf 14027432137)) (node (lf 1040507) (lf 8191075027137100775446) (lf 1040507) (lf 1040507))) (node (node (lf 14563877015) (lf 8043744281021662281772) (lf 14563877015) (lf 14563877015)) (node (lf 93696104730989123407855638) (lf 1022407284762116108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 7010555458514021908492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211569) (lf 7305631313796454940698) (lf 3211569) (lf 3211569))) (node (node (lf 1319065) (lf 98964368441396) (lf 1319065) (lf 1319065)) (node (lf 5033746499) (lf 1022425977131155478) (lf 5033746499) (lf 5033746499)) (node (lf 128108608413863) (lf 8117288046444081840142) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309929) (lf 8117396142730743578656) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1253511) (lf 1105974) (lf 7674701309857208188966) (lf 1253511)) (node (lf 12550791339) (lf 8043699252721969889338) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082885) (lf 1022439173015715888) (lf 114912724082885) (lf 114912724082885)) (node (lf 974899) (lf 792714902304587796) (lf 974899) (lf 974899))) (node (node (lf 14027071633) (lf 125351842578439) (lf 999903577189630012) (lf 14027071633)) (node (lf 91882494582086001678942224) (lf 15301738596) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511432038939215151126) (lf 5534662810227242549260) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884496544365527102) (lf 6789194535126662774806) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14698111115) (lf 810743596881182766) (lf 14698111115) (lf 14698111115)) (node (lf 1531963) (lf 1022398488803180558) (lf 1531963) (lf 1531963)) (node (lf 8523620447) (lf 8117459182130410602508) (lf 8523620447) (lf 8523620447)) (node (lf 3440955) (lf 7674674281662374150170) (lf 3440955) (lf 3440955))) (node (node (lf 88255274414891845003001860) (lf 918833288486420532) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 918844288368394372) (lf 1130507970409906202) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638257865) (lf 7969786151448175050766) (lf 15638257865) (lf 15638257865)) (node (lf 3375485) (lf 7674728328156437577760) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543814188) (lf 8560036937906308562980) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 1026919679409291316) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4899528773) (lf 1022425977802244128) (lf 4899528773) (lf 4899528773)) (node (lf 1958091) (lf 8191210130727875624974) (lf 1958091) (lf 1958091))) (node (node (lf 13624254603) (lf 112159246516300) (lf 999895880608219184) (lf 13624254603)) (node (lf 130303739076749) (lf 981886981804605498) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027415751) (lf 124809065988156) (lf 14027415751) (lf 14027415751)) (node (lf 8389566565) (lf 8191291198819703324692) (lf 8389566565) (lf 8389566565))) (node (node (lf 1243006692703223812) (lf 8486313016404165951532) (lf 8117504245614475083838) (lf 1243006692703223812)) (node (lf 12550824099) (lf 1035945570361720918) (lf 12550824099) (lf 12550824099)) (node (lf 9076798001593970114710) (lf 8117243009348296425484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195157) (lf 972859988790181910) (lf 3195157) (lf 3195157))) (node (node (lf 2214813719) (lf 918829989951537198) (lf 2214813719) (lf 2214813719)) (node (lf 1423171021246464044) (lf 1022408384810631188) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 12986944728738332016672) (lf 6789077437138304417806) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3490125) (lf 8560289133987883630618) (lf 3490125) (lf 3490125)))) (node (node (node (lf 303109) (lf 11678031918) (lf 990882084149493796) (lf 303109)) (node (lf 7046766631) (lf 112156629106742) (lf 7046766631) (lf 7046766631)) (node (lf 15638012101) (lf 1130512369127571492) (lf 15638012101) (lf 15638012101)) (node (lf 8389501005) (lf 7674521155976508391444) (lf 8389501005) (lf 8389501005))) (node (node (lf 11611021453) (lf 1015815) (lf 855785088431390776) (lf 11611021453)) (node (lf 105015240155307) (lf 13691240524) (lf 105015240155307) (lf 105015240155307)) (node (lf 1071971074081079438) (lf 1022431477776384068) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2023657) (lf 8191048005539336503318) (lf 2023657) (lf 2023657))) (node (node (lf 2214797335) (lf 112161729380396) (lf 8191327255104513048646) (lf 2214797335)) (node (lf 828761849185206420) (lf 1035953266943115364) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 104576584825608357357895706) (lf 8191075021639542636556) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260709) (lf 8117504223624242528278) (lf 3260709) (lf 3260709))) (node (node (lf 4228046863) (lf 95665968119854) (lf 4228046863) (lf 4228046863)) (node (lf 1564857) (lf 1022401787874983958) (lf 1564857) (lf 1564857)) (node (lf 130307497435301) (lf 7674539167076483022862) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473761) (lf 792721499374354464) (lf 3473761) (lf 3473761)))) (node (node (node (lf 139271) (lf 1026919680147488820) (lf 8560081975002093977638) (lf 139271)) (node (lf 15637881001) (lf 119855223881782) (lf 15637881001) (lf 15637881001)) (node (lf 1663115) (lf 1130525563401519142) (lf 1663115) (lf 1663115)) (node (lf 62129856913489) (lf 6493992585651732906004) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3288473613) (lf 119855223881733) (lf 8191291218610912624696) (lf 3288473613)) (node (lf 8781442908838841073806) (lf 14362329174) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107619411) (lf 1044959922079203408) (lf 6107619411) (lf 6107619411)) (node (lf 2056379) (lf 738672806287671318) (lf 2056379) (lf 2056379))) (node (node (lf 12416458905) (lf 981879285088993324) (lf 12416458905) (lf 12416458905)) (node (lf 11511025036863824265240) (lf 124803965485068) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332555817037) (lf 8117360102938608271372) (lf 53332555817037) (lf 53332555817037)) (node (lf 3424565) (lf 8560009910810986151962) (lf 3424565) (lf 3424565))) (node (node (lf 11208532131) (lf 7896044232040197341236) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 1022438071759241238) (lf 14161600707) (lf 14161600707)) (node (lf 8781695141208057757862) (lf 7010501416418004992014) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3285391) (lf 936836688792485920) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1253509) (lf 8456159239) (lf 8560145025396877279270) (lf 1253509)) (node (lf 6862972516324592599178) (lf 918836587021303866) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510062301381) (lf 1022421581366280248) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056437) (lf 8191147083631627206676) (lf 2056437) (lf 2056437))) (node (node (lf 1543675923) (lf 126452763705446) (lf 1044942872669356092) (lf 1543675923)) (node (lf 97318524526761) (lf 15436054630) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311441748167) (lf 6493893502061884063756) (lf 119311441748167) (lf 119311441748167)) (node (lf 3416479) (lf 7674638250666331865110) (lf 3416479) (lf 3416479))) (node (node (lf 981886983751221386) (lf 918829986595913774) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178124558541550665754) (lf 1022407284896333838) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523604055) (lf 8117540246923703418892) (lf 8523604055) (lf 8523604055)) (node (lf 3277117) (lf 936833390257602586) (lf 3277117) (lf 3277117))) (node (node (lf 99517413499043) (lf 125356405981236) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026932878649892996) (lf 1130517866014703642) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1049465172316979368) (lf 828740400788733966) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3473789) (lf 7674737335355692335136) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204359) (lf 1026915279751708679) (lf 7969786163542802956324) (lf 1204359)) (node (lf 96218610196643) (lf 98964368916532) (lf 96218610196643) (lf 96218610196643)) (node (lf 5436416069) (lf 1130522264463933472) (lf 5436416069) (lf 5436416069)) (node (lf 2056395) (lf 8117459183229922230286) (lf 2056395) (lf 2056395))) (node (node (lf 11476885643) (lf 14630838362) (lf 7674728336952530599984) (lf 11476885643)) (node (lf 1062946280693907596) (lf 1026922977944174650) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027382927) (lf 138003608223804) (lf 14027382927) (lf 14027382927)) (node (lf 2007221) (lf 8191345242015231868948) (lf 2007221) (lf 2007221))) (node (node (lf 12147925139) (lf 11543167020) (lf 8191345265104976052286) (lf 12147925139)) (node (lf 33538930286629) (lf 119855223930970) (lf 33538930286629) (lf 33538930286629)) (node (lf 12691792317210438467608) (lf 6493947545257412608012) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3326229) (lf 7674701301061115166742) (lf 3326229) (lf 3326229))) (node (node (lf 2214780943) (lf 125356003328046) (lf 2214780943) (lf 2214780943)) (node (lf 69823216705591) (lf 124804502355988) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892579) (lf 7305586271203111387150) (lf 1892579) (lf 1892579)) (node (lf 3211609) (lf 7010501426313609642016) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1351813) (lf 95666572329006) (lf 8117423166527531106340) (lf 1351813)) (node (lf 3825606697) (lf 14630469686) (lf 3825606697) (lf 3825606697)) (node (lf 8560262142083443769540) (lf 1022439172210409508) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906480301) (lf 7010456383720266088468) (lf 15906480301) (lf 15906480301))) (node (node (lf 1171471) (lf 1032199) (lf 1044936275599523896) (lf 1171471)) (node (lf 131403519221927) (lf 112157703012428) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712209) (lf 1044959921273897028) (lf 1712209) (lf 1712209)) (node (lf 2007257) (lf 6789122477532624715798) (lf 2007257) (lf 2007257))) (node (node (lf 3825410069) (lf 918828890305691692) (lf 8560262142076933308496) (lf 3825410069)) (node (lf 1098977826827436180) (lf 126452293828710) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610379350171) (lf 7674584201973245181964) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211559) (lf 8191345243114743496726) (lf 3211559) (lf 3211559))) (node (node (lf 10551960982613844508694) (lf 1035923580263383086) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 12416589985) (lf 1022408384944848918) (lf 12416589985) (lf 12416589985)) (node (lf 8707908163813707907236) (lf 8559982882616152113166) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3391845) (lf 7969786161343779700768) (lf 3391845) (lf 3391845)))) (node (node (node (lf 204817) (lf 98964502642693) (lf 8117396146029278461990) (lf 204817)) (node (lf 3959791659) (lf 1035953265466703926) (lf 3959791659) (lf 3959791659)) (node (lf 51132727140421) (lf 1022421580829409328) (lf 51132727140421) (lf 51132727140421)) (node (lf 13577312605488510992432) (lf 7674584206371291693076) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5436219409) (lf 125351037239303) (lf 8191345261806441168952) (lf 5436219409)) (node (lf 1450033) (lf 14630649946) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 1130525566756962392) (lf 14698569923) (lf 14698569923)) (node (lf 14020088513050675347548) (lf 6789149499130388987926) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269787) (lf 1026915280557473836) (lf 1269787) (lf 1269787)) (node (lf 1405154423310975000) (lf 1130512367516958732) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14832853197) (lf 999876089398919180) (lf 14832853197) (lf 14832853197)) (node (lf 3178809) (lf 8191102050933888303130) (lf 3178809) (lf 3178809))) (node (node (lf 12013854883) (lf 837768495193604148) (lf 12013854883) (lf 12013854883)) (node (lf 11953832472922519257092) (lf 1044959918186889238) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454243941) (lf 747675607495917582) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457393) (lf 1044923081459990560) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1384601) (lf 12483338298) (lf 8191345251910836518950) (lf 1384601)) (node (lf 26941055082509) (lf 125356808634426) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301325) (lf 1022435875017654328) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056439) (lf 8560117993903508357140) (lf 2056439) (lf 2056439))) (node (node (lf 10134659219) (lf 6862972516317008347180) (lf 990906273405468732) (lf 10134659219)) (node (lf 11879702673) (lf 1032316) (lf 11879702673) (lf 11879702673)) (node (lf 122610110881943) (lf 7969633027961332547596) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211529) (lf 8560081966206000955414) (lf 3211529) (lf 3211529))) (node (node (lf 10403094669) (lf 95665028251694) (lf 10403094669) (lf 10403094669)) (node (lf 105015911276699) (lf 124804099702798) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690051153) (lf 5534689832924518449166) (lf 53332690051153) (lf 53332690051153)) (node (lf 3178821) (lf 7969849208440028119066) (lf 3178821) (lf 3178821))) (node (node (lf 125905692598437) (lf 12080627764) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736542807803314182) (lf 1130525562596212762) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 909387) (lf 8117396132835138928654) (lf 909387) (lf 909387)) (node (lf 3383707) (lf 7969930276531855818784) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p33865 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a4634b86310dc31b3437047498fc21d228f0c03d007e2e7c618832318e91b8e36686e2a2c7098c8b146eb8dc2478437550e5a1e2169c872476b8ae21ba237dc6fb0ed54a3e27b8692a51b0c6c349517d807a00fc8be47c3864e1d663e187e10eb11d1e3e087e90e8d4a2e1b28336a51307a461852878462316293cd27900d54a1603592790161497e3f087c28b93192c2e447018fce1c0403544cb8996497c035526180d649840f552838f821fa43fa47e3829a0212390c7eb0e4103b60ab80ec8ce71fcc3f186728e071c0c0355281a4fa045c8d3c79f0e2f1fb438b4ac38ab62b0a384c709234e0bd2497c391125d49fe48d8391126949f62108524a4f701ac0549279a4ce1bfa93bc72d039949d62ac855b155949ce5708aeb0aae2ad2938c14f0255473e8e78708a4df0c2c18689ce8ebb1fa43ae526d8ac206523f2c7e90fca19ca3d0c7e70f411c4e3f58712a4d71a9432584b9096e158c1fc86f10f961722934c39b14d5499e3f68708a4cb0d248eb40ed81da0212406c39307222032931c0ef01092c0e2b38b02a4c31ccc37f47038e06045c3eb871aa4bf1c043f387988e6b1f9c39a525d81ce021292dc15b01090de612f839306f1496692085510c4a138426f826b24af099c018525586320c5c904523d8d5e48f23cec7e90f39494e07880848ee71df43b947cd8fc21f328f3c6d3073e479a3fec6d3061a0e741ba46eb8ffa1dac36786eb0cde0dd2928c6a70aee1ba2927c1a5222d49368c387eea497135c2b28532a4931b4c0b385690a6d491e0b8922ea48b05c48ac52438d4a192c37452418c361a342a8523f88aa189291ec12706a146063d59180a47719543125239886e021291bc6d7229e0e2c8a88317063248328e9d1d300d5453e36b862304e609d48a752358e5a1d8e3f387628f4b1e943b3c7b10ecd48ce26b84eea463191c3d447d58c8e1ba2303c7d50c0d482e36b8691062e0c6490585528fe31b5c2a6869107191bde37b87f0a3f31b44221863723f11bee37d87ef0dc148be36b826f075e0e22916c26f0c491ea636887ab0f52460290ed21d0f39481631f9204a45709a4902c0bb053d1ea63d486e90df6199c3f786de8fff1ffc3d451818da214dc29a85ff240905d636b817508b6460491546ef8d9e1bba915c6d704ea05d41c55229824e3c923dcc6a90dd91eae36687fd10021bec37b87ef0f5648a237cc6f90f71475603591d506bd48a629b85350bf619a436f5227820e04c2912c647231d488e16f83c6a443049c1d382151dc514563ec86608a1f1454341850ea43f193c36786a907521baa90ec7e91005486e22b84530061486636786df23da485e36786a50c961baa2e6c59b0b9948562cf865108221ad42ed5213849609142de52118b3e168c11347ad8df21eb2907c7f30f55483622d920b88b200c2904c451089a00c2903c5df0b951f2e3e58802a40b19b437452038b42168c01847958fc21e52900c65f23ff1fc43f987daa3fb454c3ec51fb8c7e46d28fcc8010dee1eac3fe86fb0fde156c36f86690a6547de32391f58d9e1baa8f9c63b0c4947c60ef822ca3df167431e91b4a3db47843fe47cb8fd21f2a8f5c25d05c20ac28efd1df056147a605d82a0a3cf0c341ba51e584c60c341be46e98d9e1ba28f1c7a923c31ffc3f7474d8fc21d328efc74d0fc220128eec2250ca608a28edc0ff0245476602882250ca6466a8ebc35d00d647563b291d38fae1c0a8e8c041012e11cc05e4341807e09140eb8208866f0cdc33e8340a39f1fb439551cd89b215328e5c10502061a4a1c2c3110709472634286910a1913f627a84fd0d25471e8e38fb504863f128e3c23f04823f4a8e2c03d02a602128e1c1d7040d47061c9915ea37f01441328267044d46f68da86250daa05da8ddc247048a0a6a8dbd1b71fea107c80251b98c7617da163c2c70702077413b51b7884e108c7f751b58dae09a431251b38ca246c62258624a34701448d151af80a2092404251ad847e0d5a8d5c17f1c9100060068001047607aa8d4c5490c49469e3f6874ea34b01f403d806d234708a40178412a343014c2188084a33f05e419f519d830a0cfa399c7ed0e65466e122805103ae08a28ccc2bb232f0144123822a8f17003c001800100d60ff437e876d8fd61e2a393c37d038a1db43f98726a32b1b343b587710df61be43f787ad0a6a14dc33485fb0dcd464e13482a103060e2a8c8c36b06da02128c7c6cf0d520eac378518d887602128c5c0790a55462632a84bca30f1ffc3b551858d9e0c34354837d22d21baa8c1d1750b2146063488552a29b45342a9517fa1ca356c23090e8a2b31b5c8ac51618b321a6c31a9160a2fb0c4419f45bb8b3a16ea8bdc6d5089e15428bcc365067545de0b3837ca2eb454c3d95173824e06fa8b8c3eb006145be36a84d90af211542a5516d8daa13642bc84550aa545ae34c8639072a1b828b2c6cf22d5457e36791650df61fbc8af876d0dee20048b5c6ed0dde199c2fc86e0a2bf0ddc335915ea2d320048b3c7f30ed94596367876b0ffa0ddc33786eca2c70c2c1ba516183d216ba8afc3790bfa1b828aec6d70709456e36787a90f561bec37b87ef10021b7c2fc86e8a2b309a41c447d38c0e20043f987d2a2af0c5c114515587a210ac34e83f2a2a71ffc3fe51518aa21a441c5514f8aa2453626f84e10061) (ReplayFast.packedGroup 6 0x1a54335869706a213cc577821507f24bb457a52f78ca24bda9adc63b26b31a842dd53578d3a4bb2301c6030a654d560488030a6a718e436f53518d62176a9a7c69913f526ee32789baa6670ebc999534d82ce2a0a993c30d264d4d2e188838aa693080c2de53478ac222bc4588a83267e27ec8b58949268b45641dd922aa68718e449e53418f964a5a99fc6d70d661a7c1b2831125620cec0c0838aa67b0c441c3533b8f561bb299cc27507114cde2ee85d4a66b059c1be860524914cce1378384a663097c1c987fca65f02ec31f932d84ca0be414f532b8262489c0848386a6530c3491e5327861227728bcc69f22f14c96311829ea647135c5695233824e1abc9194377861a0dda990d19506ed4c7e0a7812ea63b092411551e3a3c614da98dc07909a54c66188833aa62f11542a55315829604aa989c7170df94c46101930f8c7a170a986c17524160e1a985c63b07e54c2622792f0a60f45d42c9530584d24572981c44f0abe1542980c3110d254bfe40086f70dbd4bf631886970dbd4bee1348384a5f307dc14d52ed8d624bb297bc41109654bd61ea83eea5e70ebc96252f18c7e02ec248515ba2b614cc2fd85ff0dbe47b4374521d859a176a277d21d09dd4bbe8a985330bfe1ba2976c5ed25c14bae3d68534a5c3174c2ec86090ca6484c9708224a5d347b437052e78ca6174a972c1db04094b8e0b89236a5c3075c2de52df86160e4496ec6e1249a0dda96dc24b04494b663fc86dea5af0f7c3bd806aa5ab027425b52d38c760fb42dd46738ce62002968c09901914b3e08392cd829a04aa965c26907154b263aa86fe85e71bfc3aa82f2a58f080c19c52c584de4572961c2ff05fa02123e7c55708861f3a942c55725094b06185837ca57f157495ec6370dbd4aee8f186dea57306642ca52a789ae156c942c4430a6549ae126820ca4b309542fb524b86060c0404251eb805a04aa8f4c107025547962218536a3571bfc3aa82f4a327143c28684dd0255461626c854aa2ef098c1be51638b3a16ec2df86770d420934312828b040912d630b84b4a2a30f44209514d8d9e49aa3f9c03325091fb636a92588fd71b5c8c947278da61c9a04ec04d01391fa62ce92a68fcf1b548a647e18dae45423efc6d322ed1f5e1cf91848b97166c2e547d18da6458a2e4c59b0b9103b612980ec86f31b4c1bc47cf8da2492a3e0c64923d51efe31f91e88f770e6c8f247b98d9e1ee23d8c17b235516a62cc85a883db00dc0f641ef806e07ba0f5c03703d50f8601c83e087bf00e41ef43e380720f8a056c033015902be01980ae815300cc05440ab806602aa058c033016104a60238128823300d408c40c3808a030a10cc0490431086e024821a842f012410b411b806a046a1f2c03907c907c601b81f0843b012410e4117806a045a1ffc04b07fd1006025840087fb012c1fe44038096100a376c6cf0dd91e163f987be8f071f5c3c247418fae1d0239bc7d70e6d1c363eb870c8ea71f5c3a9477d8fce1e0a38cc7e70e311d6e3be875a8e971df43a547978f761e5a394c7bb0e51181e3f086068f4f1f843ef47578fd21d5a3c4c7e90f811dee3bd87888f371dec3e847938ef61e9a3c8c77b0f351e063bd87908ef31ec43e747758f621de23aac7b10ea91d0e3d887428e731ec439c44498fda112239ec7ed0f011c1e3f687748de71fac37947058fd61cf2224c793089101ae383806a8dff1c1403546fd8dfe01aa37ac6fd00d5005e37a8016a56f07942d752078c8a166c90343758da60dd21bec6d306f90dde369837686f71b4c1bd46df8d9a1b7a373c6cd0dcd1b9636686e48de31b3c37845378da214da29cc6d10a7114ce36885328a6b1b4429a45ab8b3216aa2d6c5990b5916be2cc85aea53f168494f5271809e49c2915c63f245547c602891f0a3b309148ec51dd80a24772909c59d2425476e01e91daa44f013c91351cd8daa47321c2c6d70709470e12291c2858f027c163422580a20892113c051044d08a60288228845b0144116441380a6104a115c0510455081e01f8206a2af01448ab454f8daa153a2a6c6d50a990e3636b838c8aa71b542a9454b8daa152a2a8c6d50aa1078e2d181e287b316841ec45db8b3e176a096c04f025904c60278130825f013c09740c9809a032205ec03b0179048e01e81228257013c09545bd8b3a16f22e0c59d0b8117662cf85d88baf167c2eb45d58b3e17522e9c59f0ba5081601f8204841b00fc1064209807e0822105c03f04150fc602083f087df01041f743f580820fd21f9c04107e50fde02083f6870f1b5c1c343898dae0e221c5c6d7071545ae366916a8b7f16742df45c38b3a170a010c03f0041490636a9240a4230144908515580824552379c6f3002d4ad606d80df1f950276064809b013a189208ac06b022a1c5c37f52b3882616841eb8692a563187413a82730d264abe26d84dd00614ab630e92aca503050401c9280a55b186c0519202a55706540c780930179172e32585caa55318d40f48284a54f168c30e820905394a962cc859b166d4a8e7f885a71f454a86134817b053d4a7e217843507b14a767d28e5306463f42010c071004208227a6cdc91d8a06ac7a6529b9ea63b340d58dce8df71b3437d5299a2a61ef294bc59b0c9a1ab494b529587464a5294bc2150b954a5632786eb8d9a1baa949c13f23ad)) (q (ReplayFast.packedGroup 6 0x2e9aa56cba509d22e42a55c0f9250152a6667865b18d552162ce85a32909529e63d8c7908c22d52a52c5a71829528e0258047179d5286340868d0a26126c2885493a9423084a498c1ca94352842c7858d19b15286667858b1995527e2ce85a304a20822a4ec4d70a691fa62ce85a107e501d603a807b01d603c43f447798ef21bfaa4dc59f0b4213ec209475585561d52a4cc477292f10cc1f8549586922ee2a49c5891831520601e9480a92310cc1f9548f80d61dec1f2548d886603ac23d84d2a91716742cf8af315fa177c57c54898b3a167c03980710bed238661785a718f1237e2ce859f11be23842ef88e4a7ef03ac9fb52c9a5920baaa43c34105a952161278208a90730246018323172552060808093240551fe2ce859f28fb020403f85f6a8f705bc0b58030a6931a849a44a8b8ae2159c5454a89951215ac54947a586ba1e942905479868251bca3bc63d0b7551d61e883f2a8e71cac38b8118a8e3092411451db8292476aa37c1d70409413e157904ea8db0c5c139915ca5b7176c96d85d2a8d7170c12885baa8d318ec1f585c2a8cf18fc15053678d624d9c34954659abe40e413f9096a8c71aec3608692a46f05c42af9236a8c3038c968520b8d22482aa2fc62304e609d43f3545d8d5247d2a2dc44f0a9551660158208a2b71a9c26b915aa8af4ba4374515b8ab2456aa2ac1b71b89514e0a5812ca8a31a4429d8547229e0e32a27c14d025d51363fb87a70cb9512e03c812aa417154c22d920a8a1b104435a850c8ed71a9c3b554498a8e48da93bc70124ed511e31e829ea367167c8d947978ee620248fa42ef8482035c054879705dd1f1606b82eb01521e5e933874e8b5316a423387970f895116128820ca88710dc1fb54418bda1b2aa1fc6470c5a130432e543d84be0dd2a1dc1d7044945ce1d59172a8731a1419c5437840618f414d54358f0a1f6aa19c315023e0ceaa18c63b0916124c2dd80eb0bea17cc042542f85460a7c0fb826b006150b634186caa8571a641c886e0a85347f437452b787b64adaa13c30702be0df2a12c4d926054d2631e9348a84725144a185591295508626980e70979507e19181eaa83b042c0848692a6c3112c32a9360a83700ac98a5419a80a1bd2a0bc0f7023150569a885f6892b1254307848c88eb122423a8624a8270c5c139838aa8230464a07c357281b1d9c38e540b882e0f2c08b93f107bd50262e38218a80f18f42de51b187e60fbc31d91b0a80b1c1410b82a50191500e2d8847907e15006308862309214ffe21d84d2a7fb0cc409151b98862173c8dc91b089771e0439244b5896a12ea419c04b008e3cca3aac6ff0eaa0bba417c84310660e7c41753e1a7c21cc29fdc3df0ef61c429fcc0f109a54fde23f84d2a7eb4fac26953098abe4c229f9c6090c2e12429b0c63f26c14fc63bd871ea40318ac90053ef883a1c029f6c60f0c460a6a9f5c471090218929f4c14927cf03fc09553e5828203dc2748128a7c7112c24853e18e0a08629efc0e1274d4f762da83f2a7b7043434953d981ee045a9ebc69327ab076c10453cf80c601a420a93ce8e1f019c031806903d61ce438e870f27a7046400580a8a793019c031800d00224f229e8c4e50a554f3e1f983ef0b4a11740f687350e1602c29e6c7390e1d4f2e39a870b01514f26054937f022d4f1e07c8116a78b0f441f753c380c601a41558089043202b4933873ea783042c09853bf8e2e045a9ded3b702354eee10d93b98e0a1cc29dbc7390e394ed61a481d504354ece1e891510bda0fca9d8c08901854ebe8fa93ada2d20dd29d5c24d0411480690086dea753093c103533b8ab2159c99d5239808248e2265c4250b1e037426553a7812202f29d2cae70ab22b729d1c4d90a214e8688390fd0b0e3f629cfc56b0ae22c6a337c66f06e9325664f858319294e7606880cf1f794e6e06e80d31b81397601a8039006e39729ccc23304394e5e2128cd68bd71bfc3bc85eaa72b135c57153939f8242bc2c790a8a7231a9490b87cb0b914e3e34286910a214e3613182b2a2a310ac8a8538983aa07aa58ac291040d2c0e58a8b0316114d3e34b92188fd71fac57452ed8dde45d42ca47eba5da157c29d853f245e291c57e83ab0f72200c400875d0dee4e3457d87eb269e4afc55947eb863a4e243f586b10cd62bd44d1935f15a54e362bc92ec8fd715543f586dea7171acc9c4c6d706221a7c1c5861d0d254e1e0a5812ea70b194431253838356371a9c0c38d063204c29bfc70d0e354df68e987a30a414dee958915ca6f318dc3725377820e04b29bac66d0bfe14ca9b9c8070ff21bbc37685f90cce1b7a9b5c127069d1ebe3d787ad0ee6201c9b553718ca21ad420885d2a6df07a434d85aa8f730eac3dc536d875a1bb29b5c3a50dde1bb4300866f06f94da61d693688fa30e443e853698c9e1bba9b3c6bd0ba54d96132829ea6c7099416c536184ca18929a1c0d501612b160b3837a93d718dc9a1495f8c6218e44af493d84060cfa3f5c63713d60c4431386370c6218e449e8ac504061faa976d2ed15f54d7e10a923ca6bb1d449a6c76306bd4bb69768adea58f1a8496353478dbe47b437652eda5da291c57e83ab0d5215549a6933aa6474ac41c552ed86de291c57e83ab0d52155499d86ed02be200c400875d0f3a1bdc917934713464c8c569915b024e) (q (ReplayFast.packedGroup 6 0xf7a8e7c0e525a13c4630c8623097934368e781cc80cf019c78884231e3a108468653c38c12186414d472f8ea61cba8c6c4790b620fda789c6b30a2d019e0338f13083a3c7420d8d0d8d863c5a5e3c0eb2ad1019eacc80671d52126c24f8f1b03663662034c2552319019eacf8d0d00ce38cc034954e8b73028404f862481db125c3124069882a0f44acc8bc5178e16e40348f1708523c74a01849d02023b5c029804108de189404f803103a6099c13695a71de209fc1e885b9279e3b5a034c10107a2014c020815507de51d4a94852b024611bc23c84f70d421a4c24e83132b221892033d59f1a1a564c78e84291e2e4f24acc85b91dae014c020806700c601a420a95951d820564ace873f2a9e1174ad0870b0e32045c08d801106463c0407691af1de23b8413f952f0bc24f0c10c8d99054a4b42acec06700c610549338717022e046c005832301523c0413f80ed1de15656ace9598a7930f44acc85b91dae03c4778827f27924f3aac9d59f0226568c68695990b723b5c1e88053008210545e38bc5093a564ca018625013e00c40e9826704da553c23b95a71de209fc38783231e02565412b923902ae0652ad3c0f12b4b095418255a3892e5662ac9c3d12b321274acf8d0d00822f1c5e2802b2a9e1174ac9846f08f21892ac9c05300ce564c38d870d2b43559c24f8d98ab3f56640bd8ec12b3b126c24f959b9e36069c6cc55999e2a109478b84270d863c72acbc313006116e61e885b91e2a109c9ee8f1c8b730f449ee8f1d08523c5c24d8f1b082a54a4a3a85b900a601045e38bc5093a127c8d88d9903b25664018809f2b2d56665e38bc5021e565e0d98ea8ab2b03bc0ca5593a78e045c75480f52b23027c018558f8c6e110c2ad8466a4c7052c93153018dae4c028dad2cb236a56360b681692405562e072809cab1347fc33042db849e0a62169c2db0c320b4aac3c649056556166b38d0105823562ac1c8090ddd56061889178aaf715dcabd55058296541409684e10a9555fe0fc81e2a6174c2c248448d891a124431d9474a2ab480c8aa83d10d260c5c018557d8faa45d42cb5505829654149bb8550aaf71ee48b995798e52201aabbc62b285555d613580a2aae7098c3eb55718d0619ecab7c3c30d954f6609a93d8aadb0f448d8556ba4ce5522568c5a715a155a623d80bc8ef311ec1f745e98ef217a29edd52b0825043e08793daaacf022406680aaaacb18ec2de5563851e1892ab0c1d5042d006e00f801b02aa10e4042555f885e0212aaec7910991556e84783472105556635f86b928394fee045954aa77f11849fd954a8f3f0c8c1af42a38e3a1d9c1af42998532184415144bb825212ec20045218a424efc3cf54738b1e51cc0e655578b9e08a2aaac48b24e5554e21b83f2aaa30814a3b8208aa9f0f4421583eeaa9b10d4295554b81b211840555549811602aaaa3c41907f9551612b8084aa87183c25e55418e560732a9fc3cb09d60ff2a9ec0ff025954ee12891a0a7df012c9f755398d3e0c4427e55378036007c042433383b60c6a00cc019003a0212195c33306561a4a9e9d26727a55036a06811aaa6b1194055553387a60fc2a98c04b07964b5aa97c06904fe4f240f687350e6e1c2c38d80a90016045a19ac32b04110cb6091832d066a1a4aa96d1512a5719442ea55298a021ac48a84097827a4f1a04ac095012e1892a93c439029e13fc2955525806a0734395872d0e2e1c040028116a7bb10dc9ee546f848a51baa91c07b010602f401483ee8e0700d438155218796171c1ff551f88fa546a056c08908c202b29d3c481274d547624c84a50c49546e21c84d2aa33105c1e583fd07be1cf43c65517896a112c25993f329af1954a6b527587aa0fd2939d27524e62b642ae8aaaa4eb49d49395515894e12bc312551385720b1431253cd81d611c404b80bc815f02bc9e69388aa2303e41918118aa1f09fc05654e1846a53821abc6ff0ece0d5aa86c049083a171c37f950b8e86086aa84c3f3005a048aa83c02f0411469e0a08117234e147aa82c507021604b2a81c10724e1462e03e918aaa0311542a854ff844e53f601380c8a9f708c40ea81eea9f3095c12785bca31b03c48c647c9972e171c5d247858b561e143e454f796c2163c5b1435982860d62654cca90b1e3292a7ac099240553ce5fc858f17e953ae30e94eaa4cb32cc5ac8c7718922f2c121803301aa050c93254f198f6163c63f54efa99230bc63a8325173953b60678b84a9d70a84a67829ea9d3196c60c54e79726050460e54e588c2036405854e3864204fc08c54e1868a0d5a3bbc70d0eed530e0889202a983530465f841f19ad4a1ea6192871881537e1929388a9bb051409e8baaa9b746ec11454d981c2535e04880c8a9ab00fc01d82a0a9a70354a68c08b0151533e2ce85a32755533606f80d11709532e19289f6a99353245cf831f1729532619083231861531e6238321172d5316649858f192d530e11e8237185553062138423196d49860ea9260a97f11843f954bd81aa03745b054bb8e021bf438593d38e2e4f4aa5cc48507e952de1989484a96b335c2c78ce0a96701240228b788eab196c3aa54b1a96231cc1198c58a963090411b8c4291bf012446f8c58a93710bca4d4cd399a6307461285831831334ea588ccb0b0a334aa58c58f0b0e3372a57cbab0b1e) (ReplayFast.packedGroup 6 0x5abe1d2943cad5b0e4c4ae56aba2de05f48b656a98abe45bab53c619053d516e2af945aad4b0fac1ec56a382de116c2a956a18c324812b4fc64b0b994a561c9825f0c724a52ae8c55f2ba15a763148606ad37063c0ca809302ed5a661d087d0ad2f091c182495f92be1b7ab4ac6790b3a470c19c569382e24b2ab48c34105ad5a3e07392d0ad1b097c3fe568b82e245b2b44c4110d6a194496d47d38c961f4ab43cfb91de6067c6f556858ff24af23d7c1670aea1ebc29a4b018aee2c02b41c2150b9958be920962f0aa15a0633d8516acff02ec0c8567d82e24cf2b3dc44f0abe4c0c920962f89be1384b178624acf33854791819f1fd159de225848eaceb09949025673862209a48da87bf03ee56c2b38c43307ed429e2c690a6881f103c96d4de7833e379ab37d61d092559b621a83f6acd70a640c58336acd313849815667889e1242b32c15302451d6e3ad87faacc7186c34956618b3a47cab2fc6b30d3e0c44958934aa41b0c4c906565d8d56481ab2dd5970d25596622a854eacaf196c89156558d664e8ab29c5a707c15946a9c84b2ac9f1a74a35542d8cf650b2b26c4270e01592e32a84b8a6d71abc9b55649881a591e35885d2ac8b19f434286caac8718eca97564183563892b1fc1712b9558f610a87c0ac7709b40f156398c7a16fab1bc4c301aa1984b1ac5ff08d558ce31d85baac6303e408c40178e86005a946c02d005e4a32b17c27104da00c2b16c45b08b2565c01881f7067158ae35d832ca9f302eca009204927b136434946a18d424c449a48203127a4b1ca7c8437053202dc8e25629805e0faca35523f8caa48fab13c3f30929589632a84b2a66f1d343d382b10cbe083c99b55cd86265732b11c1010245588621a83eeac3f40446e981b91da1573613395ccac3b183c31182a0ac3709b411181e2ac331254215848cac2f00fc01d8298ac2b05dc0808194ac27069c6f55611a6224d2421b83ee958f18b43148ac6ac1f00b40bb560d821e05da49ec6a11279582e14c817f066d58267e096079be2067c77d560581d202f2b01cfc31e8a06bc75e4ec583ee0a826e4cdc903723b126e2cdc51d8206e47ee559b9b9e3b340dc900c9c1b566c0d1819f1c1958067008fd11d7e06e46e14e019c023c2c0d38d96abff38ac72981b91b0157f669b8cf103723422afdc1971e05517e0d38d94a41709bc1c45171a8be482c1c544878d4245c2239c473090e1892a1ad4350cbd57e621a83f2abef192432f55f58bda57ce35885d4abe3065407492aaabdf382c7ed819f1e3145c631d85bb22e216f21e9c3d307dd5576aae806aabdb1a742f693572bd716f42e0842b07a218ec1f745e9884e17a2af4c1550245103e029840f0061579e2ef8b40abcb12fc24a55e38caa0b5296ac6190c3a188c96a51eb810247aaaf0c6530446078ca2285d48fe31fc4311854eabbf47249388516a2e307ec8b8546b8b8651ac10254398cea50e297cc26725f157761ce8a4aabb7497c3d385ab04fa197aaecd44f025e052419d55d78c621a5c2d5520d8d220c549068552abab574ca3d854d0a9e138422d8030aba7137c22c854aaba3113c05d95cf8c7e124a8f1c4430ab6478c97e55cd83ee078aae5c3112595571eae386910a95572619b93ed053205fc2a855c78a9e152c33d84df067207dca3d47fd8dc249343fe55c5a2ce0df2ae1c2690535570612e92a8ab7f1b848f687b8a75745ac8f69368a52f18fca3393ab053d1e1631485df0f0a4a5aadec39504ba0b848b592a92b5f1d2c3fd52e9a5d247d23e8d42b249a1f4294bc5df252d50f6185838f2879549609e95248f4b051c3d253f581d64fd2a18c69d286146e612591b8a6471b5c991537b8dae4dea8a6c59b22991f4e36787d28143187c05052ff8c564bfaab6c62b2b5d54e6215956c8a4305042905531882e54c2057c231015d543611b950c865b054c19653678b3e4d9aa08c13f2821132e0a284caa5631b5c95852b380a64aca3cbc6a90f2d2a2e36b953895132a2c54451738aee45caa24c53b289156ce18695b2a8bb191ca2e5263809e498a16dc25305b5544609f9510aa1f035ca87552188465482056c0d30159537e11894deab7704f408b55b98276505aa04c2372811507e11d941ea76710dc9d947eb8ac61faaadbc56f0f71500e1289402a31b10ec8c653a781c24e9a19ac24f066954f60a4953caaaf092caab538984624e2203ac60b00e953ae30594eaa7fb054c9fe53b1819a4ec258ac24d16294e76069939ca737037c9cd49eb8c5627aa4afc62b12bd172e35285ca8b931a942e447bb8da61eeaa6bc0e129ad50ee122943aa8eb10aca3a55b5886a1fa2988c6a1262147660eb91d8a38700fc8e14797873e1e5c8f355b384be0e7c1ba47d38b361f4c90b40a1821e02840bb4e01833e068c70052ffa5fe5172acbc3152b2d56c6904925502d20e2aad7d2e928b9495e05d859d089e1fb4249862502d605bc1f59256ab5b1a8410187bf28d209ac1338031062a047c19f55ab889e157c2a755a995d618ac57453af8bf217f49d755a3a52e2b9a92dc25324b5568632985d6ab3f0fc401480bcab3b0934102559987de55941f955958caa4b42ac9c04702761c029acc20526b2081aac8c2370b4e55a60ea81ecaa5f1a742de55298caa12daa01c5b504114f3e0a38700a79300e43be87010012)))) (q (q (ReplayFast.packedGroup 6 0x5eee6018c09063e3032bdac60b0c3a0a6cbda8c72af73316c617827f16a95ede11d823f18595ed633c868f067232246208ca1063e09f448d57b38b3e16842818412af6330ac2d38c4aaf5f157455b57ad872a4a22bd5d16b285624d2bd4d58d07155296a528c02af4f531460657a58aae2ca2af3d5e716795e8e347975d0c3a167430585a30cf20ce4a199765240602cc14f4965967a07a44b2579b8b3a167cbcd57a186465042bcfc68f0cf20cea561c037047649da55ecabd0ab22b0a55ecb1f0aba2af29d6c61b0c164eb2bcac5a30b425e52bcec6490c8a26fabcdca190bbe2872193c30b07220c9abccc18909155e5e03e807b0bed5e56a3d9240af2715945915791849a081aa54d4a919cd53a661494e9180d5e3e14f8206af1b30f42d38cbaaf1750cc0599202a9eb041ca7a569f86420c8c81b434d86120d3292ec43924b91f2e92187cb2d3d5bfe31e85ed2a5d550e3049542a57b1564b7f9285a41e1bdc942866925795e26039806f0a555e1e2ef8a80af0b10bc21c84b2af0740442e38ffaaa7700fca9d5781809e014c28b55df8d0a577abbfc5831fc95df6a89809ca6db0e949b6916922ed03b624e80ecaabf014caaf4727861a1c9abbdc14d26ed479e400916710061d5c402874924be18d412f830b071e1a6c0f4936f23ce0a141939747065216bc211824125255de632786eaaeef094c18252bd8ab64af2bbac39528ad4ca61ce9328a673032496893388fbf066470b4771849a0c12378c57109ae1dc43ef837d10021804378564b8896592abb9d2170f96172abb8c42d08255dbe33586e0acb71a7c36a861b08b6596ab31c6d52cc6154abb6c6a50de11ff631c87fcad3b1664b4e53ad816a124a37dc6fb06f511b607593fe88d311b42fd8468a46b02dc14c51f5a46a0732375c6eb23ea19ac9d651f5a3ea199c37555b3872656cabb5c39f28b95da631586e0aecf1a7ca1d822504920ce2bb2c251040d09ce18b82730719360e719819f1b055d8e7028fd5033e3c3abb0cef1033e37a26fbcdf7033e3c023b5c3eb092517fe8a987ff09ae15c42ff876aaebf024c018534f8c624d3a49ec6d512795d7634f803f007a0cf2badc58722291a8631e86a0aeb308e417587510e6a1c04babc00703d54eee0ea93bb271149860249260958b059c56286710a6959be0f296f8a49b18fcb37437987260de49269290aeab126c1ec5753950e5d461c9894cae9f1fbc948574da6e22b5a974c3a507264ba2ba5c57515b15d262ba857715995d1e14480d705094bbe3ff92eeae8b102c25957438c8e193c4d15741a23e0694712573f874a289a337c3a50cdd5cf62b79368ae77060c24553af87264ebab9cc3a30ddd19be37786ed0c0219ba872d0e5205d5cde39b876485cb0b942618660ae6b191c377558784ba0b84ac347fd84be0e4c3fe4727824e1c9a953c573254d5cce2ef96fcae631aa49d7572f80960124b4f572d8816145ab95c62b0dbe1fbc8a9856f0fa95ca607180c8ad9b47f48fa52518c8e4942b06c42f08254aee35986ca8c6f18dc2ab866d0cce4aec94253738aae47e49b986ed0f5a19b4b6652d98b7258323d5c7ab23024cec37787ad0cce17e496c5727820e5c9604c8176aa8b10ecaa257238ad61a9c3ea57218ab24bf2b8fc1e106355c762199420ae3709b491f57198af612ca930c23124c104be097812b0d665072b8bc43500820134072925aae2b0c641c65713828203e408a523b84de48eab1ad6350cb95a163d69684a507575c94192fcae231084212958eae1f03dc38141ef846207bab4ac68f2d29594e2119652ac5318ecb14515b8ace456ab4fc6a52d3d2b1e3158ac6a6df18d49b7433583b60cd2a0cc049283145560299154ae130d84b84480985f22022b86c4430aae11aa3e1c63526de07a43e1570b827a1c0ab84c251066d5c1e1c78964ae0b077411652db881a4b6ab81c199271958de06d9636ae030c341ce819706f95a86b0b86d50abe5a82998c63926615bfe3da8590adfb191432e56fb873625cab7cc0bb05315bde1e883f08fbf459c90787deadeb13043168660ade7191c32e56f18c5a24fab77c4a10c495bb62258492add711542a956e98ace15649a3523f8daa48fab73c6d508aa48fc2a8816b24055b960938910adc7110c2ab92488c2f185c24956e18da6193c1318606adbf1b4c12f862f0c0d1f7e29c86050fbd2026132829a8ee31dcc40487710f5a135c2b886f10bff17fc29c56cd8ace4a120f7c1d527c207ba9d7c30d073e4ebc37096cd2d9d5b7603b81212be15b6e13282d6adb312a431256d785160a4c31256d5820257a2ab9c64f2ae55b4e05a845109215b4631d92092da200c2a23c269288d5b461f5848aad9f4ebc97456cd8fde18048c391e6ad8f098cb6356cb861a0df2b60c01f2d815b260848130ad8f5b1c1ba533187264cc4b63d24d0dcd59ae091807f04115726b3595c8ad435a8492b56698262489cb3456c584ce500ab3fc55f2cfd5b0e31586dead8301bc09156bf84a64712b5ec07906095aee20583d882e70c640b98386a86f0be4a1b52e18b76553c97046038fea1fbc3f287ff0c055ae61d58a2aad6f0e5497456b58c8e4bfa954c4d90af24aa48b6543784ca50dab59c25f0fbd5ac618c8386a5531ad4208850d2a06145a3a3c74725511d660f4936f0eb20ca294cd2990b5d) (ReplayFast.packedGroup 6 0x4f7a43cc13d023121d69598cb490cb08d41a482168fbb033c06d8b7a8f1321940cb819916e105260a4878911ee21d41cc861d0c160e741d3898d10f21f7417c829a8fbb05241cc887511ee1e241d3839d131a21e42cf8a8113be16745118b3f126a07a4be787dc94470e7455048f782920e6430e868f22b921e6309861d0b3e466ca6782d490eb21e42cf85a3045a05243c48875068a0d1c5df804f11ee310c62348f78f120e9c0a448759446079430e814907320e142cf85a310f208b459f8789188a5f9443a88f72f8921d643c859f0c3a05241cc83850f12168c1168b3f188a5f9459c97db10e92ce62cf88790b4608b459f8c452fa25e8a511cb3f0d1e19e419c487982920e6459f86130c3a1a3c2cf867910f20b548cd833890f305241cc8b3f05f2184c30e868f0cf25a5419c97c505a921d6644834518b11f766178c41068a1e14615478994d221d459c859f14ce21e44c1864d0b3a298c535863105be2cfc34786790bbe197c3ee87db0f121bdcaeb929103ca0ce4be5487990ea2cfc347867905f2249cbe28b3906725f2c2ce8a63167e1a3c33c8339233121d65348a6b0b3e299c2ce8a630bbe21e443a8c7302920e64309861d05aa3164154898290f3167c8cd8a2290eb2cec53541498b3e0524533887510f216745318a6b14ba29a42ef91e11892079494185550ab25e5452b51e182922974535887510f21b0ca3f8b3b07760f140348ca99952304259dcb3b144716745318b3f0c3a1a3c30586791445466694489d0967721e459f97a3293d288e14d8339124e5eb44e84a1d8b3e168c123822891f323e46044865977206ac5ba4861807a168c2d08099020200c242fc62b0c622cea420c08b0f89209e0b385690ab24c823c2c59f0b461786125822882931e14413884119162cfc63a8a1d029217848f097a88bc32cfc2f08c75143a2184bd445e18d1e31d42cf867906720cec8cd886482932cfc34786790bc22f140a493e9067505260a485e1178a277c1dd8c5d10be036c606814b270e04ac0838beb22da525242fcb3f18ea05242f08bc50776317411f8a230b3a2864318869713be217c3a8968d05d5217e59f8c750776317411f93e9173e04fc9a645e182922cfc63a868f0b3a167c2d18679008e0d2409c8c47045208b41669199233608bc1258b7f18ba0ce465080d110be2864bcd85e105e5052659f8c75143a167c2d183550292311c114822d059a46648cd807f16fe317461894ef27ce2f140d58beb29022d5c13f80890f89052659f8c75063a16742d18349178a50d4095807f02920824a645435863a2cfc63a86810b3a168c33c80ff2992527c1048ca10106171c64897b30d95287602780512915210650e87850d1e2104979943513fd52560b38a0ea86b2a1c1c88afe9083187434789c312e60e444c68841071546d68da8aa72e0e288a624cb3f19660eecbda4a1d8f0a2cfc347867906722874621c679167e1a3c19c8c432f8a31242cf8679167e1a3c19c919b2eba184c30e97a92866263490180c705ad2f3e5df8bdf0b8e2f3a624cc432ea22bfa621c679167e1a3c19c81e50c3a182c47b829f17971a3cbae86792f1523de2ce859f05be0be44dc89c313825f6c318979d11ed28762cf919b0c2618742ce85a300e20134422820705f20b5a4b2cc7718920d245e548f9a92a301247bd4352bad21969f4948a904f167c57c4785943a167c2d182a5045a167447b821518920eec4138aa1154e259434b81e50f0a2a92413cc4718861874347838b10ca23e45a88281104d23e66238b3f188a1a3c2ce85a30cf223e40bf833b0416246c13e8c2a90cb1a3c30e838b167e3114305827929aa0a7c47c868f0c3a0e2c59f867910ca05fc98c48f982fe531a47bca1d0b3e23e447b97a91501522e5e28349188d2ce630e868f0776457250eca1d06de167c2d182a5045a0854bef4a1da916167c2d182a5045a167459c8b410c621f4450e97e10b3e5f22bf0c59f11f22cfc62c8c4907765e8a4b2cc2b167e1874347859d0c1619e4623829b06722592befc3b118912cfebea83b72fce5f7cbf1839b167e3122befd7df0d1e18741db915d0b3a167c5508a812f9f177c5524b3fafce1a3c30e83b722ba184c1e097d505aa167cbf197e519165f8cbf382150b3e184c1e0861d2faa0edc16a868f22ba5f84bef8b3f06ca5f3c1c8979aafcf5f7c2ce859f14c6299c2ef8a68afcb0e6cbf057e3afbe184c1e0861d2faa0edc16a97daafc32a0410a898cafbf1a3c30e83b722ba184c1e097d505aa1b1462c8ca118e632cc154898d13060dcc1a58c01259e2f7abeed78715415f6e2ce859f137e27042ef89b88f931f245d94cd799ae3302becd7d9182d4e5e9cb8429084e332a9cbd39719c152662ce85a12931335e66b85c7189d5f6660285c718515f5e211842919715f562cf85a328e15f4e65a85a718695f4643c88f9042a2112be7c59d0b3e579abe6d4a518515ea630e868f2f515beeb7d89deaf9729ac4e8839114615f2657c821514955f1e1c98a86af8b16742d19790af8730e45a7846118655f065ad8463196d49fe603827d181925968da8965144546d693f83950726277a432c6130c361a3c30589df10ca46d448d57bf96ae323c2308c92af7b2af459a484190822114ac6482b969a301c13f8c02904f20ac413958c976f2edc5b9819f17c1)) (q (ReplayFast.packedGroup 6 0x55c65d875517e214bc30d868d0a9601dc5d1861d0d1e061460a8c8f071616044668a93163a0e441b983931412328c4aa83b717951d5603b8ba30e462e0465e8179034e3052391c04d10c1100e2cf85a12ee1055e03b8ba302ae061c60a4157997a055c0ce8bf082af01dc0c08ba280ef01dc0ab8c79022608fc11d8c61144630ca03bc403196e055c63c813f00ee2f3407b8b3b02321c6c391873710e91c8e07b8047196e055c63c813f006a167c2d087150e361c848e984152982106465a841309ca04a41a48785189501de2018cb702ae31e409f8035009e1c8c59c871b23c201dc5c080450dfa1ccc3aa8c330646544408c8bf101ea00440f58c4311ee2d6a621c5a30b4200ecbaf4755880632dc8f0872302ae01dc5c081130d1e19e419d81570226288c630804518f204fc01a859d0b460d04a4f820b189632fc13c875480ef2ce438d804f02ae31e409f8077186600fca7a8bf101f2310c08c407796721c6c03b8c61080632dc8f08723009e055c63c813f006a0c8ca88811917e2001400894f50dfa00ec3998b5b04fe07aa03bc04f02ae31e409f8113144630cc191951102322fc407a94f500ee04aa8f0c0df01ba31841e28c149673100c65b8737167221d606f80d310ea31845c08c4b235f091c65cc2bd24212ce62018cb70e46055c63c813f006a1a0433c91d3009632d459c842f08621b2a59cc035080632dc391815718f204fc8e980451702012c65a97b3095a32e465e85830092312c0ab8c790b3a2ce41a08c330646214259cc1130d1e167c33c919b06791c8e20a842508322ce465c440388062fc407c815718f204fc59d81190e3a1d9c391815718f204fc1af4c498116035c0544b3b82ae310c63c440382ae31e4621815702261a3c33c840316b62cec619833d191e53ac141890e9677100c0ab81130c3a167430585a314462cec14f820a8807100c0bd8c148807100c06a80cf16b62e0401d804d094653d465e81a31799100e0ab8c790e46100c621c321191d1c8e2ce859f045e090c65f843b0bed100e3918ca308061d4462183bb02ae044c3478679067a30cc6308c49191e09f44874c498c3a182c14d4c4382ae044c2ce85a31446318459d820b068209e403a8c4b05d60a9415592d117012cee0ab81132f3d100e0ab8c79027e1c6408d41578806055c60a83b719461c8e0d481a5197a128c5c045a98c6616a20adc0890151055e3918c6102ae100c0ad92670c361a34305817b02fa323c5ad849319760a0406b80a901122e0425188798a9649ca391c15702b61c5c2ce85a30e462d6c01d8093162a30cc647832502f6305409e811901ea03dc901804f17991c8e0ad92670e4621e45c08089015209e4be288f7186521e6391887902b6312461983bf182a04f49e988f78506323a391c0d50e4521e618e948511ed132e16092d082af132c60a815b24ce2fc40ab8b5b10f20efc630487981ae21e4a6844cb97e204f4621415797e2132c59d8c6102ae310e64780f902b61c5c08c831d064a5214619415782ae100c075803b02b61ccc0a0813519722f3421c91af24c6312c1278c33191e09f4a6f4b3b880600ec07c815b0e2e094c59d8119028204d465c8bcd0872498a59dc5a30b3a2c5447bcc33064a323a265cc1517e2132c0cc8b80899730545f884030946067465e440388063184bea8c4b006a012411988f7182a32dc62184cb0d8e32e247bc40318c2056c39997d5189621d4933861b0c1623dc5ad817b031232ec245924124e523de052887929a202c45f897c102fa32ea43cc59d0b4609e413f93a91865100e0ad87332faa312c43a926708062e0443c8b5b011202a413c97c511ee30ca43cc5a30b3a2c5461997d51896056c3998717191e0c94a6f827910f2024c5f880f9023204f439148798c36182cb02848b030606245f88c1501f221e2201c15b0e665f5462588750e2e01346248c330806305409e8b3b0076024490180f5191e4666192811896775f54625815b0e6621d46248b3b18653126026825302b6499c2ce85a3007e52141038b15063a09e45ad93d329a204d45f894f51799100e0ad87332faa312c619840316772d6c47bcc8f0506537a201c8f70806323a43accb70b3a168c06f80d301b203746308b8116b6305458a88f7191e30cc201c27929bd056ebea80351896012459d8bcd026a312443a86fd02b6478465b415b98962cec5e68135189200d402488750dfa100c0ad8b5b01ae03548cc44038f1a10e4216843b197232d465f84e90b8e100a8f0c0df01ba46666308723877e30520adc03b18962cec5e68135189200d4024872310ea1bf408986810d1a1a3c343859f0cf2056c65c94a1256632d49f2834b19460ecc63080db01a230545c0804d012205eca61415b98962cec5e68135189200d4024872310ea1bf40ad93d101ee04d4094834b19460ecc8f08c6090eb2f348cc88750d9232fc20e8cb50936127c65e81b9170121d620a86810d1e1a1c2cf86791972106ca508874a333466465b5289804a04aa8f0c0db076a30528ccc42529821b2465c4c438cb6310a59dcc4b078231841198049006a1b1465f8b3b23c21bf406d9198a3c304f48ccc3c31829312611b8c438d8a32fa59fc049046e1bf21adc35b2e6e07aa59dc4152fae107459cd7b31969288e34786790676533a08ac0f7022923de30d860b2f32) (q (ReplayFast.packedGroup 6 0x171cbd847dd8d520c3437844cd812213243c584a3099a1f740ce8c008fbb168c264859d162a0244251849f099a032c0ce91af00ca1874347859f17ce2f945f9952103aa1e442e3878f071a2fb4540874302920e8ca04479185820322266c4c9019613345fe478b88763052266c19b01920b0465744c981b647843ee80dd18ce13240d184a318dd13265e08b3909462fa40ce8c6e81ff2e3c2518cea80ef2e0ca4d8b8a80cb01dcada80771796323c264806519c208dcbea8c5080cb01dc5e6859d0b4252e42648791046e13346478077179a526407f878b189e163c032478bafaa323a032c06500c208bc2ce85a32faa2e5c5a89287290a081c18e82790f151e4626684c900ca01841178c8f00ee2f34a4c80ff0b3a168ca5a8bb319725214103831d04f24d345b6878ba7a65502265c0e5099513362648c8f296e32e2264cc8f00ee2f34a4c939701fe16742d084c91996338406e8b810f1652e41fa8b63030211745fc95490e221e44266865b078231a23c5c4c916b6330c5c080ff00ee2f34a4c8ccb01ba3384a6e8bab006a4fbc3c54b8180ee1674a3a8c8f06a64d3463c84c916c603fc03b8bcd2932332c06e939726aa2e0422e87e919762fe40cb954917aa1c2c38093e929b932ee03b8bcd29324e5c264934d16c6323c1a98c7926aa2e0422e80ff199603742ce85a301060604a6e86fd24ce02c413c820718760a0ca6244c9991e01dc5e6949901fe13242c78cbb01b60f046334cbb81fe13246478077179a52649cb8b5b26aa05142ce85a1197600d437e92670e2e0fd403b8bcd293203fc2c7845d090a2d84055800b2b7532ee07f84c90b1e323c03b8bcd29324e5c5ad9355028a0d4c2ce85a129720fd49488c7916c21174ab586fc899301dc2ce85a119762f3403b9499272e323c5ad84c88f171cb40e680fe89934d5407f814506a601dca4c80410b3a16843f483f500e61214a5e8c790dfa01ac9338791099233045b0954917ea02acab3878b170a13a4a7a8bd098f300d401b803318f22d1a9aad7d518994d3603b8bcd0b3a1684a5c532181f21c0a948cba703022fd25adcb5b00ed498e2ce859f0bed31061208239047e3104a5b8c8898f32d3ca5b8b5490c3013c4304bcd80ee16742d0955317991cbe0e6872f05d52f3603b8bcd18f1478606d80d516a531e6309807718f201dc07f81c7008201348f09203012202640c84c4d8096012462651e1991e01dc3f4807d0c26187401297d507820edc16a80c897472e8c6624cbf82ce478a5c0cb8100ed32e6bea928698ff050c63f4ca381ba53b2647c6810cf21b2a59fcc01032e2f7a3ccc59f0b4608a239ac23f282103fe39a80ff00ee56d434086792add1cd65e5807681ff323c03b859d0b422dd4aa98bcd18522cfc601823d006e0134020859f0b4630642138ca32b6a307465f8c0729d232e406f87990e6a564c5dc80ff240602444159471180a4e2418e91da8f33037c3918be10e161e6493191e11841498e2ce85a129720fd45a6845d0116543a8f0d5b5183a16742d085891976133265fd5b50d0219e41e086ca994730a460c84271726328c5a680d9197e478409f814118125c5c60e51e1967e300c8d78c0503aa0124614823d006e01042ce85a10dfa499c8f08be1197655228f0d1af180a0394026809929ea2ee4a0c834b0996304265fcc1919462d3406c8b931852109c59f8c03047a00dc02680410c3a182ca74882b053a208c65f94f5177204d42ce85a119761fca65fc823169a2e4c5f094d10e1632fc3804ca39726328c65fc141197d328e02685a10b460104048803101ea2e4c60c8c29167e300c2ce91e101be301c8d78c0503aa5364152926302321c5438294091945498e1e09482a423304460191af180a075407a809101c22e4c5dc834b280a303438a9198a3c316842ce83f518522cfc601823d006e306421391e123a61e8c24295b51842109c60e85890a4947862ce804b194532feada8c1c99731a0433c85190d952cfe59f86810cf256d43654b3f98522f3460c859d0b4616841279485296e081c18e8b932b6a30740a08cbf297200d413c84270c3a182c5a6829f01b24f4c59f8cb9180932fe30d92f1170132f627f84b2997711741fa48e38b3e01340288b83171e2e245bc85c711c532de07b8cb586925042651d475182d323e03b8bcd00ee02fc3098c798c362d6c25b4c61826a5c3a625c1b107722d62619c6130c3612da60ac59d0b3e49625f8c41b279d2f3621987e8979716742d09552974733642748bd68dcf0e4c3734b818b3a16841fa4b5b8b3a51d259cc04f020e310a549d3e90a2521d630d86130971055e21797b280ef01dc5d193e910ea055c47b861b0c162f345498b39197649cca50848a91ef1a04346804f00a6144a0abc87502ae13fc5e688f710ea055c27f8bcd152632ec03b8ba30c361a340bc88cd8aa2186c30588cc96774e9457b487580ee2e8ca9e8bcd152621d4920817911ed238e46788e30ab223d243ac077174654f45e68a931976186c3058875182a23360c288cc90eb01dc5d1953d10ea2f32549c07715262e8a59cc077174600f4bca8a93830e23de43a8c14919b124c9394879809a4d5243ac0771746065c0cf8bf10e462e02430c0ff24051e1609c834910ca1d561ae87418e821d920abc61b0c16055c3aa849319761a3443c4755997a) (ReplayFast.packedGroup 6 0x12ec601833f09922dd203bc01101fe1a343478111080213ac346868f0222029c008803b00be186c2ce85a30cf206242a8807701a6034443c83bf162a1e2c50e919d099a06ac5fd44cd80ca0f6c2cf8b3b24e611749d6920300a61f24029806501ee502c4278c91064a30d21dfc1ab17d101de346861b03121544032840100be2dbc5c48b7301ee49cc22e940b035e01da053c0110076186c346861d0d1e16742d185a10cf2029c58a84bb099a044438f8189233a15441c583bf16de2e245bf8b77064a213c4ea89f313fa00c41c9855b016602d449b43bf8d1e004405384bb099a1c7c33c85a30b3a2c548ce806501a621e43c583bf19c22eac61d8c97118b169ca65487983562fd21dfc5a30022167458a80652942100c3c583bf172a52b45688bb2877f01941ed859d077e33246488c352fa6532a1dfc0f7077d1c7e07f84eb8f122f82266c5a30b3a2c5403283db0cf203fc347817b1726300c5ba8c0d067e132619280d313ee30643c597cc8977168c008859d162a03fc02f806101961a343478401022205ec96882c12421029e07f80a7180e30745c980d101be03dc5ba8c19093e305c1dfc4e9077d029e008861b0d1a1a3c0c4817b0aa2044420080a709762e1c27484c88977139406980d118ce31a420184e918c5029e03184bb0992034c0688c672942029a264cb7b17061334a6644bb8d1a018c34083f90a26029c0688b6f01ee0efc5c344018076168c2d08878877f018c29040a798d22e6463580f7234e2b542ac8acc802303fc02f80650c3a182c26480d709d61c7ca5084030022318c6038bc118d213a41df818717320a7c07b940b014e25021dfc06507b6186c305849309ce31aa008c71f09d6528420184c9019a03fc065806507b616742cf878b118a004450e83bf17722dd460e8c29180a5f6460b834b09d2304458882c1294a4b44a5b818c8023231426480cd01fe00448d783bf16e90046462871f0f1613aca50840301fe017c031806100ca23341df8c1d180a5f6460b83cb09d2100425d878f0022542a466c8c501fe0efc5dc48c58e3e1e2c2758c8e8e6331641a48c888e3f1c7c26444eb899213ac38fc0d901fe306406b83c518cd13ae39884c901ae03345bd849f09d6056421c871e8e630f14275472580ca0f6c2d397b111c20d245de471f8d021a3425185170a5513ae26480d7019a03fc5ba8c070946127c07f878b235e5f646148c17009a2ee421c80cb00ca0f6c340868d0b3a167c612851709d62c4446294a524b60934511815524b9139e2328aa8899b528420144c981fe2d3403283db0c361a34264818702f223345b244c989922d742668b6909ce100c38f44e789922d742668b6909ce2d2238fc4ad16c2034c5a244e781fe2d3403283db0c36182c2738b4b02fa124c5b2852fa2de49ca273c1ab095a2d12266c4c916ba2d2407f8b4d00c61334b5581490ade5d2a266cb4701ee1a0434786870b3e19e4959842f16c6139c29044c9969213245a380f7099a14bc38f81b916891c7e2758065079603fc5a6805f00c651841fe81bb0f022d6439282cd02522d441a483b516a914be0d78b4a899b13245a484cd168a14bc5b080df16a646bc5a88b4701ee03fc5a68061077e288c5aa94ef196914be5b484cd09462d12266c4c9168e01941e58b4901fe2d3403180d301a22d845a9878b16da13342d38b4f077e288a266c06507c61dec38f93d8899313245b080df16a603fc1e28b4c899303fc5a684c9168a03445a9817918962d2a264cb490e462d2c0d7852e81ff035406780ff297a2d1426484cd169114be2518b68899b128c0d18b688993035407f84c9297a1e2c5b680cf168a46bc5a8849f16ba171c266804d29ea14ba266c0650b3a167c01f84cd11d514be07f80d5019e2d14a5e8b4b094606745b444cd8b4e2d3a07fc4c901ba032c07f8ca3009a02448d78c93189e13342978bf50f22066c652452f8b46167458a8c3900ca0f6c30d860b29022e9ca6f82792e7602f2266c0dd01fe168c264859d162a30e465191af189e0754026803b0122480c07a805f00c2032c39887370e3614bc5e89405099a0d2465283b318f514be649803b10c246645d344cd80c2032c1a5940481ff033c07f84cd0992168c2ce8b1516ee00ec309861b097a14bca9388ec96f31db4a904b098f1a1cf41f148ed807603fc2d184c90b3a2c540678b77099a14bc59c8b8300ca1e2c5c785a70c3a1a3c2cf88ed2faa2de45bf838b2a42171c3c68a810e6653ec1c7959091db13243c58c8e8a5f033c5c1806509921e2c5c785a70d021a342ce8b710a5e10e45c3851309d2072c584452f819e2dc403284c90f162e3c2d3859d0b3e14bc5c394a109d22c442e38a1d16f114be0678b7100ca169c2648061019616742cf8a1d16f254842e3878f11da1d0c92d93b516f9133603284c90f16033c07f8b8f0b46167458a8b770b4e100c216849b27ee2e2c2ce8b8922de133459c8b730a5e2b6a266cb8b03462dc207fc49f099213340c18065009a5204346861b0946152c59c803b0122480c07a91af0f16168c2ce8b15019e1a042cf851701fe2f2c5c08b91175e2e545cb8ba50b4e171c2758b1097972f5c0d18ce29703017c03180650b3a045c38a871b0eda1e0c5c08adb15e2156c1f24b8180ca0f6cbe995212f6103fe5ef81a301fd2d6e03283db2fa6))))) (q (q (q (ReplayFast.packedGroup 6 0xcf2568c6c10d765072562c2811891238601d9190919b00ecaa248bd81ca4b442259512802f012400b82188f8f18a43158a6087c70f2c20b83e28663093c198945927f91f0e01980cd0de91d661e483ee8eaf10e49fc40af850602ba3a5c0d52a911c0e20f8427224d18d615682ab20e513266f88de305523852193c2f926c60b4c8ec93c2851318bc12e82e1050907a657981e90d3618d418e8279117e0c2c12f838f064e4dbc26487590f861ef43e3813f047e461c3a5837b2e8e0a2407c93c70e061c6c20a870d2a9211741ee83f72062511487b432795e618d413c8aff06de22fcbd5838f04be0c2c0f4869b0c6a1fdc3fa87ef24be1d243ab918722c20a14ba3832706520dec211823f027e4c8245ac03b0d16495491643398d3e0ce2457c42107bd229e09d813921b5228601d86850d225e04b5d80309123050406e947290db052c8f4486784e2031c051484b84de0b5241bc299053e07641044831876e4c12416c6532bea51bcaf647e38076013c3f1481780521144b6994910925204601c8461083e4b5a406c69907225b1a2d9c623091d0ff634c96c2807700ec45e40778c565a62020c1a5036e3af201fc03f217e0c9473f403b807622d201fc31f00ed00f61c88890807716cc40b88af101a00ec01e929505c20104433403d807620342d9881707fa20c4470882c80770ff441b880d10da16cc40b88af0c8e00ec01f83a9008255b416f8299007a204240bc6950d2e233445340418b6622bc31586470076010490f83a9100a5ad43d385552bca1982406c3fd106e22bc2d988a1158a205c315864710da212c35483a91019228601d803f04d2519a2d9c5b3114122461d18ad08b6722bc3238b110c5600fc020880510021e9c37b889109824afc25d865d0d2a16ca588c3fd2e7a20da568c2632ef12b361c986ea901b1a64b5b403d807a00fc945880c958b1a7c8be4a458faa47b4b6148fb8c22123a47cc64707564bfa477c69d0b8119be8c391530ade19ba476ce531d2e163c74e48eb900a1e9cb7948e18d524eba466c03f008218ec2e148998c8e197a43fc04718c112ee34b92be87fb22f443683fd10da22644009167097622f445a95b322d621fc999884a913322f43f7915310da0ff61fe87b8897712ec40b487985b24774169487383d24a0a419c4c1289920a61409022904718ac3724821a4921814562481f836606ac76748159ba206bc6c747c99f360c947e347479e964e0c761471f8d3a4c3a2e8d2a3201d16ce2ee85c1114d13269b7838f0e8d12ee17c961687fb15bc450429d874a0c2c1c896ce80d70f2c035878127a20ff202ac049008a20cc7768da7053a01542e88d190e3e132431d91c30b9e3b6c7a184cd1dfa09fc411881f0976169c79c84791e5513360729696899301146d38833099a174468c88330b663d0c25d8899099220822d9c7c90e3e174468c8055053a01146d380491dda092c2d885b31e563b6c230881504fe3bf407283049043174468c8833113211849e28f2a8f931c7c2e88d1900923bb441991c30b9e3b6c7a184bb11de22642d384c92dee3caa38fc5d11a320a740248eed106618fc31e85cf1e861c7c21684c91e7212ec44c471f853a18f431f80451b4e20ccb7b8f2b099a20cc0248eed053a18f42e78f430c7e174468c84bb08c222622e7c24b0862173c2fb45d1808a369c02a94d8899310b42158f3908c23caa02ac0451b4e012477682cd1e4a0af477e82a500aa015c02c805d0992466c76d85d104f23c6c14c9759064a38ec0bf81850e3d17460248eed0992466c76d80451b4e0af477e85d104fa3c6a38fceb703363b3a2e8c4c9104220a4024804b0f9513ae21596f6899320cc0248eed0b9e3d0c0228da7059a3c9415e8efd0992196c266c49f1e71132643983ab11f50a760228da7099203140228da70992039c79c80e11a32039477e807b00923bb44198225045650ec0ee85cf1db60a747a1827f0976208a264c0451b4e20cc5ee8bdb099212bc04e44bb8976196c77e44c9808a369c0248eed10662f745ed82c92a2912ee0228da700923bb44198bdd17b6039412382bd060a12eca8a91bf00923bb40228da701ca0af45ed8bdd106612ec2e8809c8977012477680451b4e0af412380e5060a12ec1e08f0a89770a5468c80451b4e09e4001805700b64f2c419800717ba2f6c13c84c92a2a0a2c25d44c984f20a4c25dcf1b1db60c7c0f543bfa83e4edca8842f38cb6109c17940a78c724ba203bc3231d11004607f80650d1a1a3c2ce85a30cf2004403b8bb9030a05ec5c88111178a10045b880d1014e2f045ef8b15177a467446240a780ee034c0688bd10f162f0203bc01101fe01941ed861b0b3a182c2d18077030a062c61080a7162a0efc60c848b01a6117c5ba8401023e27841e097ba877f03fc0088077030a029c0bf8be10f12168c2ce8b1500ca0f6c0c2878b2f9a1a3c0bf861d071630342cf91af0802127cbec811f150228541c88b36814f004403b817f01fe0614347861d0716301c06880df16ea3064200849f023e303430e860b014e0a6c601927f121e252c1c8892a814f16742cf94b70682527c47c97d9148901de00880ff00be018c032807702f62e4c07b81170e2a1db40538c0701a2037c5ba8c19093e128c60b953f1849029e07f8c0d1726004403283db0d1e16742d18679162a) (ReplayFast.packedGroup 6 0x28aaa2cc05104960212a28d1832e6951360ed820aa89705dc013831aa893097cb654a039406159c2b58a00940728242b88a029a87284c5078565140d2c062ba8b0090535194414827d05063562414c8291a855116308860905ae0ecc16e51f58486050c8fa835ea86b0c34b5949cd93ba0e7c4e64967874a259aa19c91f073e24aaa18c3ab123550be14194198b4e251aa0bc07d01060c126aec27f1ab933e66288dd504fe33e20f4c9ff129a07a45434a6395420e74531496792ce2972a02c56f0ada15a45834967873a2a7247ec3ab075a259a36cc6d911f934f601c8037006634f24c3c987153a29741cd89b6930f50144c383a9145550161d1839f12f94fbe1d393e787420eb451853e5931a0eac4ba53d390b25cbc43153d19d6e067c6de53cf810601fc29553cba222448c2d390408bd7169c21185eaa7930b2c24c862491ff0eb447f4969875a25a247ec9270736241a36cc3a3073e23f22fdc5fb0cd21b6429953c78d4e15dc37653c58d320e44b9853bb8ade5cd29dbd02f216e0c8c74053b5874a457a3d5c3a50ade059c3d553af8626081a908c45924214ea620683d88c9b1934b4153a594d228ec2608a5ca72f3a1c1919038a71318b42608664a427484c11253839f4e0d2475e531b81024c6a5a0cb4126f718b426096fc901b0e6c4065375818a0becb6d49d992260e4c4ec53738ad6159c58249bb8c96191c4dd536f84ce55fa9afc27f29a54d3621b933f87aa0fca991c551020a048a98cd6fb073e0ea44b4530f81f25e82986c33906260892980c0f729c5147e09d841b09d2147a97fc0d92a9120961c88824a5d705c490452e98b3a1a7434952e3a55a159c97552d58ace4ab437686ef0f5a4dd2961c63d2a5d0bce12082f2a5670554aa652b1830645ba957c26f075e0b62956c567100e1bb42b388072e6a1aa452352ab8c965db2951c09501794a568a884b6a5230b84afb528b817658749785263889a0f626b7c6b924b535266b78d490b8e35f292ac03300724952925c6312495498618c8c6e89df15dc09384ef24ad49760748304a4b7472caf452578aee463a92ac4c108d1494e1888831258d492e34b85aea493035c1198c49a4f2312291dd4df064a1cdc38d8baa90c308cc1a48321282100ee01d8860a46f00eca7a523380765632916c03b2f51486e01d9794a42300ecb2d520d8076557a904c03b2619480e01d96e6881f00ec20751ed80765b428b8c03b22e1478601d962ea36300ecb3d51a78076597a8d0c03b2ce5467e01d962c890f00ec243519d807657c28ccc03b2ba9464601d920ca2fb00ecae35161807656c28aac03b2b59453e01d9596a24f00ec92b50f780764552852c03b25c540c601d9236a04700eca3d4069807601a27f8c03b28a13e6e01d942e9e2700eca184e89807651226f1c03b264534fe01d937a9a2300ec99f4cf380764aba65dc03b258532e601d92b0996b00ec9554ca580764ab2651c03b2495324601d925498f300ec8a747ed80761fb2637c03b243531a601d920898c700ec90147e780761f9a630c03b234100c601d8030810b00ec0424c51850209f46794c4b850209f469f4c01807610e49294727873a1c9a5fcc62d2c6d2fce1d3935e901b0c2c4064bf180962fc23c2c2350f091bc635386f097db1a44aef4be7806e49825f2c56726e52dbe3108b6e97bf1b5c91d4bcd8876498a373c6390dcd2f2e11893ba978315cc9194bbd8d3e467a5d5c135282d2e9e07c94e2974b0c4419c486788ae219a3c8c0e50f21133615e84cc973308c4ab04b9789b65aea5cac69f26312e4634f9300971f1a7ca19433f8d3e0cfa19dc69f067501560238054970318a4aed46d18c765a82301c6d10c052dfe13695e096df184496a4b638d3e57623f4c7e92361028630d80a0902300e4a98400388c24f2438580ab0006003c40848f188c21d2a412c6f722ce0c2ca1585fd06e91f8601d817128a24c32375c8b1114a013402988c1096a2dfc2bd8455096e186432186eb104a158c92188010dee22e495f88930d4a4c2440c80a7110205c43f0482580a6013425a8b7f0af6115425b865111591bae5bf8053009a12d42bd8455096e194445688a500a6013425a856311821bac33387d5100e1be445c8893098215745b746eb8cce014c02684b50ac623043ea88050f4e1d2434a8b7f0af6115425b86430c3254a45bd8491014a4c24375883f104a18bc12e82e1050e197c0f285dd0bbe16f447846eba612199c2b187d5100a18ac34c8b631072213c40c83ad269609745c088810db61baa5b1c66b0cce158c0af854716c64db441c4b7f96fe45bc44f4b7f96fe23040268053096a158c44988b923f21ee44374871a4861ee44384b8b833236925bfcb7f00a6013422584b70ca2190c5bd9529118212d42b188b11716201492186ef075a20f25c5c8ad092220e41d680bb170320e43d3874d00da014c0388305103218bc17087c1214a171c32f4b7f914a45bc5bec89f0ab222e25bdc6090c1e12da5bbc1a5036e3b225b9c0f7026a502a5b8c6750cf6144a5b7c04d009e3cdc710819f0b292db669a900108c23fc25b1d17b02e22202435c3ab074a21aa5aac6b30a252d46710819f1e6d2d3e68884631e512d2e029804f09b23c4a5a4c1a50342369a5a3c58920052d16083944b25a12cde0ea83be962312c4b6c433d8d3e)) (q (ReplayFast.packedGroup 6 0x427a9d8c713276121960ea8864a9bf5354a6f81a503423632ae3c39d130556ee0fe8361066d56d61268253066d56ce34f83670d95354ead980d501ba354aad9cd2901b23ef2ad8cc6f2311198e3318dc1019a34a2678d5b119e256ca9cdd39b1b9933c606c80d319e156ce69880cd1b9956c606a80dd019e33f2ad6cfbd1f8a3af4213887ea73b3b240dc9002a7372ddc7f250a9833e068c6f950a7828604dc7184e75809a03840424deda73a4e6c6f64cf79cea39cc2c68e44983f307c85390ae983f163c2c590a88f07307c3c18d7e8ccb370475e81b91f85198e06a80cf19ed17e633285f90cc5565e32396f3149e5b32ac9d6ed09a5563e306861f0921361e7268e37033e361a1abc34906ad556606280f29eb708fca0781391eb5555611f813f281d553611f940c8b6316c43204c7d827a31f2a9fc4c12b1d503609f940d06bd503e9ae82eaa73303446e6532183a6085a215c053085602128d6c19f1d61451e14080b0a287450c2c6858f228d450e8a1858b227d33360288ccc9c73036c06f90049b0b09fc0584d4384fe251a676c0451b3d339613f941899b7034406b8cf08e230a043884cd5834e067c7a14ccda29e00c40eb833e994f069c0cf8e3a992b067c68c4c7d828204d47654c23826e051471c4c1f833e069471a4c1b834236a2607c19f034a3c9a5fbc1971e092f4e38293989777039ca654b8d88524752446d55902591e0e0d08d848e9703ac2694721868a1c6238ec50902611c6609f940f02350f7e72a887f1da1052e31e80978d3a16ea004c13d012e4c8438d80090f060f7a094c14b02521c642c38c95175206040ce8bf68e3304a40a5956f0daa33545d880dd0b1e163466f8ce5085e05540c0871903162ffc2b0852b16d61b0c363845d0a0633b4643874b00aa050ca9f870a8253052c094871d19aa163c3638cde8e3b16142c386c7199904a60a58129190e161c63e41298252564c094814b19aa163c2c68cdf19ca044c345833b0e3a4c7c5ee471d993e0c8409e86210c1a4c040d0819f032e1c746588b8d17fe1d9c265818318e20a7c5b582812dca46b2094c14b027a55bc36b84e5111a33542c78cdf0a062f7407b8c9f29c61c5439081a1033e04a46588b8d06920ec41668c569407065c5ff488d8b0a161c666850303462f4a30aca031a85052e0a58c27183615fc6118c1f2ade1b54310861f0c2a18342b78569280a223459484b90a062eec0dd81af18262f8c2658183181e0a7c1c98958992b161c2c08cd08e3300d40198bb103162daa0a5c14b0daa15cc0a58ca72aaa553466d8cdf08ba1624672817d030e06245ff8bb116d6325407c80d9011602ac385871929c60f0c6435555ab2e1b5430f860d2aaa3392acbc6d50c3e18342b08189091d55360ac954cab271b542b94cdb8daa49cc2b08ce50b06336a0a5c3bd194e565c0a5857f2b5a22341ce9592ab5b1a2c310860d0dae32b41e28187031232348bc829f2369564e36a856914ad223636a86d72b25052eacb861f0c2a12e407184b3080e329c65895ad0786321c1e28c71047e037c36b888f111a1a2433f8aa5098a196c67686c319be14440a3814b23ae51641a28c56ab5b32c41ce83c319621b5436b8c9f06e62ffc04c8177171e5f2aacbc61f0c2a12cc1fc92f70ade32c41d286d7150232c41d683ab0c42185436b87cb078a083c16a8974ab2715a454b4ca7ab260ef4653559399aa06ec0da8bd310da2fdaac6c6d50af555fe305861b091d307e6138583183d55be30a861f096555b634f832f0d2555ae32a83b0a0c70a44b025057847240aa826d057209a09041199062a09b415c82682372119415e11a8243047e415aab0c23704863ea2aafcfb3046a3f4aaa4cfd1046a3ec2813c321064a409aaa2c321072d55069f580bca7e34fc41f145078a0e4f02561c143158554fe121964c8f3f08ec3cf5531857a438e12382248eeb58c41b9871d0eea0e5a86bd08b21ae196c87155278d4e13baa87c31917d9542e1d694f5875625e2a76c3ad075625da930ce13033e3c825efc3af25e62f7ca369260a9bf3aac7a5819f1b615356a6a81b1033606b46c754d58e8e06640cb8d9a903f205440f8197033a369a40ad4d5103e2052a6acdab1d4606e47aa4013a502002c00993bea9a708cc11f8ede89cf11942738127146553361ec914e8007107c00154cb8866134aa64c5f30bea0212a63c04d27be024463483d9006153160749776a6830e4c12f86392ede0dd28fdcc6923f51f760b387dca58f0994566c59d0c7a189245ac68f11691e5e12f8acc8d43097c1c98796886f4d0490f4363a6224d2496386a1086e0d8c65154c388664fe2147c28f297b076410254bb804a0322a5cc099013e0b62388c035297502b620b83cb015a0ffc3c087108a4313a407b8520a95b0564295481f8332207aa52c07f2d7952666d68f45033e3a92a4ac90f05c225aa58fc6552e311b6636c8b1ea923077c11449519242049c4a8548b824a4a6c0cb819f1b75520e7f784651a613d6e09f81431c5526a67b88e4106463d6a2b8c9a90ae226b24a7d4830ace15ac4a7548392b215944a94a4f8d521a943538a4ea8cb0c2ca32547f87360e8c51d4b1f91fe24d2580ca910aca2a5a292c4250a4915cea028b01161e15cc58f547b8896194425b547383c209dc012831aa8cf1ecc2c954658612) (q (ReplayFast.packedGroup 6 0x24164a385df12c11f465408917120a1f444b04d2d88c6117c6964e079c0e067c78a4bb7976e39baba5d14f067d33f6689819f19f9380e701819f1e192dde88b8b771c415d1e03292771dca105c66049ad8aba155c4d74993936a26b42ad8992ae7b0f648115045a1aa585c822573bae1e065280cd2d1096d395e2259528976f4064736831f1cad1e263c48bb699b7036c66d53998c7e0a7a30bc6090c2d37b66f69398a35b0a44b1c4dcd86ca0ce26dbcdcd1b6e06648d64db79b6e065c6d056edadda3ac46db81b71ef95bb6b9d96ed1b415cee0d881ab1e3d5a0eb41831b03c20b5ab18c24f25c95266254977c9e9b0aac3c24db39e9a36cc0cc81971b39522ea4c948b0332065c6ca548b9b8206ac75e4dcd9d9237340d58f50a537128c79b4b8bac62522c5c5929aaddb06b470846358be20212264c63509925bb484c57319f265c660cb8f3e9b3306840d28d98a5b3157c96c486181ee21826e7cecd036e373aaafd55f1f0a065c7934e299fca3b240d68f509b533ee40d68f4499ab33547148da8a617024c05e45b38c2216ca1efd39907bd114624a802908a24c2ab8bc17f0929533690d854929995c3e29f8560ae0f5bdc0c5957e8147114405150779e4e41dc1a490c8adfb466ca48833c9e63011c79856fba12e3edc0d18ef0adef182c30d848aade3182c30d8492a2174ebc19d4fdfa2163f7a47dc387192223ec1c453afa75e0cdab76c2af20a50446347868d02215b9e8a7833aadcb3b4480881af1ead4066737832506424062b6dc33b066e1a3c7244c11a4ca3042a66c16f0a8e533434956a1ad42448a676c04719d95b667dd865b1fdd38a60d18e28ada30c4c19e56cd8096011c76356a7a09a398c3804d51807200cc6a85631a9163ad2639cf9718e64092ae7d5d32c1d432e21190caa04b58c40d181971ed535b68128d6d203208f4846550daa1a4002ab1cecd1fd206b47a9555f8336068475c46358c6a1322619d49b1865556e22595cea3ab050c8ea55378c1618741505325851a0a5431251258c16187414f510b9f6e196c7eb50b98c1e4c92853c6092d4d420e853955e815b0194bec8b751832305c0568b4c803354dc00c8176a03731bc25b4e6fa036420c1918e6ea0b327b42608a1093cb196c88549e393da278c2ac89e492ef25dc260897ca067556c7784f019e0242dc1a590589c930a5cab14e47a066440c2d390f2807f196c01f42d985b2188c25b4e438846107489247c98f92390c723831f1c913a0eb6690b91d060c8c81956cf99460f1ab66d0b906420c7c72f403f807e40eab65c1a9034e3842b63c62b0c5e5bc2b2eca81151e597454f56bd8d325da285cd0291cf60c9485c5673804e59ca683c035007200cc683561daaa24f54b0e56b3849252426a9cd532d655aee0d0819f1c2133b60258cecaabf557c71581391c8d3a96752819b032e3bca752cf6503423a92b5bc1a903463c9ab2dc22f045641326b4cd692cb540966b690249ad304dc0a18eef0cb63c326a8cd691aa13aee02480471d75354e06d8d52ad67354c06f80d71a61340e01a80370066340ab50c1a11e855a660d08e8eac1f00a4b07569783423cfab46d2d109795a0e0ef831a9f2f3e5c0cb819d1e853e5e75c81a31f2d57960d78ec898e7196c7c7482baf9a20ac4a34c2d80ca0a645a98c5d18e650bc616506fa156068c77b4dd39ba63b440db8fec8e0710643814d819c56392c0db8d80a0b70684782504babca08ec121904a9dcf3b9c8608f1f069241ba773d05b1e0a0d14773505b868e0d2c82d567b868e0d2c82f54df868e0d2c7d44747a9be1d1ab39c02b02ed597e0d38f38a73b4e746e64d859b0a3ef47d0827d1fad596e09b81431e09593611f82331f5104460888c62a51b168494647b182fe1ec27a4c1ad1e913e3e7c78197033a3ce2a86cfc10cb6403a756c3492a190f7e1ef8e449b27011c6c94db39b66067c7564b37966e3e82af8c1a71b1956b60ef803087bf46dc8e383df2be153566d08b771e3d3e3e7c781a31d613b9601c80dd2b59398e0238ee490cb398c7368e5710ca38ba6f6c0db1bd91d1e3a394d51b5606dc7514e459c8a3932b1bc3451d754e669cc8dec8f631f243d856319d4a067477e562f832e06840d18f828e5f036c39750a7827a429ab16cda10cb636a29ccc0df273136167648e4d1fae3e8491d8fac8efb108c2d3877d1b0935b61208239047e51e48164d699ada196c6b45535808a428a007c0390e021c2c2329535001e4b5a851c08900661c043e1870b05c202a284fd0a3213d4096a3c90249ffb10647fe561d8b461a4aa3cc22f28f24132851c41f084e428a812c23b04864092ad6c41f24ed395613e89469c8b391432d8e5487bf12fc1ef865b2b593ed67da865b1fa5585e11d8323281957de11f948f864250329d8c0370b4e108ca4747c3a7621f0aaf8d1b710fe3b2252fc5c714bd3b9602580491dc9364e02480451b255796815823d21c1575602395d49daf014412380849dab3b5c76a83251e011f263e4832106463e723d8c7b11c8e0c7c7215279808a49e276bc32106463b5aaf0cdf90342365aaefc0451b493d9e7de8f67032e3bdaaedd5db1eca06dc75255db836206ac779477d8e161df41f255d98c2209b41329358abab01146c7556184862e32aafc13f027a04d475f50adaac2557a84fd0ad0846) (ReplayFast.packedGroup 6 0x5a6688d91170b1e3fa24c5c3a5075a262a4e9c55d121a274c1ca8928921b0e441c9890cabe3115425b8409081a0214811826d2be1441653b839113dd2d1eaa09272949b1a9c3548a4c89cf139c806457f8afe2d1a7fcc4eb2e39139e2be8ff31a6e139c7674ecd9d9a3fe427490069fff43f47ff4fd99fb24412b40cfeb223a162c88f5641af2e4ffa7cec27f1f39587e03e8081024632d294dc39903424a6cb25547fac96128c88b5373a2ce1bdc9a048a7961a2a6c59a89b50d4e4db41868a5a86d3587c4538ecc86cf0da41b3513bac8a0ce2882d1051fb616148844fffa20a3f6c2c790fe968f2d1c7ff85850b0e44ea5a3d007201a160c800457f8afe2d1a7eccfd928fd49861269358a1fb59042c5858d21f93c5e2c58e099e2e067c70445eb847a17aa6b9c58f1ae544f613380309fff45042c791449f1b162c9304b479f1a2d1c804457f8afa16042bf8ffe9f1b162c2c6913c96334dcc7c68b189fb315f42c08fd8ac833f642c48fd6a8ff3f742c591069f1b15947c64e118b1a38440cf8f1ea4d33744918c1b71d9d30d657d855d1565204603293b1102230d2553c9c324d22a9a6a2c3a5246133d66a282a9055a33d26a2cd4519f5265e4cb947f14ed58d6191827f1219558e032846508be2d82aa0c06507b602ecb785057847e415a75acf3f2c823e4a4d6c0eb2a8126560d881b71d6926464d689910ab226526d7cea71b5e067c7a34a1fac6a558a505ca1f0ab2282ab25d64b0342067c70a564b9e4606946d25635ac6a06840cb8f80ac6b3ad40cd8f22ac4f3ce40d09118ac075a6471d4d5981b603546ac4d579aae3f0406b8d349aaf036c06a8d56abe3087c16b4eff886a3bfaaf2c4a527e533260328423082e3322aedc1fd0109562616b83b0ab0714fc5a555698abe486aa3dd27317ae2fec0cb8c208dcb1dccac146e3809a014c25a45fb8dca17ec37154358d3227d21b3c36701094f462c986f9255948c61d6898899af0e945514cc1954a0e844e04c4f8b4e07ba00bd28700ca00e45fa8cc1189e2d8461c8cd701160f2c0ea8016967f2cfc6144fe18896544cb2544919d863f8c7f08b731c95113622684909f0f102c018444d889a589a7a7c62b24610b0e15b82c30c493ca6315958910453abe25187469b9706cc6e340cf81aa033c67d4db5873a0ea49f24d95abb636526cfc41128f5304e6379624903f207c6e58ec703563d3a40fc81f1b6a067c757481f8332065c6cf4815903e20549e881a32be12fbe7c381971e512f8e5f78c2717c606d4609502185c224d27a2c63b27c5336e7d683491d9131ce639902119b62ed47a2865b2bc92f66ba08bd8800703640014817816a205a6e2ce0d1b89207e0af881e8fbb0e7c3ee479f827e1e7a3d5c5590f554ac61ce9434a5234ac48b64c338c5e4a4243acc3310e9390e2138e42984704f4611477988661de2118c2312ad14b0e22696a4a46f17d49614b97809a48da229c453172d4cde3249336ab3700dcbac51e18c5a58d28d8c0352e25449e31e9126904315a441042f381be0bca14ec69905390d6e11d835a91c7014c471440f8d6a103a8d0c6d523c1467e36a91b0a2c31a7c8cf50f78dae43da860c63f2341416e31191609ffb416c8604deb884e3ff26d6cf231f0206bc88f4d959bd636540d68dac97ff566cb40960297df2ffc0ce81a917dd2ffe658819b17fd5d46b09959b0352068c7915741834232b26f3cde71ddd5a1e54085df153d0106b4380411b2a06846e05731875a0e949f256818346069c6d25657a8460b84a3c5613ae824032a41cdfb033e3c1260dcdd3181e306a7dcd09b2c263ee2a3cc99d134a15644cd539f83be0b52798c04b1e6145d6306861f092544ae12881e2a1c3165c8ba973496fb2df445250cd8cea5a026b6d4791ad93bae1a383451dd537fe784819f1bfd35161558d44a15702ec9394f8da6e62ca216cc65505b137c606780db1be12c0e81590cd21be43842d38b029ed340342e88b0288c7118c8a08d7b08c244ca596d53309d64622581cb03273e5e4c5964f57a3ee47f444c4d7d828604dc7854d2da232595c84d4b6d9a5a2db26bacf691f1935ae6b9865b1af9118e2318d6b08be35d2231c46308ca44aa7a8c6090c220b527a2d0111f86196c8014d2d9a5a520a5dacf451eae196c7a84ba99752037406d90aa97533f0c06f900297373ed47e542fb97362ea432d8bb485ef0bec17b8084adcb03740678e229d2f39dc750865b1d2d588684b910d0cb64402b0fc143026e3c22b01ce25201a067c79f55ad82e215ea692c27d05023492abac395071e29d27cac3330636078414d4f699ed2196c7ca4fbba8f63eea73ec24d1f8939867428e7d063e3982a2fc13d1cf927a64f385df13d150a622b9574a147107485152c383fe4b0a949c03525254f26029952b081a56b294ac0ef2a3542d63238a4f28521982822c6290c5e251a812ca4f2af93f16885820c9f77112c9f9929509293e668228e949ea73d4cb98819d03463ad27a9cf531d9a06bc806402d805a0fca48bd0b5122e355a694cd291f323eec7db942f1f89170e0fc85c299ab3354b0f4f97a792027266dcf972dc9199681286648cc7336c33150a9886a4bd4b3696210d3a4a32812d0a928be3bf2810d0252c053bfe21c84949cdf5d847db4df59f8a3bfc0cf8df4922f4254810942f2141)))) (q (q (ReplayFast.packedGroup 6 0x7a41528f411002459c37b8aa32b2e42d41208c511aaa10a437a87010e261d441758cf904c2030a628d5971e82201c37c88050f4e43846288d149547291c4a49449154645ac4ee42c7893612842a38563014e1344267857d09ce113c25f86d508f218940ca816b2032096c0af90a5078e0b1c1d8826d20464b0c9a88d55873235043f690451aaa2bfc4a68a8706f22bca6aac6471aaa1f5c53f4d558c8e565c3eb97869a83292c8e08a488fdb2bd457e864b0fae2a0a368c6d11aaa0a0c80f46d1850209f46a0457d814e02e40bf84810da246643f681d9214a133c91f857c940b162caa48fd1291e394a3f6c4cf0fd9231674e8f3d225e2dcc89b47eda14a516c348919911c250b43f6966902b91fb6a2c963b21f91b46053948d0daa12842678d2f27d609b405c90a50afb238487e454f834206946d144e782d64814ae880bb0da2099c219819505321344b3581212bb5029e22a80a70322153c3a584a30876139a2a5c2950fd9139e2a8818f2a7a5c4ca1640a7814e05ac22a84e709461294073849f2332152ca6593ff09a64b4433d84150afa0f04a1645d18756291a2bec26d263604b41e382d503ae170475682a51fb209e46a4817f06ca23146f785850afa394476685d11f460c945024def9bfa401c85790471d36308c6f748c59be223142c58f3f2272148474f48c59f4a394c80888c51fe537c674e90b12012412409e8def81b60c94acd44e7814e4c6c0b584e727f2530c1e080831a5e3c5c6f88def06261954136833903ae0b7278bc4550daa0be41338f1703ae4c340918195052a1894328822a9e2f099c22a86d52b9a048c0ca8291052a078c31286910942152a273c0a702d60f1c2738ead86ca37c26ffc2e1134d34be22a91992046151cbaa44e7814e0f1c98d816b025a11548528d49291a1d2c21d84e7085a46642a59189097a19ec3048651278651dc97c83411a5e5d446fec56f05dd35f66be85850afa3fa26bed11b0b023f9a697d6811a5e0bbc5258f3f069641fa697c98b1a8a18ac69744e782d6029c1e38d49291a115436a85470942126c9b184e707b2408c0ef9367263935260ca93fd0531139e05384a126c6126c2a3856304f24c6c0b5812d02de115485286d5291a1d2c0bf8e4907b2105421d974b2046175cb1c82670c4a189c2738d2f05de13246a3d5c727c934be4dd8a4f13161ba470489d289cf139c697903f21da3c8c839923b1d1934be2c58ec31fc614847254b1391fa4c644e844e79e4241c48758e8b247640f2053d31b02d604b48528b131be20c741d895ef014e128c073849f09960b348cc94cb27fe0edc0e995a109ce15bc2b68ad689cf398c69784e71ab2162c8a590df11565582697d00921ba35e48a48f3d226e41f46be8d5900663ab2053d0a50762195422a80a72ba6466425e83bb04da10b4b528412814f0eec1db849b0a8e158c58990a5076219540b58df10d3e0c741cc931b025a115455c80a7058e48fc3209357233644ec19c83130bc1029eaf782a502be12fc36a82d704b609b4811975907b20fdc9ab80a695732bfc543894d07262ae2455c0331a9222aa177d7af15fd029e3318a4f0dda201440088070f4e459c37c82ef014e177435b8693060e0df454196c72de5029e52786ed100e1be440287a719da351c05380331156352461a858b2d8e5bcc5c6c5c71a5d029e37688070df220048b388050f4e198c5c68595186a191cb6396f32ac233fc0538fc699ff29244a594492af62a3a5c6d04d0b1605146fe8b8d1bfd0bbe2cb8591186a191cb6396f30cc20bbc8e0855d0fae29b2177c94b1e2e0a041778cfe9a8f41343318ced1a8e417c01988ab1a92162c6934d478b2e41748348d4720a2050c140940ea0bf417c7d98fa92ac3051cab0505fa09a162c0a28dfd171a417a8e0c91f2382289aaf7c0eb261549be09c8eca9be34c6cb0f81230e960652589c4551626128c073854b27fe0edca164b1388aa1b5479782f90caa099431282d70c4e2c4c6f885470936428e36a83b72b920a5c8cd8195065e4d9a6f8c3b722f92c4e32a82f904ca0b5c10784550daa2b341528279263605ac09684bf214a048cb488341291a1d2c72e8415085a10ec8c48ced0ac6151c1ec902304462c4c7048399076e420c4e98f412f5e1b7c82587f90df237c27a0ca4f0dd9382634b869913ed2c4e57f8399076e420c52786ed100a200c40387cd0eba1be4589904b1be31654b038df125912c4e61a8e092cba29849948b129e5f42941d84ef993761bba4e9c80113a61bdca1592bf14d9382661a920715ed2ae6af78f170aba3b0451dcab9024e28ea6f7d41727f13766937837c85df07240cf82ee9a2b38242cb4c5183923d041778127033e37bc6ec8c5112210bbe77c8d151b463cbc140808905dd3d0652386470cc23cbc0cf8dd918a22422797c24119da345479790a31b45389e8078dfd9c4e067c7a04dd99bb20c7c6fe569185f2099414c8acd2d215d765279346aeb310cc21683d883e707cc19c574187260e544ea571d867250e434892110aa15c4e1db8746a22b5a6488a858d1fcd50cea1983930756289ab52c22305ad029e36d855d14da029c49b51c5874a0eac51750fd87620f1a80cc153238a0d8409140f3816e03ca4e9c8010dee4afc4f0496993a643f21f8c3f109d601f480c48ff93160e944b4839511fd) (ReplayFast.packedGroup 6 0x15fc2b183992e6a20143d382a505e212b416681d9209a398c6a986470fa224dc21484c12dea273496480331a610bc632a9529234657aca5e82d6858f1b542bf854903c6195496383c7073205bc7ff82f1186a2bf4163817f27be5b9c19d9529081a59141fc8af50bba4e42178c1e30daa15fc2a48655258e3ffc0968c35058f2524130d3930afa0a046b98d34825b195434e93df261654a403e882d22a2104c8d2802f05ae1844a35408f878e0e64053857f0a8e05bc0af8563214a04b40bf953d03c61954aac808f0242098416386412406096c1658ab92be2191c6a08d550fae130453642c7814e15fc096953d03c6023c13081210d3e0f1c0bf95590caa0a941cc85470a92057c36a8279053209940fe81f7065e189404290230d26105420286b70d6254a485180bf058e0bbc4e981d8858f398c8268d5306d21fb49c9426182420f1c0bf95590caa354c2bf85470a9205bc0af90a5186a0da49c982610c82480c12d82cb2be20b1a130c1210d3e0f1c32a82a502fe1b5413c829904ca07f417881f7065e1894042875120461a4c20a84050d6e1ac485188ab2d4d023e1e381e3025a54f40bf8399014e15fc2a3854902de05ac0af85631ffe429436a808f04c219048da92032e6a0b2c13688052a52408c10587a709d61034527812328fa0d041ef8961127e24149bd434192d238245224261878e195415283991ffe15fc13c82992d220d0419980bf095a4d9c22786b704c1113e0ec904d1cc6354c4e997cb089e10a44e68b9b2a1a162466d444fa09a398c6a987c70066113c7d78fcd06923b2a4e9d04d1cc6354c2bf85632e6a201c39487d1085207044e6cc1f028a162c3f6c8ab25911f466a9857f0ac61f1c019844f204a196c7df444f983e35a432d92c9083a44d2047c3c703c604b40bf8399014e15fc2a3854902de05ac0af90a50daa023c320920304b60b2c13682c72a521034811408f8caa158c14c82652d220ccc31284ad26ce189c227408d811e0234303457d8f8e0a042be47c79ae234cc2c68d7687bf1b441ef85cf9896163c692457d983e3efa1efcc1f1a5107668a19005201e1624805412d878e0e64053857f0a8e15240b7815f0ac63ffc852819503b24f7c65a864100fa01ec03c83f71f8a442c9bb91b521fa480ca94825b04da408c20697971e8220048b382c707be450c096866b1c120df4b4341d9832a0f1c053857f0a92429436a81d92ad65b6a0ecc0a70afe06541e38549214a1b540ec956b1c91098635e825127ad07660ca80b704f2029c2bf83c70a92429436a93c303c6099431292270c4e05740ec95f10d6212b490e41d9878e489c15283990afe158c7ff8261095a0b34731844f03b20bbc57f8f99098244120ecd0830afe158c7a088050f4e07642ee94432b2e226472e84c7098a4b24b26858d20ad0766323815d04b2413404284150afa131c26081d9228622647da87c91eb515f68418e831b0a198406d940f2b3640a2227c2771e822bf213bcc3510021bdc57d8e090dbd098684182a50afe158c7ff8ded096e0b5c1fc954f041e173c13083df2286307c32d82411d06503ca41426195ea1f2c57f8a2107222a920f1cf2f078d04b609684c103b3196c5db89e8825b2b1c74189d313f9029e053812d22f6063c0c884e1017207640a9812306c2133c04241d9ab5606448bd84810d0619ecb3f90a50d9612848cf95a721f904b605386d5025a128c073849f2332516c96884cf094a19ec3488683265e09b447086cb2a3a18ec0ec84cd059a0f1a0ecd12b282904b613083c104c205ac053844f025a06540ec95d32332516c348942d00d210ec12a812104ee18ec2be85ed0926186432a93dd0456078a13bc6830d224d3492c95d116fe52920ecc12d032a0984078816b014e128426781d90a9e09dc2bec44f0daa18ec8938625024609b4a52454f8626048419c824d010909de1dd844f099e00bc2508563032a0b7c0b5815f097e42941f981232ba2124ca52861105ba088c0f4849115ea2524921880122ce1bdc5518cd722d627320ecd0a504c204b42a39023032a1b540ec80690d7a1adc090928c83b3098485280a7025a05bc24d854720464b0c6978479089e128436a862504b6133c2b1819505be057c25f964526ce076413b8cbb024207a424882c78fda291a0ecc3bb04b6158c0ca953d05be4cbc18096d7237e44ec0ec82c709cf292c1ce8a8685d7592c2c5854e858f36d46a287c7216907662b181d9058e3f547618fab1f920d24be541d993763be440288030f4e1d740ec90b50bf218ac3e387d72d0d07664dd8af5148e4c9c3eb898917e62a32096c26102de05ac05390a50daa523405d817f090234bc01796e7025a516ca16971b2b4d04b6240817f0176523416f845d097e158c250849b27d609b40ec81dd2b4e52942df85d7025a0eec17581e91a8a124682290b485d71244163cf8d28fd09862be80a709ce113c85286d5099e134413095d31fb24664a2d867b0d221a0c47086cb078e0e6416384930c2e184425e91b92b110b1e2ee955327ba4ecc2f683391e2246248da81e3041e15bc4148ef9100a1f342e5896115ea18ac3e84261814e1344267857d032a139c0b5815f089e12fc85285630a8e128424d82c7092634bc30886270c762384a9e8ced0cc61b541e383992b12075c0ef8d3d26ce0ce409181330762)) (q (ReplayFast.packedGroup 6 0xc4bac84d28fdb174407b857f2bde0654080808f2e4a1fb244cd0b3215e16147e047ed8ba203dc2bf95ef0ea21f1c0ca47d19af635dc2c28d348f8f54f45ff4751811e49ca36cc3bb075e5a3c332467f9a6e162c6bc40f7811e03dc36c46778c0e0f1a271d0db1d364c0479d40f7811e03dc05d932f032a138c2e883bb280a473ca9e82eb89160bac93445cf9a4e2e3469c44e381760654080863f2456481485c826b04ce124c018857b2e4a0f4478840f7811e49cc98d80f700d217441e083bb2c8a138c2e781950202048ca9e833905160a4ca8e97508b9f0eec1e09645260a138c7ec817f051a0a548bc951d0afa584a271c6770cfe1b2a07bd31b011e49cc2bd84e30b9e181c0bf874b26ee10542168f31280a42cc806914b1d3e3cfc06d824101ee5c2a271d31b08764ffc3a580e7032a42e48538299097a04040918203065e590420684e31f36183413d45cfa4e63f6498d96450e4e065485c90a71aae0404091831d06c63fe4a9e9405229601542e7472782fe501485990df2bee3a7a36cc57b0afd181e0ca81011a911746047857a8afb2c642be861507222c022e7d0df228a44cc01c95608b5b0e8c8bb457d95122c641c8861489df10cca9944e789a2133c470448b9afa5a02227c43309250d0660f939306823ef21b8c655258d0d062c48fbe84f71af435b869284b723acb9a40a7949e1ba2047c0a7011e063ca80845504b6054c1b2932284b7137c27086830d22135422a818f2a7a06442bf85631ffe4294a1685dd04b6117498480b9016a00c41b88655233e189c31d84132e3a04840f291c32a76094404285db1cc6105413d83c7025a0b7c1a08aff2f8e0f36493839d12690d062e88a4f113247f43ea427b87320d047a0880524be1e9c22788992de6191c06f848b05ce09ec1e695d7072629fa1e6d25f149e1b3c952860715e216b401c83cd15aa292496b851d09dd122e4a395d71295113e57d95d715dd104e9918b7f28f90dc61d895a5078d096ea1684df09c21a440c7953d03223ffc2bf90a505e20ec41e3812d01d2095412d830505225c72178c4550daa19548d082770be617b4963841327be2dea13bd1a10daa19040598e4900625c74b0d947d2645023e0538fff0afe429436a816b0a8e023c1db812d04ee4c241db83c106ca46d435d86c111fe1a4c32a831b03c24e7a13bc0a7011e0edc096977b0afe151c0b7816b1ffe0edc1e090a50daa0d9435d86c10d260c6c0f081df04b63d44901425b83c62c4c12d8997154e13042ae929b2001096e4c58db50722113a047c0a70afe15240b7816b1ffe4294047930904ee0eec096825b0c7647b4b33848b005e05fc1f696692dce05748da8cbb11fd096e13b90a5014e023c17882ff05fa15fc32a83bb025a4c242a3854902be158c7ff86d509ce46d457f910b02fe0484a008495247254e4b2281d92a524d9c05f825b2fba0e4c1b889530e4e249a273cfff0ba21244885817f0242500424a92392a7259140ec936728660e94b434491a38a0e94ba0892a87d30e94499437999ae0e94498839513b90bc61dd812d2612139c7ff4277811e029c2bf854702de05ac85283c704ee18ec8f683b104da480a13bc3c70732029c04793090afe151c2b18fff214a1b54b34827705e20d06ba98afe85e3057cb9a88010dee0bc48e08379072629e41a08a7e86f3251c4a08341a5fa55ec093858d0b163cd2178d7351002459c40287a7208a057c178869f12960d0435886cb0d2617742f88313275e2264103817f0b9e1b421a0d7351002459c4028647150a097ca24837d14c2299433585df17010bc64a58a8504be376213bc15f15f62bbc54183791291023e053857f0ac63ffc852808f077604b413b82f105f20bfc24891b5105a0fa41a04491adba09821f4c2f92d8e0b7c85a84c1286629d41ce8a3886830e9454142f1877604b42bf85490daa078c7ff857f0ac60eec09682f1239e489c1a043df8d3227fa1a0c997154e13042ae8b7685e3262c2be82df05e21944b6b96fe85e318ac1ef4277814e023c1dd812d05be15fc2a3854902de158c7ff90a50daa0fa417c86412406544c136952905e2408c2028cbb24b25b740ec91b5149e09dc248834109824164aba890484ef335c57a89eb04ee490a1f4c0a7011e0eec0968fff214a0fa4273c4e70afb262c36c8db50726113e9f3897487d34294053808f07760fa485283bb09ce04b21f4c12d03c6473c2bf85490daa262c1f48651096e13ac206902304ce189491394ed052a13045b6855d16a10fa609681e3158e0b7c2bf856307bf42d426094ec85e31954a94840d204609b411182dc858f174412dcaa5073a291a0f1cd45198104b688a96990b12162c7f2408f814e15fc2a4816f0ac63ffc85286d5078e023c0f18655258e0b1c096825b032a55640908261a99244ec0fd8201204602141f48405087d096e32a839902be05fc9ef96e7066e0ceca94840d23360c1cb2283f905ae177412d826105e20f7c3ed844f072629dc9bd8a80889f2d0456543dfa2ce0df454342f1ae6a4e4440095c515010986b638399129a4e44acb84c1127504b636a857f0a92195496392270d3a0e640b5815f0ac63ffc8da812d2e6a06544009167105a587c091807f02660bc42be826112d2162c67f42f18afe158c1cc9735100a1e9c17885dd287e24fc486892885e3) (q (ReplayFast.packedGroup 6 0x7f4197869304f61ac48cd82d7209a12b40628f311156021420a927725923f022e1c6a3076219fc7f491cf2c950ca60bf87270caa1f42089d0a5011e1a8c913816f02d6151c2a4815f0daa09842b185c305f2195413292c7237a189c2ed81952d220a6408980bf095a07941999367125e0ca4704975d124d176e2a4816f011e098485292270b8619540b58265237a0be4152827902fe0a5c2ed8fdb212a40dc11c85fe8bb715240b7808f04c2429491385c30caa05ac13291bd052e02dc0bf86270daa4b1c351854702be158c37680bf095a24bc70489270bb6238436c975c8bb7249c70482f90d460f1c33b82cd0d0a176cbae46ed811e195417c968328c619da36cc5ef0d621024973467785f20a94351827906d209ec82586771c12249c52693468cef2cd450888eb0e5e2eda2e1c6a307623fa4b2594d9239e19da130c261214a15ea2a7c63d0b85104e855819084c309840c8818f0ac6023c2bd95012b1a54f42a284e10d461b64178872108260d94b32441389be13840c880b5006202e4047818f0d061a441e3942d04aa1774182971b0c4e18ec209971d0a9e07942f78aeb0dda1d467ea8f0f032e3dd2390d3df0e8d0bc6a8084e10d46137c341869107620edc32a942d2342177417880b9016a18ec018841302425c740f291c32a76176c57589450e423d045764721900a200492f91670dee575c9a08a988ddb1b6c37685ab0f7a454c7a096ad15391bb654c8393128d0bc623682f08db3063c27084df0a8a0644b3f80b7016600c413382770e8e128c25884ad0a962b341e392750db109de26f84e10d220ec41db8655258e09dca16442b8ac610aa351c9672d722a72130d5ad04c2158c303c08f0855174623c96ee8857057c44c42618af61d440ca85d102424ddc34f95ad02be158c04786d50a92151c13082f90caa0dc413282990cee181c14f81e503ee0cbc0fe83990c4e408c349827b0d461ac411482d7209a02fc25184ad018a24bc6a98e6307b20214576872107b6105437686db100a201c92f87290b5e070446e8b2b1ad249da130c751032a174409095ad02be158c047867f1946229c13084cf261109868e78303060215240af856315da1c8436e86db0782261c49894c304c210ac3ad49318a8e152436a89312dae07dc255973c92631b5434f913b28723184a66442b87b659c42159239096e44ec32181e525321bba3adca99136655cc52c467f876219da271c15f0cfd0ca627194650d320ca43ad86e0925f2c3459a8b3114b6191c093918f2af207121f8c4eb126212dc1f8892f25a124c6a4b94cb125f00bc03d8208924f2a741c88a1291d72c34abd8a5a8ea31d442bd48cd942228242ad89e28ea356b40af8563011e1d4444ccaeb14fa25141c987208cff023c33f47ed91321fb41ca892e913328444ed839312291fb64ad838f15351d462a486d502fe56b40af808f0ba21c9c32a87508fa30d9419b83b105220f1a3a8ca7d15da2674ab98a408e4f0d94b6d45d1811e56b40af85630ba21c865758a7d276a2bb22e8c08f0ba11bee1fb83f50106541a36cc8e10d8a10fa2ffcc230e5d145656c8acf15da56a457485ff0c8e1452368c69906161bea2e8d5ad0ba119fe5758a7d15da4ed42e8caeb14fa0e444fa44e39422276c8af8a1289170a4473e43818276051c75f42eb828604dc78340f78da240d46ae9092811f023c07b953d031d023e07b808f0ba20bac1dd848b280a138c50f42eb81ee06442e8857f01d6063c1758091093e12941c083c70fda03240a988cd27be099416a824906ca1aec97382290056048a271c4e30afb3d540d68ece89c7066c2c58f908703174407b819105d6023c2bf84a5012203aca0280c905960e047c9971920190e062bf857d27d649ca175c0f70ba2205207bc08f01ee1d442e882eb244e3f6422e838102fe138c24594052d2e4032271c7d1006615fc1db83bb1aae2264140894f0162451486f870b047e2fc45ff849f22710e062bf819501724f3423d8381091615fc7ec84cf0fda0f041b4815d010a3b5c0348f13045e09345818f691dd60d743b0871709c6161474f93011e7d0e060ca8fd907760edc39342eb87020654a9e83810ba21d4407b808f0db250140ca857f09a2133c3f683c1121a19fc39082ea918b529409147219fb251b4ace942305063e942c5904885d70404b9282ea8db30e040ca85d11fb21d4407b808f280a15fc26883bb0cfe1c841d792d10db11c8608097250cfe1b66a1182810cc90e062e88381091603dc047817f0afe1d44a11848101723f6426787ed11c21b6446286550e422c642ac839317be29ea390c57d27d60ad450290dd1d3a41f419082350e412316a5293768db3122c7ec815d11d632ec99c940505d50e0691383808afb337c2c58c26870317443a8857f099e0edc07b808f02fe11eca118481279a02e47ec845d02ba0214789893b070215f449394d7093e3e5c4988c2687030edc0bf857f08f6117436b8381280a4fac36c849d04fa24c44628fa528de2812493c3bb076e508c4938fd8927745e4b8486852b6524c62c0858b1189249ea02969b2ce62e3c332820b04fa376c76d819f1f4924360908069010a093489d48eb810a32ecada9479236a0ea41d18a268fdb139c1e3475181ee17442bf95ef032a04043a887ed02da1f1c073849901920ebc962946d0d22) (ReplayFast.packedGroup 6 0x1442502c065175a2feca558cd883eb58a401881f52ac91406280928e93bb04fc17947df98fa1f7c09d8e2a93b727744ed913f084644a24eec42513b92806516894f14d127ae78a865b1e3927a601a80371cb10e060a2838093bb107c213913093b71084214912c93af196c70746358a52149c04245ef8bde18d24e9d6371d7d273672390f920ce297c88149c19a563e747db49b3a04e396c18f8e78855b0ab46ef4997a8ea144a4cac70301be4b224c5c26719e5148e212852292eb16142c18fd692d3413c6f448378c7e20da4b3d2ef28cd257e880858f1fb9180e8c192428acb0b8479444d789ae1594301495ba876465c98e829902f60f1a4aacdff1299254634e85f325a5052e34e85f3029610d4365485f9686217c5528b43144227044068a688d571aac3578a66916b194c45a44098ca210242f79646844308842f895f2929f0e8c1cf897e927f080cb7f49398d2e29fa498c6512be524be358869d2881249e357830d0fc9243632895f48ff708fca0745ada2d216b23b9c7730ff6208a475d3972179237686388dd1e491f0e02287c291bb0d2483a48cd855a0abc82a46d9843e0b4a29cc6d9211d056e29c815b1fd5229e1788f4b03763a8a44ccbfd032e2f6a449c9d702ce28023efcc2318fa393a3eec03526262e9a2bec033047e0a042be47d180ca0f6cabf47c79fe215423e2cf7721d21ef60d68f148ec700d40198d048eb738244af4735849e081216bc2d71c511cbe3978e151e4606ac7c0472f932a36ec0d68da48e4f482c99c4721972a583cb73467f8cfe1c8479081ab1c251c860d681b11b4519de33b851f035a369a384d2c704ca521a2bec0df0afa13048d546ed847e1f1236cd0e5205e350c6ad460781ae08fc30343d388660f4a33fcdb91efe06dc75946778362147a303c2810e122b122ffd37f174d0fc607c83f08bb72e9c9bf8ac487e70fcc7a292f48afb037c11f87f28a73056c2be451f9c2e3e0c0d58f248a2b3e4c79f81ad1b59133e88e8f3d035a3e42215c42b117112362599595096911d606b80d119f510ae2ae8892828304ec0a08e3487e30c8439a436190de049c44e412988fe04a423a435986b2066c3ef43599f0606946de415b82b658bc75b81a91d550cb607893fe865334c47eb82811f790bc60d781b51d850b5e16b819b032e3c7a16bcf7d03423ac2081d62b0206518a0adc19b032e3c92074c0e9264a4a8a089cca71b11023e07f872329022e240ad8b648113023c044922d022615cc2bd8c9d19c62d1c53e942307262baa089c089011e15cc2bd8ce3184a162c66e408fa436022616b8089214a15ca044c2d702260224917818f032254f4a6c881481130b5c089808f05e244248069145028a0cb4044845d065205fca9e8d7b1e7e03540e6872b24ce559c0588e25050242cc0d084cb223d0cb68a2900d028a0c7418893332b0205fca9e8d7b1e7e03541b281cd0672437c396943b0ec641fc1a48358811345148068145065205fca9e8d7b1e7e03540e6872b0e5a499c3d0851f227202241d781a1223d02268068d7b01aa54f479f9109011225443e38281239e42ca044cd7b0dae09e413480a90162022471291cf093e12bca8a84a70532118c31e83f08653403419483af223e4cacb4b4329832a53649138bfe85e30b5c85282f1065a05fc0909273011e044c194942326660c44a9e816d0dae112c1b0849527e65004b28436182420c7426784d1019202146e28361121a0ce4b0086630cca09441408cd523ea34da196c2d705e254f40bf816d02d2429436b8113011e145429c842b075e4bcca36867d0d0a1a446488031065a048cb1480812c8a51f432988b50bb6123458f45dba31a4ea2215c08f02260b5c85282f12a7a14540b681690246508c03c94a5019219946e2965708562cc22e1cd37192a340229cc15f2f7a23342e18539072a3f7478d81a121de0ebc9d589928a732c345608b1d09ae110c29c87ad100e296c598864724ad170e4ad89550ab624e2292ce171e4a067c7f5451585e205fc16b815f214a023c292922b0c7e0b7c9f184bf0a29149616b90a524e5138e36b83af05f24bcc1e382992172429c963833485e3044c04784e305e2441c7ee852522022b3c9138f1b1b8a13a424f90fa8a4b051406e81cd0e5a1e8429244e385ae4294089808f26662e54bbd947915da2b3c52083ad024e0edc79242f185ae4294178808f28462bac215c39513e90bc60ca82d7214a42aa16bc11305ae0bc4209d6590ae50da68c8833a85e3044c1788fdd05ae3dec0c7953d032e3c6a178c2d7031e044c209811305ae0bc4047965906d10bc616b811305e2063c209d53d1ea50bc608982d72cb2104a16bc2f10ae60b5c3034369a84629f41c98b0d166a2c743ee8a5a865318fc05d93e3099e1344651808503fa5be216bc2f10226583cb3982d7065202ec31f9155032a205c0808030865349cc1b28b8f2d360404b9287c685e3057c04782f102260b5c1b2816b22c245f216bc08f05ae138a178c89905af2bb42bb8ace84ef592c6e7967884c31a6447c41138af6044c0c7856304c209dca9e8191214a023ca80854505e2287a13bc113031e54f4b3f8191214a1b5413095010a8a09dc50f4113811e429421582790a8e152485286d504c2023c91381130d3e0d941b48329032a04842e182a505f21954132960b1aae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x62c0014013801e2fa45c68003028e323c03283db0c3a1a3c2ce860b0b465c1c0c5829f2eca0ce45a1897f103a225442897b92f860c7cbdf400997a2163c5ea4003801e323c001846d0319000e0078c8f0d1e0ceca4f80130012000a009c00f191e1a3c19d949f29de18741c5801307761c3465497a7015e2f841b989d48027003c647868f0676527ca77814704f227d40098b931812585c6014013971a019401c80ff295e53cc00980f902321c6c38b8737033208eca784199aeae1bf2004cb8d001e323c347833b293e53bc30e860b17d20a6c5a18199001221443d14199983a2e4c2008be080132fa4007800929e611749ef819917091c3630e868f07161fb45e14401909a46c2057c19b29e5000e007814700ca2fa45a180af181e10040018c18880301941ed8009295e53cc00994a708c25444633871b0e1a4d7a057cbe9171a228c3d1400996862e3403294af001253ca007c00f02a62d4c41581911056003c057811f08024fa43c440af801e02bcb6088f1a3b6237ea5080889057003c057818b296e1b14408882b02924fa444cc7890ade128c44c482b801e062ca5b861d0d1e16741c595370d8a0f046168bdb0efb0d943f6442180ca00e464b8beb17e22d5c6188c5d188e108413f8049249102be00794b702a601941ed859f0b4616843be81012c460c74a38882b2dee524c0bf88a5243600c49398087199e30f45b28c9918a61184057482b801e06043bec77d001e52dc032859d0d8a20ac60797a72a6e2044a5a942f002520ae00794b70efa1b1440880ff2a6e1874347838b171a0d94bea83c10fda237c5f888f0902354dc032859d16d91df600794b700ca0f6c30e868f0b3a1b143be96f7292649041c5927317f630f467385a71636059c54c477d8316003a009cc3b0b1e30e2007c0651702004c5bf877d0d8a204460e8b93184230a4210882b16725f545cb8b4d180a2dd4a598237019a003a415c065183a1084a508bb90806148460b48118efa06543be8b8100262dfc07f86c500ca00e41ed86810d1a1a1c2ce859f0b4619e459c94a108064d5454e8811049e587458a8bfd063a51c4aa094b1170e1bf438b8c230856486c5a348118782004c5bf877d17022ce4a50868f067e100c54e86c5178a309441593550c1603fc30e829b2bde1174bea92871021309630e868f170e55043f683b722b9308e66c8bad2b722f5a415cce70b1633823bec3c10d8a1df45bf818300ca0f6c30e859d0c160a7c5fe882a97b701942ce8b5718623394650477d8782004c5bf80ff0d8a060c309861d0d1e1674305829f17fa0cfc616836d2faa0edc8f48bd322ba0b540a494a108ba157c3be857b11fe2f6a5e9c5a30b4215844bb90228efb01945ab8c310efa32825bfc18f002606341e0847f01d618741b294850c160a6c9ef80bd004a4b343c44a0581fe301c06b8b4c802701941ed8b8d00265bdca498a05170e2dfcab18aac970f0194452921b188603d49398bd319b12816009924100ca0f6cb7b92731409004e5c38013183f334cb8781830fa1004e1b28183002653ac45292330fd92e1e1e08b8697eb0194a6894e517e9303ea7b8b4c970f2e34309861d0d1e182c5f486c506ca5f541db948529620e2c16a814905362e1cbd388ff19512e1e46f87a2970b2dd45c2858f170d2ff603283db0c16168c127935897d303fc60c80df180d2d4e1b29622953b2a74032497f80ca00e437e927724ce30645f093fb169923c60328039039a49dc395897f24ce2d4c63388f117d12fc66068145192d2f6eba48cae80272e340328c9719262d5c0098b9e97a74a045d64bc5802232845cf8c31178a08f443f4bc380ca325c5cf94ab17d51e8e5c080650072474c93b87a324fa30725dfcc05046a30225a1cb432f6e08e46174147828e31fc60e4b83809601145c14b8d80ca107c2108cca97035374a734b7f80ca33646678bad00262d925bbc06500721bfc3b3835f18b65ee48d54b6d980630345a6942f185111b623f846c96a32f346474147828e05146044b43af6e316a5a0c049008e2efa4bfc239046630aa4bbc07300da134a4b2c97712fd04de09b8c0902722ee209bc13702862f0a0f1ca470b3e168c11681e312c92cd6a1d96d104492cc60ae8c609657090c11a823b202d2c765e9875e96331b548d44b0da736196c6e94b03a14e0a6485c91ef041116c624185b096032c040d681a11e8d2c0675f819b1d4d2b367528da91d792b167b081971ddd2b066d78ac11b8606ac75f4ac18332065c6cb4aa39c063f4a3a8c75115463d247604ab99f920d247d54aa79bee3f1a552ce19181e3fb2551c1a103363aa24c4c98921292a7620b842119850fbe01783ee932f381478781ab1ee90e06afc899685d70e04175926f1f992a6e2cf86d508aa4e12546d4752ced280614c96c5053d2796a5e91f3041926264f290fe92d30be4a6c494f8e1251ba156c2ad12d1217e42f8a010752217c4a7898894d329a47808f0f069241924c6d02113190ace32782b29513106477a4a699e020d1c1a28ee094c359ec7758f0894bf297c0a1945e94bf3f3c09f8e5094b338c4732834b1cf1293634885129473443481c90f510525062156c2a9055928b621390ca9443419484782ab1c0925d609f8a2092bf4e844ba895e8fbf308c3ef4a21827238ca33ac03119e65cb2288c6750cf6) (ReplayFast.packedGroup 6 0x530400796f72436063c8ce8195168e2ce413c94db187a297c629801117cd003e03283db0c36182c00d848f0802002451180030c2618742af87bf001e055c65e861b279e2c7c92e401b800600240a3887512d24f7a00bc04d10e9003e05a8183022100263478017001e1004004833b067201941ed859d0b4655049d6811f040e01c46314009802e003c2ce85a301ea003c03283db002e5bc4004817f2482000c361860b0c3a0a6c0579423039a1004004800f002e01941ed96f72de203ac00193ad007604dc00886c3015e05fc92086791ada00e42cf95e91676006c12c820f078e0e640a492172ee6201421187cd11325cbc93b4009801e005c2ce85a3001203d6aa0820a801301941ed84010cf2000c3618d6d00122e4c604948f1819002600b800f080201941ed867900061b0c6b68149078e0e64a7780af2dee5bc4075845d0072167c2d185a101fe00249d6818f167210841078051006255a407a8b3b242e1a943259773100a108c3e693d30b9a4754a058b9c884301941ed86791ada09645a089f50b02213c201c0ff00ca00e42cf85a12ad218d42bd960d190a33248ea400f802e000c03283db0c3a1a3c30585a3001e11fc14f84010d86100c19d833903024d641c58071023e329463183c7018e0ec2201c0030d8618743058017001e11fc14f868f0b3a168c1058811185a2f6c201818123b60e2c3f688990291100e00b800f08fe100400185a30c3a182c14f859d041653bc25f85550a320f1c1cc814913ea0cfca2889fa867f15bc0a4400f802e01941ed868f001e0cfcb83833a867f003c00b87d100061b2419f80bb17f90cfe03283db0d1e5c1c19f400f802e1f442ce85a3001e02ec105400f8802005c20194ef001d100e03283db2e0d003e03283db080219e400186c31ada15541e383990292100c4fd806507b653045f4803929d2475400744038b3a167c42e8855269e2162200c6c7000502be30e860b053601941ed859d193231ac6738c3d2f1a3952043c065007210c203ac72310e9005e00b80030d8e1a3c0438075015e0ce421c861d0b3a182c2d1951b0e9601ecbc7407580061b0c363868f067610e42ce951b0e9601ec03a918b22de083493984011931021e305801700061b1c361806500720f6c34785a317d253040438403063a0ce4210969526b252c4038846d24360644939872318423204a5991d488db019401c93df243652cc939843198424754640442197d209e4892817f248249cc6108c6b190252a462082f502864d72201c0870006005c057d1db2bd25b0490d810128f5021e00186c3002e1b1c347859d0b460cec043820b041200841228279224a01941ed86790d1e0cec6b694c117d200e40c7921b167249cc09b8b4118d652a48d540878006182c0578017802e000c2b0951b17a645b48c5401780061b0c03283db0d8e187430585a3010e06040c58561053e005c9ac916d279d005e34786790d1a1a04b31949b0b3a0ce461691db2bd204dc59f802501ea1e248b694a300ca00e49e7918b0f32032415282f3002d021e34780030d8e0cec340868d0b3a168c2d086790ac2021c10582090042449405993cf2046044427f9662810f000c2b0860b0c3a0a6c04392910ac2051cac1818c810f5e240438146880301942ce8ce7187a50bc5b241cda4fe300a0a3c5a30b421584811818c815f065430e829b010f4f7c43a40138b3a217c655400f98f6316c32d8c88801304f40a18b9c800701941ed85a30b42003c6478147000600240808723015e2f3400996f7292622940bf902318c633c493980871842333c5b28d0d2a9502be347807f04a20ce4b1140138012060400140098006003c647806507b6182c004801329262f3421d807100f6564c59c88de8027003c647868f0676527ca778009028e18742ce860b0b3e004c5e6878b08da08bc12596410536281422e83c707320524057856f18aa2da45d78c3f105201240ea870f0fe502be6478bcd049608bc3c584bf0bba16742b184a3093652cc54e8b77208a096a009c009183e000a004c00f191e1a3c19d949f29de27d2001c00f191e1a3c0018009179a01c4128833911e2000c0c74009800649040078c8f00ca0f6c2ce85a3171a5bdca498009182a10c40cc819124e62c546108c81187a03fc561400980ca000ca4983db2dee2294920800f028e2fa49398cd91842333c0e680890e5a13943d085228007003c647861d0d1e1674305859f00060e2c0048bcd0f1611b412582512c820a7c21083390fda157c8ed94a10292100c44c8bb9183a2f84bdd8c1709d2224a004c00f191e002460a8431002602bc6078065171a100460c8be1182e022c1e593be880353cc0cd83bb195106665c191af1899004e004861d0d1e0e2c0078c8f0b3a168c009976506720eec3f68c0d17d6066c6454013801e000c004818b191e52240a394eb023e32948d7801300c22efc13c861d0d1e0e2c0e6872b07760be4933898717ea2d62009c00f191e002460a84312912000c0c594eb023e32948d78c4d04f22e340a38065002630645a680d9297d004e0078c8f0012305421894890006062ca75811f194a46bc6268065028e00e407f974680132e3430e868f0006003c0a38c8f0b3a182c2d180132f4e02bc14f8c0f2eca0ce40048c1918125eec601927f180e203c2be4009a9e6065c8ed8008815f)) (q (ReplayFast.packedGroup 6 0x252309c0032a25043e001810e8c17000ca8a45eb80065472195c00306551736001941c8b47000c9fa45a180064faa04ec0030139167e00191ca89fb000c27e459d800618922c0c0030d2515f63ed86608a47098c9604521874e58f2236c3fd13e510c633396c2885706ec75f4421a692080c362833688071154b124401875651721acc1a51e050cfe6fc8de10692366a178c2330472404a14dc3ab12f508ee2ba8f4e844308d48ea4207999a57320f1c1132bfd073666a8665161a196cb659626833b09049644199837606a476440f582b603d4453962f1d55055eb018e52829306a44534147828e05240da81a9037a36aa0a4c14706b23d540d88dd0828f051c0a48dcb1e9505260ce81a71b61051e1ac8fea827f11540ba8317114104de1c886d0823f057c33b41118f8e1fc2086c6e3182503feb648b6281eb067417840f18d4e1aaa057c653044102b62ad91f90faa199c221866d2d0a14ca047c6d52999021e14c891680eb08fc38c406b86425552032c0370bd500ee4c8899280431a149e4401b82f61ec200bc10d2895004e31c87968023106c290400f84764c3a004c13f0fb9000e03283db0c16003c039806d0022004cac98011001e00243618003009e05ec9208b7d11c62fec0d58bd68027002400b800e80230024007805300a2013c001868f0b3a167c0c386c70d860cec01094ef10ae216c4248b5b0e622f3a004c00f00a6013c0018a9d001200440c2817b24822df466c8cc517ae14845d640118022002403283db001e01b4039860b2b250046004806507b6003cb7b80128013003c038801100122d42009c8f700a6013c44e88a508562e8a007c003078a004c00d8003001e03bc21c860b00ca0f6c01d81852b2500ee00986c30036486c9168009001e000c28c84bf038e1874347859d0b3e168c19d92950292481410580af29de2cec352803b0fda15bcabe8a0a8077167401d89f68027182c00d8003001e03bc03283db0c261874347922d0012323c5e6878b0876092c128959306720614009401b80060f140048003030e168c347833b0b3a0624a75820b29de48b400d85190aaa1b0c616806b17b5006e0048003001e184c30e868f191e2f343c5824b04a20ce49168187002753bc1de82d51626322c62f8c772bee2e82007c003078a003c90d806507b65bdc305922d0036000c309861d0b3a01d436183bd010e004c0c2829f23860b5493993e92952078a009c61300ca0f6cb7b861b0d1e1a1c2ce85a3067649cc10587092952004a043d273015d01d6363801a801f48b4001801b078a000c0c481870aaa146430e868f0b3a182c2d1829f0d8e0cec10594ef001e01ae00181c70b3a167c3f681490ade164c3da87b30dee454c9218af5142a286c34b96c28037000c0048011245a486c1e2806507b65bdc30580030c3a0ef49398cab1932333c6408c6b2bee2eb40c2817916ca0a7c5fd828108c20dcc49440118d1e00240018187067606243e88c8f293e53bca75817d0aaa186c346859d0ac2154c2b1814913fa1d6c3f791532486167c4fc400f8d1e0ceca7587d100ca0f6c62e8b9f18622d5cbdf963518e900261e1800380ca00e4347859d0b46000c00484010d86003c039804f00860144029806f002204dc0888cc900ea0ce458a97c504f2006c3ab845d0fe601ac5ae401b80121004347807506725f1413c859d0b462c5418e80030d86003c028811100a6332403280390086013c00881370dfa1c5c00d9267009a1f4405687890302021cab19343112e16345b040758012100400186c3001e014408880531992019401c8043009e004409b86fd0e2e5b0400d403b80ca30c42d38ca08037014c028804f0d1e16742cf8a23067a53bc424885710b61c945e78c8919424c045d9400f80061b0c200800900ca00e41ed861b0d1e167430585a3001e055400d803b06722c5412697c50926300413c94c12436064493987231842339c6408b89011e33c40a1824324f100ee305801b0006003c0aa800900ca0f6c03a843901e21d5cac9817f275a00ec07a4075801e000c03a80ff0036064207fc01b001e486c0bf806507b65bdc8ed947a8037000c00781550d861004004851900ca00e41ed86810d1a1874347859f0cf215540c0838b0316006c18e8339171e0934be28ca5180246bc07294c10fa218d490685612a7a0664b3180110ac60eec17c8149182226ec4c380a7100e1be42c980ff02230444121823718890446644823518b103fe8ea8b008037003c00191db001257a4012818b0302055400d843901e203d665d80c90f11006e0048401143a2d04a6780030d864a1c09b80111022019401c83db2982474c3b283bb24ca052458083ab06b9003e00186c30802002451194ef143a4a1c0078b93281a3022007c4010012288c347833d29de003c00d818f0c3a000c3ab87bf245a1b0c22e806507b65bc459c8011026e28749438b4101ea1fb419f83bb01e2100c17e92d116261e0ca478c7681eb019461893b11941006e20080091446000c361800f0eae11fc078843929de1a3c19e8065245a06341dd801b0a523b5c65d92d1162647a4a598c11084632ca00dc0090802000c361800f0eae11fc51188110d1e0cf4a77855f01e2167c2d0960d279e18542bd8199187e100c11e8cea801f10040048a2329de000c361806507b61874305859f0b46) (q (ReplayFast.packedGroup 6 0x14490a815f0ac6230425f8053009e1acc5be88711002201c90786f70df2185428984d50a6a227a30ac5630a3218542c8885311d20ff447346ad809a013c35684e50cda15e446d8b7d08ba2e2c23b95191b65236e4bb866c9187460c37448818ad6159c46148398ca2014c02893509033014c02684e9033e387a375c053009e15dc79f913909d24512371d4fb27722e62336c8c111721b8c458856300a60144026898b12d21bac4b385551cae19b4438880510021d3437b83fd25fa22a44278839115a21bc92983a72c7a2062336c6470c56220436f87ef22a65cd4374924311b619b43d78a80910319a444f87af1101262e2b1898b132221acb9a499193221554375499190021bdc01183fd25fa208c454884f110258441c9881893171bac2b085550c56158c0368053009a05c49238b7b0af22dbc54d934b0712293c1cc93470d32213a422c845230220ea46dc8db110a0e8c41d498780a6013c3428a4c92ff2dbc1c442a1ab8609a41dd82a1030645624b4c55f0dd5259e90a857a903f1a64bba46ad80a60134027881e8c9b1ab432640978c76025a4a2c1912daa065249ecdc9034e068c6ce492d8d864dc2075c0eb017924a677d90890692414a206d1510819237e22588de922f1a7c8a78580921318fc133859c91ef02ecaad48f1804e453c1b381f291c710449ab48df8c7e167245ec63f0b3a09ac4c5477384be0e4c3b9837489af1abc2ac84d6916b4f5413d48a7a7d2064a452c9090726273a451c3af116a4b1244ccff31c3a067c7954897836a22560d78f0e91274e6cb5d94d4911b19549574875ae62203a0d5cf270356386204ac09510cd17367b68f03035637e2282c5cd0a0a4c7a3bbc3111b991b465ca81792679045e9f8811685470c8415193008d1b0a6485390b90e11105e0648031054a4c821d9cadb0ab62bc2089c25718c1035606a80cd1ba102c6058922b077651b2058d22b206202ec31f885f04d21b5c94b905b0da24d1417c816d0d1a438c01883eb091e124c446818102fa0ecc058867b10e902c61f58d070c7e123c22e827906de16ec0348453094212740998573244e398cb008dc50b8602c4aa48dd11f623fec7f980cd082e475c1a48ece8163035408980b10eee5512446c69110eb1274961485f863205a4965485d84ba0b8499b48598d525ba242bcaff25562bda2f0c5e128e21b2a0ebd19b03ae4774b2345cd8b9a49c242acfa91bba067c76f46e18dc227641ca839112591b8654a8957071e2832142c6390dc256bc14247bba59a5912195d2e90d3a1704a3b9645065658c2233c45d07b6553c2338441081b12f45dd84b2873f2bb41b1c39f14fa10344ce83ad0c9e56a44528aeb15d20d8c2aa90a515b249cc2ba86ef100a497c3d387bb128a09a405d92050f7e0b7c0f2943b0cc212fc97893f3092a324482d90c107b64dbca1a85af15c91eee3dd8ae886c72ba41b189450f772904206899d05c20eb4ad486a908023d5c40285dd0e9a1f04b1e820f12622b9a1b1cae915d60e7c53e88a5148223e4a1a869706220d8c572440d95d62904576840d13ea0e7c53e924715b215d43dd8395128a4cbc55680ad15d11eee5768ad90aea1034a1a95a92b7d10361cf933314f90e7e20689f515d22904576864715d65dac3508801128a1bdc3dd943715ca4bf42aa932f073e49ca3ddcaed15d22904bb588010dee459c3238aeb0d422514402840d13ea1b4c4ce82630f76215457292fd2d3a1554298839f15b121565768ae914825dac40287cd0c8e2bac3508945081a27d49a4893f0bba568a206caeb081a56a4a1587ef22a62bb41d28854881b0c2c18e95a915b2059c575943507224b741ce8a40873f2bb45208857114a0d945c7916122fa158c34f8aeb2b520c341cf86a910b21a14348855102be408c9b6899d05f250dcae48ae515d2079434b945d100a497c2d585af0bbe0f6c573840d011d21661cf88a506ca2e3c8b0917d0d3e2bac8bc8dcd06c604840f281fd15ca1a5c42c885b8d6619da42cc563114a21645738409010a14ac0e8808890b356a4955880524be16ac2ef8ae890af0c4c0fb8dcc90ab485c57392a9278e2b3a412c56f074a0e4433788250fde20048b248218ab22082426c56712cd21260c8818f29b24fa45c547c786261f1a3dec7bd1eed1b8631c86e088f309ac89e446f88f211bc2ce482b97ba280c613481dac0a0632408c2492bc5203e9f78d4682b71a5c5774149a5ea4ba207ac15b029203d23f8d0e5276e45fc4f347dd98de5d14018429b875a0a6a3e8d74112560e4448747c783ee0ce23d8c69d0bda18f497047a3875e48bc979946d02d205b47c3950e8f4302cc06394288acb19242b247998d6633cc30d4797a92a27ea1d9c3b322b91e2e32a884a8007000c58c478980062792280c0030a0103a600180e88253000c0944757800655b22e8c0030ba109ee001827a8e63000c992472d8006518a081c00302051cae0018fe08587000c1614725800626b2391c0031f2d1c6600194988e1f000c96c470d8006392237ec00317bd1b4600191fa8d93000c44646ab80064a8a349c00324b51a3e0018d6e8d1b000c45e468780062b42239c00308e51a060018b108cf3000cb6b40ed800603b233bc003127904be001812e8b73000c2dc46258006562a30ec00326c1186e0018b908c2b000c54540958006) (ReplayFast.packedGroup 6 0x29b201ecab3156a18ac13189e1075a1a6401e8a6d0c2e5ad451942638c622acc55a82630bba0a943238365088229b41d18013126e24fc5578b8f0b321a5c51983a30d9e1aa490f830d2ae65ad440187e502be155493984d510161542220c777287624c2131ca330ce229b413183a3088218c455986470d9e1aa490f9573100a20041b287a70dee2ad4619862b0cde24dc7ab81e5127e0b7c6e68aaf0d225a7497e95c90a620542338c4410c6228cc3bb8ab503ca19be559862b0d621aa41d4921f1eae2014170925f126e575c3d88aae88832acc4f08a33243e200437b8ab507fa55dc2aa844114d918c6558866f0c6229b45598ab50c562ac433889e10d3228cc1d48617243119c65588ab30bbe2abc3188a6d0c8e494c49b825d05c228cc10a83a923be487a318cab3156a18ac5588647074600f400989e1126e19c42ee85df0c6119c6558866f886e28ca318d349155d185e2aa84418dd649ca159c7af0ce20e9499a42018bea0804a97415195c60acc0a88a7a86df0f0c1de86d085672b8456f861715be2b84571844112864ccc4cd82e104ba19241cf862b06de0eb4402874d0f4e0acc3e096f50cc202fc1078aab097e112c3188add042a28fa318c65112ce12e230bc9f30d322b8c1b788010dee45acb61894324e6185c53d815115c5185e058844195c62b849298adb0c621a5c134836f100a200492f86f725fa155493980bb10321efc95b861686df22f41cf415195c20e7c1d288250ade27cc0a8866f11721fbc56d91651002459c9a089430de249cc9bc8aaa82a32b841cf882513e60e4c4a188bd100a1e9c0a893490de224fc2ee8adf15564dec56e4151873e2b8441289f306de0e4c4a188bd100a497c40086f706ca2e3c56d85990d2e18c497e855524e64cbc05d863f1336205cb7081770882064c0c892f1092605441ed84330b5e0ee4b3748bdab6e28fa45cc66f2e9d22c66ac8fc301ae34da456c6190c22039c04e414f829e213a364c14f0d91193e327973891530b7cb7a4375861a0dd209bc263026d228e2cf96648033006448b489f803223c244ec0191179222e00c88a2882f006420b40b1803202c223cc01908f11f7600c87dc8f3300643cc47a380321e8a1b4c01906d1221600c901a83eb00640fa45ef803217ba31ac0190c6919d600c867482230064088472180321c822a5c0190a95220600c96be89cf0064273436780320d9a044c019011121ee00c971c85ef006417b487180325b9a047c019011d21be00c88fa90d70064b6746fd80321bf242ec0192b61214e00c92ea8fc300643f0484f80323002422c019242120fe00c9208907b00648f6483b803245c241cc019234120d600c91a690330064860480b80324582243c019090d1f9e00c91988f8700648be47798032416a378c01922a91bae00c90a48d5b0064818466d8032408a034c01900d1192e00c8e888c2b006491c46038032378a2e7c0191a7d162e00c8d108aff006467944f1803232ea1fdc01919710ee600c8ca286c7006463c4361803231ba187c01918d104a600c87e680630064018408580320212039c01911c101c609485a10afd01be03794df157101be4e98ec280db01b488e858f223101b62c2975a80a70c343b940518c5e2172027c019089646cc48492db08f101361b283c6808711f42ce402387761d1a00fc1b71d6d00760d18dc680330074460801f06c62204021804d009e007400f88c10af6008c1d2807106de01bc039806d0032147c40a83b507720d8c02887ab02ce231c6de86f11ebe3adc7b58f71061e3d32021c01f113d008e437801d113a23041d586a9003a007c2bd83630cda20e425f804d009e049c6d38023119e23d4956933b0ab21be495c4023803a007c460857b009e0eac0938f2500a23bb410a8023110a0ebc41d402391820eac9558801241e200c3ce804f003a007c2bd8053024e3ccc1fd80511dda08541088f25009a369c1b1866d00de01b4038807317821f3c28c851d0f86346401183af1116006443d855908fe3ad2011c01d003e23042bd83630cda20fc41a855908fe1baa00fc39f0cda25dc45c801f1072157c01188ad118215ac353866d097e010c027864b2486230c4028801100e146c45887a70dee1be4405862b07fa5bcc2ca884f0bca072c40c836523aa3c22011c66d0abe0074bc488c11172007c2b586a7107212fc0298051004622b4458864b248618ac4028803100e1e9c3ce87292e665bcc33088a90bba178c2f280970ef221bc1b083ab09e214742c581bf0386057c068953522f655c42e744f180a2013c77485c709e114d63149732803f227400ec01d1696007c4748053009e00742878519118219b425f88d50ace20e447a8b7d0c05007e00e8b4b003e0d8e1b188c0803f014c027801d0a1e1464460866d097e01b4028804d00e615bc269844b242a12f48c48643003e1a945be88c2803f23042b7866d097e2bd4467883d0ab20eb4a28401d803e0074039866d00da134cb548051242a23040e38563097e01341de83c505a621ac4dd8b7d25da0d8a00fc0510cda01b4039801d242a134cb5488c10ac612fc00f88711002201c37b86f9077a0e1c4c38b7d0c29007e00e817d02be0144336806d00e6485426996a91182158c02683bd078a22344388b7d100213249078845107d007633688db0d5a0074b54801f02ee)))) (q (q (ReplayFast.packedGroup 6 0x309c15c84731fe6017c03086c306ba402403887690f2649f217ad00301b234dca6c80d282a70c9418f8e5302a63f42155cfb103aa03446e882df11622ea480882ab1fe60f2417a82a529b10f2616f88b1175203446e88091178e09e423d80630e7e1d14399878104621694a4b84eb07923fecbc183fe85eb502424f8ffa85573ec4155899120220184ac887330e9e0bb2155d0110b4e108c7d8823905be0aac6e889912b221cec399879b0bce5e0c24f874f1752264411c82f4932309f47ee40d3adca400c0698dd0931f0f045d4498b82fa573a265cf8f1e72589c0cf84cb1c45261e1d583a5144925de1d5973e92d3251c0f38958928700e48ea47fb81ae0a043fd49379f0a3df432d8f64841758a4105492785c242720f9c31303e523ae4758373135124965148a2b0ace28c204ac6550129160e25f88ed0b0e160c7274115826a0452388c0d70e2124860908084919b05e45de824f06750aa64668de5055237ca08ac047006a045238fc71f24b124762c4839e836706cc0dd81bd036a36320a4c14907ed23c6a368b028d1b0b4ca6b82d48cf3099414f860d0d19138e11291dd255d12e6b4f902b064a42ea1dac33104d205ec1de838886630cd4198826927321582198c1f706622514134939906624a5485c90a705321b5c0fb83bd0cf24564a3084b8866b05c441d433184d2511c14c84e3066a0ed413494470532138c19a838b273205c4198926c89c709a49cc8921123a0ef40fb84e311e1247614c946d25f624749824921853209a4a0995cb0716247658182512c89245e1de915c876b0ed48ae48b58d62466a30dc2510dae186c45a4909842a2bd247dc181011107de85c90a70532572c0fb9581266623ec484818102da1e64044490982021ae430d816d00621e641eb918b2d1923eeac081792b9523e611f823520a923d643693e90329078eaff8ca71afe068c0f148f191d21bac0ca93e924e6588c03c92d117fd23a60b8856091cf054cb11477584fa0c943ba48e1af7a2af4bd28aca91b70ee4bc8406d80da3f9cbbf8fea9043011caef400382d605c4b8f80028dcf0b34a7f437b84be0e4c2b48167232a20841bd87ad0cd61fe437342b3a5aa20048b392ad0f5a0aca46ac4bf229922ce05f81c290af2bc442b89fd116e22cc54291e71295003e81b8e852176003c7bc48bba0ea426c1558e16915b137c1ec4719817622ea369c6d3124d174622585d08b7312c438c40958b72025244ec6891139175601785d483af09140eb46b58c4222b2286c92d0a1910469b89215049610444968651097a0b3411286b5232601e4a7e48cf853228e229cc2990a71023e34f808e8e130344a9a41f5890e07d233cc6790e111c66072871891430d84450468f8d7e1a3a463d73b0319230e31184b8917b2cf40f38b28914b229445e48c194560e4c49048a5914a0e541c8891c917b2494517838f139d229645289c4917718fc187844f25e120664368818917325cc4e18395120d227e6da880e912f0eac1ce89de90e729644398e67069238d2439c347068a38b23e0ca610f81209e8768f19036e382a40cc38706324c52405c9b3276d1f563ea8f1b1ef606b487747d5912e3dd40dd8ea8809f18fc02743f381760a64945924d08660ee21eac3d507e500f6252803c8f8341cc5308f23069243123d8c43d28b11ebe68b8d23035a35923d0c10f02ed1dde31a86b3219a145c34984db113e15fa3a0d59127725022391c28d052a17aa379c34529c21d045cc46e598ca30dc13f8b5e8da311dc9fc46a1887252b234dce8f1c8206b471d4633aa0215ea2fcd0ef1e1e06e470245ab8f06392a2d4c2bd239d147e9f481850e8d111e28f81b3888e06cc0d78d9a888f36c40dc8eaa886310c41d583a7136d10c64be83ad14b90e860f38af286171fdc40284310fa9079e57f8447150e27fc2d281e903ce0c2c99789a686170e4418583a1104e2bb2223c9ff088e2bfc4a685a910e6156457645a995fa27fc2238aff129a17742ef8af90d6256f44d392e7245e4bcc0b4816d0041111e05881e795fa27fc0f380130c66177434d85df15f2111c3f787ff15fe4a9cba6444795fe156c36f4445876e5912221c445088e1bca1eec2432525079e55b8afd13fe2bfc45d88bf0b562bb42ad887308861a6c26085a92d864a0c95e91e3250a0f743fb81e70f6a1f6c3ca85950bf247845fc8145189119c650984c113dd19be1cc92e280a31944028464f84ea05b41c44631ad5e0e9437245fb8ab217ea2d6c5ad0c9d185e32a937484cf099c76245d58ca24b6a2d7d3e9031914de29b8443002516ae2b4839e8a6358540c844418a22126c5b842238b3e048a01ec0e70e45004e55b8ab504460e7c30b8a6d002620944f04013956a088c1b28b8f0c2e29b4939839f0aaa2acc315803d131e191c2b783a500261bbc49b880505f250dc405925f155e1f0c34b84410d22137c2a38dcd03ee1e840184441956657242a881e503ee19b42d585af0bbe0f6c9d48ab084472ad41118ab10d4a14c434c869713c211045574531873e2ad4b958ab288832ad401e898f1566191c999943714da24dc131c3a50025088e55a8ab3044617b455792fd0fde454c2008a3284472ad45598a3304462abc34b88f8844700f44c786530d62175411196472a9e28cc0578ab51566191c34e95ed0f62554449b93330d42) (ReplayFast.packedGroup 6 0x3ec4123801504f201c48088063201a03a439880eb07a63fcc8d683cb08aa046c1d983e08237018c03087870efe1ce43b681ed07fe074c2e2822681d303647d88247029a01d405d801501d23fcc219865107de089a074cc27029a01d4146829501da3fec00a80d91f62091c1488fa504f201c480880610b4e194411381d303da1cec3bd83e2802b053403a80bb04f203647d880712022017c0308c271fba054c0bf8e53002a3f0c1488295057e3e9407480eb064a4ef40f8401580ea054c0bf8e531fba053413282a504f201c4808805f00c6018461380d11ba2127c2f58ffb052e3e94192811b0e2a1c6c3b687530e6e0bb40f581f1002a177c1ff41539eaa3f7403a814d0176099406c8fb100e2404402f8c2702a63f0c0688dd1059a17ac24c8feb22b20dc414b948d06e63e947f987750b4e394c54c8a9f14e6062c2ae900c82a70be40a6c14d1ba203447e180d91f6201d4123925d0576309c15f82b50e4a024c0a3414d81b23ec403a80cb184e024416780c881d716942d384ef1fe503660a9807100ea03646e880d11f8603ac0f78fa503aa404406582191fd60abc0a6842d0866505c7fd8ff304f21d0210cc0d91ba203441dd8fc282a703646e880d11f86054c15783bb1fd507be148824d24b9054e07580d91ba203447e180750196054c148877082a703ac06c8dd101a23f0c03a807120223e945cc873f0e66054c7f985a72b2253ec13c94c50695054e7d28b990e8a1e0439f873301d603646e880d11f8601d4065847b0866054c14a94c52b3e169410d4153819601d4219847b1f4a03646e880d11f8601c40318c2702a612747fd97830eb20ffa0a9c6ab01d209e4a9985a5046103ae32a821901d60a9406c8dd101a23f0c03a8153085a10cc7f981ef05224f3425e415381b237440688fc3184e01d410c80eb054a01c40a98ff303de0934aec85a283df01c48088fa50696313a0a9c0d91ba203447e18c2700ea086407582a5019611ec59685a502a61aac2db8fa5069607ba0a9c2a50522054c17b421981d60a9406c8dd101a23f0c03a80cb04a608647f9847b0866220404286d1165a46742d2829102a508661ed80d91ba203447e1825301d60a94038901100c2032c10e82190e7e1d1438b87812a423fec21688810fc6394c9ec8ece843b03646e880d11f86083c03a807103a607547d28291288a4982075c0712f0612740389783085a01d461380eb04e2168a10dcfa506961b8a075c0d91ba203447e180712f06125c03a8c270e6210b480880cb01d62f1c39284811fe609b415b91631fd62c547d285a7148605361a2814d1fa2094c04240d981b201c424f978281b301d4a6c821b1fa2129403a8091184e03647e182b905821c947f5827905220d147d2834b17950366152821b094a01d40488061184e036439282790bd60a5c7d2834b03aa4f840f540d9854a086c7e8805f00c20b2c06c8fea8437309c065807504363f0c252820f043a120423d85a129b201c41328255049e576212acff300e240447d285bf0556169c1748946843b309c065807504361294048820f017a087413283b705a90876a6c807484370244129814f0e4658120a7c48108e202ec309830481b30d1458e835c81ab1ac42ec407580ea22c469b80d501b2400c0a78fb104f2017c6138fdd04363e9414582930bd5086e0ea83c107763f447f5831f068a0d6a0a7c8b11a6e035406c900300e20af424f84a52c8e465a03acd3701aa01d406c8499200501d669b80d9200603544588071019601d418294a5099a127c129824d1f623f447d2978303aa053c1a283491fd63b3c9448790829f017c0308755043501d669b80d92006035445880712022018c0658c27054a0b0415e82c50572184c7f58fb1093e3fec03a94cb1fe61904a9083cb0b4a2c2203acd3701aa0364801849f1ff622c40389011184e1174237863b1fe60f2c03a8439201222bc3c387432812074c0ea97911f4901d669b80d501b2400c24f8ffb079601c4bc188b120220184a90878d0f1e1cf43a19653281208747d281d3029a236a038cc2700e210ec17a80751a6e22c406a95a704aa0cb415e82c50572127c24c9661282901d617a8071184e01d47f5814f1f8603446e882d129b1053e9e695a7065a1204161407585ea309c03893cd00ea569c12a832d0902184c6e88257029e48c212bc07100ea01a417a95a70876309c32a85a3056a3ec40a693f72012018c03083c101123f4427287a480eb01c417a8c271f8603446e893a70bd61ad4038843b1f8603446e8805f05ea0e6415282571cea309c1678fb1029a032c9d385eb0c324f7c22e948d1fe6018c24f8ffb282a0f2c2d283e10f0e1d0c5cc8fa5051e01d41b38fd0859f024416782c90e4901d673a8fc30732309c147831d0242394c03a83451f62476416485a2851f51bc147868c84af3fac125825704a23ec47e88fa506961bca168c09105a20b2c392434b9f4a3f4418f8fdc829b0d2c1a28ecf029a3f420a9cfa503de054c7ee42f580e2309c17a80d51ba234dc0688fc3051a0a54148843b0e9652348d9871e85eb0bd445894d900e2032c613861d27fd0bd60388c2709d618fc2f582f500e113ae196807085eb099435a407185ea01c41e4c2f9175101c64c78fd101a6400c06c8d3727be034c5d482f5057a3ec41608feb068a0b1480180d91a6e)) (q (ReplayFast.packedGroup 6 0x1a8c0f9856f0799021e03585270a52516435f8085048a003c02186b300e60ef4b55809f0faa05f4043409f838e14643f686e1114a46d42b483ab016a034cba14087802e326c2c0406b8a4e14a4a2c86bf010a091402183c500e60ef404d827905324fb40c2817b031202ec2a88337252a49cc04f80af00d61a8c16381e9036a35d2007c4fb09fe158c2948527010a0f140398043077a1afc12294590d66028c15280af2d56077400780d324e6021c22e96752c86091c0c2817b043e32344f490b71e1e43c4873908f132e3a049468975008e2dcc251959905e643ca10fc7ed0dc246d42ac885681a70f140698247031243b484c827d207d034e15283c50a3201ac10f80d3030e202c489891b12160acc48a40d3a1da431481f8d65063e034a10fc1c7030a062440590ed2132448448c8659016901ae15283c50cf259d40c28189252a3a3487690c52132445c06f806a801f021405782a50ac61afc1de824528b20f140e385190d460b1c00780870b261ecc8a9821f0cf205ec0f4421f879a490c912892283d314640e385930f66454c3da86f70cf2501cb3a8189252a26246ba83731502490c45e8a7709762a82043d2732cea508a007c2c70ac60214122945900e6071c28c8279010e06140bd8189001e49ccb21897703d1003e351821f236a003c85d83471e31087e2c987b322a6191c91280b5001d021e16385630d7e0214122945900e60f140e3821f2c1e05f40bc80172b32340c2c085c10c1a1b948ba9593009649cc66882fb010e320c4ee8ce8843f09e43518519043e164c3da86f7049a1584b21875b238a22f2126c1930d262d9c63682811935087e2aa92730326590caf48693005a45d20eec2a50ac601cc1e281c70a320c7419b8187030a05e40ee84bf09a6128cb21821f0d460b1c2cb87b70f661e9c8a9872f167614d49218a62843f0a64123942301a61eba0eec29903ba508c10f8247848e09346a7827d1a75093614182812039091e817908f04fe356a10fc2c7043e1ef4123824d1ec606b4778424d8cb609fc81d42479a9a196c6b0421f83e6087c0d68d1d04fa347a10fcd131a36196c68541f385060a047ac81ad1da507763d780d30d460b1c2c989891aea1ecc1b98a8122a6490c54340d3a1da431484c824d1e4502d63f688a5236a4c1c8c740a38a52149c1e2807300860ef435f809b28b24dc4116409d830e05e42a8409b8a4e14a404282450d66009c01581df043e07cc0ee80c924e2160433b81230c1a59cc8dd8d9510ea202c3cb404389b213d427c8043013602740519673077a21d422340a38d2219ec35983fb122d02762bf809b008613e427b84f509b21a4426a867b0a4e14a41e280850d6614641de85cf013a027e496822c813b0ef40e3809d02f623340be809f2a860a7c0518257104d028ea3c887501a617e43f685690dc1027625a8f1109a602d4051409b808613e427b84f509b61364348868909aa19ec2938073078a071c359851929b251840648603125a009c36183bd045a026c853809d0aaa061c8bc82570fa90276252860929b219ecaf283d524e616ec3e0824681370324013822d0136115ca6c809d09661fa4a8f84d3273258cc123889f0f822374a3c8b3b042a3d740d78ee2848f290c52388751b5a51e459d94230bbe249a021c5270a520f140428043048e0244a6b857f04da087c1de82d4848f0f1412383bd0db1010e34892f309f213dc27a84d90d12149c1e28043049e091c013967304a9010e27b84f509b205f42b088670085095e3f686e1114a46d4354884c8087112c344857f04da195402184b284ab1ddc0c9424f8a4e14a4071808509f219ec34886890a0213d426e84d9018e15fc3bb826d043e064cb9283af2bc5093609c87fa848f1a4427a867b0d12140426e885c8463011c09c8356844f191c46a865c843b180c2e7815f0cdd079e0f38a188437012c02384f2843315e4b2a41f188aa195441c41ed8d6217520dfc15f037d018e0318ebf1b8606dc7e4412980560094087812882a70e2439386191185008601085d2829b114c018411f875e0c9a08dc63f017606440c981cf078a07441f994f92172124c219808503fa07fca84411791ea229a07ccf031f92068c86340ed887603bc04240eb8c920b92074c2ad1441034e15488ba803f047c223801f1b79032e5cd80cb1ffa196c86481a11e19032e77781a1210901d65808f6d2bf63f22038cfb900e206f40d48dc080e337cc0d28fc280c757840cf835880c300d409a92c8802b00544c7801501a601d45d4807105220244831805f00c2032c6138fd100c60c74a6c82bd05821cac7d88feb0c760d14bc894e1171e00bc3af8705082d018e03a801501a602445d4807120c61174126829100c6032c613926b01d2169431d83050e7e184c39e91d107ca3fca074c015175201c412680750522034c03080cb28de08147d8830503a60a941608217068a3faa06ccb8f090d01c600a80d300ea024406580c900e200541e44071802a034c5d482c11fd60af47d882b9058a0a947d2807500e2404461393df08e63fcc2d383c11fa20d1410d401580ea032c0a68015016603647e180d10192374206cc14d00ea01c4808805f184e0a4414a828d1f4a03b47fd80d90306062c7aa948d1ca63fcc07c85a7022d0366613814d00ea02ec146829501da3fec1488fa501b2) (q (ReplayFast.packedGroup 6 0x10bc21a843d0106035428c81c70326083436a855f0d92041429d853d08124a7c16781d7055e08ac4078a4b1dce41dc15b89b7161e488459742b795fa130432d8a3b1de50abe2c0886710e2524433c91b50f8a29a49d241d783a20ef421c842f020a0b3c06a8193038e14641e183c5087a10d4106853b0a7a4a7c35c86bf0daa160420485630d92157c2aa8083055e0bb443388712922075c15b8a690fe2273452386a30982261a176c22b014e29a44008807148e1bdc37c88230b26296a167d22f12fd0abe06a8193038e14641e183c5077a10f421c8435041a041429d84090ac61b542aa86bf0d72020c15783372dfa0adc05388070df2164c1cf42af83ae587414c87ed0b261ed43d986f722a61d6c92182ce820b0f0c1de81c70a320f1406a843d087210d410686d50d921afc217883f06d235b408284552f0a429c3ea91b50ade1fb2082c83f082a0abc082840310e90abe6af8e87212e3c6c06b887e841b064c041857b0ae615844a8886f0b664814885820d1052233c4b482af0fd90b96734832120d50b4e376800d0f090b3e5408a1b071e2582161d08b1cee3bf484b905511f20c8465b42bf8ac60cd42b940a79376029a0f4c31703d10aee2138114855f15bca1186e10b260abc3da83a506f20fa437b83fd12150adeaec95e2856b2d3c232845f1a250abe2b393d0855b354c251866285570bfc062888c855305e447d429f8d9e1a9c3399722852b073c0e88084829b153c0a642939f962fdc7b742918ada48a2147c9e30ab61574504428d8ac22512145c8170a6109fe26e830f113909c60c6847f031d095eaab82dc84ab0654387818c849f177411ac833257d08c611a8230849b3e7c76c819f1bad09262b792ec846f483c37b85fa843f4b3cb8a92cc84334bec16d88f0840f0d041cf41e98d220c64931803083bb15742ac8a3483b715640a841d78b0251dc97285c0839b177c9bd91ff097506e62b38559148906de03686ca82a75b4c41e41399652283c1c88395152e02c44ac400f827203540c38179239a06140e881530786003cac792731959003e36180d5008618d4359868f27d21d5c0078258820b34b40824139a7d2074436186bf01aa149c02186b3030e05e48e681850a2e04e493984952b1e1144a3a868f0b3e121a09cc3990d860f0c8e6813902a6003c3e08a47124a0dcc6ba40d583a20352082d09b1f06431c3038d6681e71a648ad40d5830a061c95981b70d861ae41e1953d030a05e40c383c5077a4acc28c81c72a3606e426a8691020a0e1caf494ad063a0ce420a842f03ae03540e681db0ac603cc0ee84b103d23d4441c41e9a09a21d40f487af20e622ac7919099218a035c11841e983d207ce177839e83d33be440386f9073e30d42cb81df8982004a0eec4b70c861cbc0a38c35148e2c2ca938b3283b759640e6c5730af649cc09c41b98c6615342b98463027223840dc8d2d028e0e943938a7114de156453a41b9957e2aec2ac8ac88273437c8a5914122123e4c6bd90b30cb6181a032d117221e3c8c84c90c5207e448406f80470272196c03241b78d4212520dac55906f500760dc801c83634acc47d41ab82aa213a0a3d6ed1b2a196c0a381ab1b7e06b4b1641ab836e06c475c41479b2a5bb432d81ab126d04a649e88988223009c015820680db0d9403640f38a8a2112073c0d724f502d61b1827302220e3422c845b00e30c64018406d876e01b41e186c70daa0db4360812f0432022429f86c50d7601c4917874729b202d2038c36d00e2038436a836d025e0864044853f08aa0dac2af818d0e8e128c25694d91cea4f7c21f837107e901c636a822280db0db41e183b70daa1aec36086c7025e4e8c044806d0a8203d2036c3c30d8e1aec36a836d0d8204bc1b583c1076e1b1439680e701e6105403e93a301121b54429855f2d46228c06487df028e09e4094807110ea01b2038cded03c633540e68071006a090447291aa82531b5422a842d0252550c7ca414781924b9405e81db036a532c2e08147236a23fc2b7852483b71a8c3f6976281e7214c07084092dd65acc33681e12bc5039e36a872d0d761b041b583c1076e01cc07380c501e506d64af806d092246d2079c6d505a6077c271845502520c6a073c0730daa1cb41e186c70d760db4360812f274602241b583c10d8a06d40ed92e528765544a9680e701e611549fb8477214e5082073d4d901ce429c85c84b2836b1b5439683c30d8e1aec1b686c1025e0f041db86c52746022436a88530abe038445195990b8206d40ee818d0532150ca39877d0c8246d42ce88ff0ade01b4252852483bb060c07a41b5828e1d2c4af839e828f21d429c40e18daa137c94640d39c12515a05ac83b0c961b54081818c81472f8c0a380f527d206340c794d90122038405180bd04ca0be434683c70492513c966802b0216143411440a388fe122439583c70d0e4b3204fc17f1029026e0ac87b0810f489c9e096ea80d712e47304017848608dc42a400f801e14a42938085078a01cc02183bd0d7e026c12294590d66145caf5947500d6021c2aa87e724e6508c04f80a30faa05ec00b91750b01028e3f686e1114a46d42b4855907564f2c578409f86720c5419b830f030a05e4b0c8829093e06ca043c06b001e14a41de8527010a091403983c5010e0cdc0c3818502f236b43d787d50a2a) (ReplayFast.packedGroup 6 0x15ec01d856117fd0abe2058512853b155405a947881e703cc4db89b512fa25bc48186470ae218ac354881e81e705444d389a512d603cc4cc4297934e15bc1cf428f8dae1414a36838922ba193c0b486850ce901c618b8070850728dc529855b14b508660bd867883774c14348867d053208640dd86ca84a738849279000845b306c552406982d223a40c1803101621de431d83eb294a567424780690b7d08961e291591039083636b83890e8e184431241f18f3e5cdca0f41d78d7e14120e1c4a9095a05a40b686d70d220c5c1c18031032a231c340848307b106c60bc81b080431a1401041bb8d6e186a0cdc253102105d697d88f082b70e9415941599182296a082c28f020900760dd801c81d718b4075404f8ca2013a047c53f011d016657e8a4702b22bec4fd8699075601641cf93c517ca21645418ab30c7202c44a44159948e1aa41d580590aea2bec1cf87b90ab21eac99d880310022a0c0af875d0dee0c44999941307164b2cb9089a32ece18644a48aef26a619ac41a95f515a62fcc57a41538c7607ec0a9405982b201640a84159948e0b1c0a8815915f62b4c5418afd073e1abc18693c52b6e27ec40188010eba1bdc9b993291292056ca1b893f1212268a0adcad315fa15dc1cf8afb0d9a056c57792bf0b324bf455987e50aaa4cbc26a81752a0105660a88a4715f60e7c57e95b70ade0eac40086f700b22a0c1869373104a25244fd815902b64afc5599425265e05d60af85ad1345056635984d926224d2437884212a9e1b0c549413f86321acc26c857917da05d487b813e82631a3433c410f83964752085c8ed0b063a4c2c28e4c81b3036488541099d06163403540c7a3ca527455440a9972a0ec2043cdfb1e0a067c7e5405b80b6371202ec7c9154e360c1918ed5033e375202dd6010642078a02cc6eb02e21fac41d405782aa483202ac12109e100063999267063e0a0c00080a880970f0c863403d88f24e62013c47d007900961d583a7120d006678d90ef03423f72003c0490096001c83c849f0032012483d805500ae017402d80c727d2549473440198092001c62b804b20f2009400c8159010e3d7c257802720ea0b2c30582c120aa0a9402380bf03861ca4084888320d6234c02b805900ba016c024839107262104acd881b1a960a5c80a410982ce223c9568886804f01241cc80271112220c0cd8fb120d60f1482a82d5110e09942ac881320fe0a040c48d4a818f012c024907918ae01542c7907d0a061b22013c04906e641aa012c049000e015401281d71f6100960248007004a41d4043819b1ebd0096003804900aa53646a580871ebe4fa473483bb20aa0edc83585db20c1001e02a8007059a0092003c08700aa012c0038f8b222604c401392cd0056042c2869470804f056402580072226021c7c58131021e031c02a93e91d224344013941b262a15fc084850d23360cf482183230419009e0258027222504c60258055270e009e0cd8ffa800f0154003944f270e04c40159531078d001e253849f00aa4fa40ac8087000e4bdc8cd802700560424a989471067a07c41128f8321de3a3c84d90c7208209f41df422580aa4fa4475820d912e211a0f8c04900962a043e5888e804f129c24f92f700aa4c54966812b00fe08ac15e83c6804b07c40648027004a115c1168411026107c603d8079044a00ac09541e1a222118488c4159810e0154917815903af038ca5d931482b3021c917805529b216ba043c01900aa5c9c04383af1689021e043805500325c9c0ac84af0132041ca3687dd244d056602a8019020e5c9c0ac946d06c1056602a8087096619545a2408780aa0064b9386d7000a016c024804b093e129424c968f20f20af416493e9059a4b3c1c28e91222643444a790430646218c1d594108033021c8b68055259e1154043918522da01540c096ab00320014024804b078e16a483c8e691f62418424f850305ca41ec448907c810f021c02a410f905e043c43483a310ed043e41783a90736223a00cc055010e015436a8049009613648b68099259e4fa45a2950310da0b3483e8fb120c241e424f850b081641ec00c858f05ca2142082c9ed141a155c50840d7926a277c55095c1130903562399604807f056401f852a80cb035c8a3403f877a074406a83c50786020c21c8435085e00fc0bd817d1dfe1ae435f80652b1a15ec04785470a92043c0b888ad0812160433694910666078414c95e310ea03c64058247121d01960328463002501962b98455091900fe1e281d1087210bc1de80d50786071c082818903ae4c7c16c843d085e1ae4973920b0d7e10d421c8415017e0244a6b820d055e158c2bd8633095207c434884e109be3d448bc8031041e253c6b681d30b8200fc032806b112e27441d289c4807f00fc51e8a471496290c07886470dd220143e692071502299414e89ca807f00fc15b827911ee0b3c35183ab05dd0b3e40589f1024e3aac76c8f03077e38d215bd1b50f720eac403880b0e52070c09389f0807f40cc3e280df056e0b1c01f8896856f202c78781151d010abe21784392cb2545c2b992730a29083630f958d2f09075e08283c3077a10e421e80d529b2075c98f83c50106051c204965b0456291c4398a690756523c2e641d7820a53641de83c5087210f49c3814715f904161e183bd0d7e1ae41e281d10872))))) (q (q (q (ReplayFast.packedGroup 6 0x15fc9f495e9055d06be2db944c835b00c4b248228834f29241d58afe8097012c53583a7138504ee03683c681df112cb0c8fba81db473c8f4826481c757749238a868137473c008408b9e3e068c7f2404b875a0eac4c04043aa7a06040c38814803b4cbc0094017abfa170c0d181a719dd004600e82b4801f0b2c9684009802e2cac5514007801203d400780070ac25bac07793ff2ae1002600780f50312061c00883c50786010c004869b035a426c2ed90c680873aac7be8f7f1c7e3d947b68d21008e10940a0823f06421c42004c1af0012343a008d0ef112a3dd2003c007001e03d40c381890abe1f542b983c51f061a6c0d6909b0bb6012a003c007073d002671a8ef30bb63c0a003c0f501160f1400f87d501c6010c00496eb093e0044003408ba71e144400780f510b615840c3808b271e144442d80f50ad215bc3ea83c3067604e2045c00f271e144442d856108ba03d40c481870a1e3e0c8778e8f1ace007c24f911907864bfc2ff90c680d301a40c940338aba0e7a007c00f082647341cf80118ad20542007c0f5078a007c0718011099e00fc3ea8007093e002635980430a2d001e84d80f50786431c11f8f83003e001c0719119001e037c34d800907e2109c46e809b224500460d98f25027603d41e2909b1f06073c00f849f2226106c0768033035a0614008869a8067007c00380330116039c14087d481db08bc12080ed224506ce88c891d1b5906b668c81ad1acd05fe33e8504829324441308952827b158c98b8572826b04f409a8ec2828f1864311826f0d6a12ca00ec1bd003904363c18d80803b00746cd81a71d8504160a38058803f06cc00f407d8dae04140a5807d0d8e1afc0a483c7075e0dfca6c811f0662192c086414984d20ef4a30817b070a19e203ec105029601f4ac08149077a0864a30414980fa04140a5826902920ebca6c83312732231a0a4c105029602641349305078e1a14348807106d6087c15781750306022203ec105029601f41bf81790291052e17c91ce82930f1c1b5817f02e901f69f48105260a4bcc41883bb077a4b44a6c807d00f60cc4a2390a705320604256943b01122dc4a0a92ba823f1ae435f8580820b00ec1db83bb02da05c408295810f8e05fc3cc857b03ed041602c803b077648ac0b8837f076e0ef408f86d70376060c0bf814903ae1afc086810482931b5c01d837f00b2047c1dd83bd076e06ec0c180890d6602dc91581d92996553c0a48b7b02961becae141d982e200ec02c83bb24561b5c1bf811f077a0edc0dd8183011249cc359817f02da217c0ec86bd04f613540a68206821f043c93b420782a20e7c10e83a083b34aec9b8965b03b24c6c8f4844083b3262410381d921aa523c74a41d98cb607641cf41bba45605c413c82990662511c156943b12ce0a34463927311d21bec8ed962310425824175931b28fa41346b5950d13b6389c3f9865b044500ee1348385260a51b4342831900760f141da816d02e202c4950817b006215ec31e81bb2cda114a01dc03b260a0c64348868528da05b40b88031025a0abc36385270a5221aa096c5730af60ad201dc059260a0c64a368269070a047c0af86d727d2489c09581d7259e1eec040807905aa158c284816d02e202c401d803109a619242298b7b28060a84939825300d6416416386710c561ea40968a0885ab489ca3691c90c9e0c642058030856b0ad429242cf90da5c5498a41a98ac603e40d4842a85932a8c32d8de683f307e441e410597fe016c08242c791fa27441d3897285833824bb442b79126010432d822c856b2d24934427780c6090c132889304ee420c2d582a31d86384406e91f4820f4fa40c781072d350ace582936b14a90a762de95ed0b82590c307840c8537286c2ef8a1684cb5d8c12acd9904a9027e9f4809e84ab515476041bd803a06a40de8d8e844b09442fb41a5849a06940d08d90844733f4111819f1c3611947104223856a3cda0f6c6b10bba54aa028c6b100a105ce2b5945d10061d7440287cd0d5210dc10a864d0cb60d442749450827f0f6ca9f413182da01c2086c4fd0af503260188405096a0434064412f81760952079c2651ea21a349b240a784ca04c2034d6232d62048a012c025123d017602e803b052e0164a3c806902be05f40bc82b700d62064a1d87c1130626047a7897a80d3017401d81cf03a20f1402c864f28da1b5c8ac83870712206433e86850d220c6403886110c3203cc11182af081e1b0c31a970504b25134b2781f52a4615840c9405d8c9e00ec0e880c928da1ab40b887e1248a05cc1c3838900621a14308805d2c9e532c87b8b6e80bb0e2430c83870d0a19f440c829d02e60a5ca36813f03da00fcb8286cb0bba4ffc44283f92dda259453488b9014e201440087cd0dee17243ad89bc8077193c1e3803b0d5a05c49228173118a089201dc3c7052e0164327946d00764c141c3959d294a057c0b4947902460adc0358069208a048c095805c80770f1c14b80590c9e1b5c33e86850d2201c401d94a5025e03cca36959d0dae0abc347947903de58a4822805d07121864106405d82be473c15b880b053622e402e429b8c8e0a6c3d489a483df15848ce403b8c9e01c43488685078e0a5c02c915901620c0c180815f00760acc31a82af27d215840ca81ef00d60ade4b889731e9e25b2159d1cf2656) (ReplayFast.packedGroup 6 0x157c5c7816f090e03c419b848b032903c695981ab2e2d03be22a86d501461d1c0c7818d0962157c39893de81d31a7495d40e58c7e04ba067c0bf01dd032629a8b20816b1a1434888450aa1027e324862b05c24dcc2be4093a57e1fbc8c387f70f4e1e54260855d0c560e74998837506ee180430296f5046a11ac12088408117049c524407ba4e614da03cc561109101ce03e95ca80e3158429b815f109101ae1db86ca80d303e40d08f0a80cf535c9ef84ad08e6498a02ecfcf218a0684784404d809a17bc125919b29223732026c6cb116a44ea017c02f0221012e0cc808a8037042400d4049945a436420f90ce80770ebc000402983be0e7a012c1a321065bec03387631e2a3b84a698587009249da00fd4d9013d00261de8001803e193c000946d02f256040b4803102f607440be817110da0f1400c86d700fa0f0c01286b30afe002431a86c3023e1afc1c1802926e2114c01d8681035e03c201dd46d111a01748f884c904b2082c93940298c9e007c0b8946d02d200040bc80250d6621b433a4025878a00642bd82bf21de426c86395f71d1d000600f801900020134327817102d251b41e3803100fa1aec96786c50d8e00a4004857b057e3fac877909b20823c9488e912301b608e421482a91d1e0c9408a40098afe0aba000c01f28da0004999838525f6473c13a806b0f3259f40964001a8da00ec8718025003e006436b864f02e205a4018804b0af6259c2bf84530d6601a4ace94a5282e01ac07682af2c4607bc1e080010d7e13f2000c063049a0434192813528da05a432780310dae19f41c194690ba24964116800904ee0d7c15181830ec2343c76180cf000101a603e801e809700ec012801f0022540c03582d5260900ee012946d25e60bf434883190c9e01c4137865506c20b740d69557231206f41ec4025a8da007c0a584cd01ca473cace86fd0c1e007c04c92f300e20c6434882a528da006401287a3244e0afc7929075208207543c2807301f1009600f81710caa12b42bd83d9012606ea00fd33d04e648bc3278387071201c418c8619004a073cb948819003e00ec05a857b08a6102c442948d00d100ee8ac8025078a00640c4933d070e0e2430882730cfa193c038803b07a251aca268247123e061c683922f2e5220646ca8475003e073c0e886850baa114c24d91f1007e5bb40828d9305e219fc212811302824b248d5833f0e1233d201dc025245e193cb9483890c46186425b83890c32188c917864f004a5ca41c3869100e20f6401d81d1299500ee23b84b6804b0e2431186190c220e1c18c86910c9e01c491791590dae028c012803b031a53643a3812b0e3a01e41ec84850d5500ee1c48619070e1a4491786d727d2083408183c6804b06440c794d90a3d00661cc80c90076456499e83870632006401240298e6a56741e340258732012c01282c7072a1d4409592cd005100ee1cc946d0192006401d8b4508625364968968f239e012c03d83c702ea009402682c7040a1b1c1ca89c101ee06842c78f148077032400c839901d247a496783c700765292074c01900960e64a3680c904aa01f40128395058e0e140b8812d04ea1e62064c019073210c440c804b06de193c1639729019201f40b8817d004a0e540ed8826819300641cc864f070e0e24342807101921754b8240c98032012c1b782c70732456401283950c9e5ca440c83c3078a29a4074897880d74b3c8f48029a94a0f1a00cd247003200a403592f30d221a1433e839928da0f0417f82fd04de15ec31a92bb0a2619542568256815f15ec31a92bb1662144a00cc02900d648bc17e82f926664bcc97283190d221a1433e839928da0f0417f83c50dae05b403886fd06c219d405786cb0d2600641d592470ae6070c4e3401980d60be491783c5073200a400886fd058a4bcc18c816d0d0a51b433a82fd26664b9417f869100e20d84057867d07821b2c14e86410dae1a4c92383990ae600640e181e7027102be1e283c10d8602242d883d918c206040ae402980d64bcc342867d073248bc1e0826f0dae02bc0bf86cb0052543c0b6840b00e100a6917826f015e4bcc284813127d2032401482f92c0a0f1446340c9805248bc8f4808105fa0be499992f325ca19f413786d728d207a492c8653111611cc2d88116815f489c9c0406b80d64bcc183839928da48bc0d3933304de05c402c80af078e01f410f87350d8e4e3c15f80890aaa060c414891f07560524a18895912ba1a6426b83fc815f4bcc0e881cf0f1602bc042840922ad02be3c5946d04de4bcc342867d015e1784147803e80d70e64137922f28da4bcc18c82ab0caa52e44258691111a12b4254803107b2066c1e382cf038e01f499986d7129e158c342867d034e05c42bd81b3019205f4b1485130a3201ac0ed839e80d701ac3ad87f90df207620cdc65503360db430a81ac8193069c1cc922f02e2032499992f30d0a15ec18c8655297251b444681b300b212a436b884b129e12b42b1815f0d2209bc1e381c7059e05f4289806b0a32075c3da81d98b26284c1d589c883af483c37b853708d9032647083ab03ba0a0a049c26f0dae11cc049407380e65d6406441c387324a740ab81a11da9024e049826f017a58149ef807b28da21e20dec65504de1b5c44684b70ba2530a0ddd46d245e05a40b692f30d0a4ccc0e181b38062)) (q (ReplayFast.packedGroup 6 0x2f7464f828105a5005e16693f705a21a2409e8c7118ae2ec45ee8861193d0016121845d03c61994706805b006a036c1af876124ce1c5c0328119002e001423d91d5084604a201bc03f04e21b0c35f86b90af65634250853f0a8e1ab40b5816f01ca065408f80d92e3e1c92012c27107763354b4782cd265e00942b986d50abe00a61688194804b0b0c7a18ea1221a21848404021801600fc3618021045a5adc25196a0804300fc005800f000210e429581552316546c22593cf0d861afc35c86c701f200842bd958d0942128c07880e50f120434b0b81a48043006c0078011013612942d495a100424fdc0a786890daa2f6409e8b3b198e171c62b4021832a157c23e870f0ae603da00dc49f09360042007ceaf01e9002e8c593cf007e1b0c36380250af6563422a800b095a12c4007801b05ae14fc2a38037078e0b5c04c92d10002591c0a585a90572065465a8ee701aa00a43c48097114a273200dc00f007e1b1c01092230035008600780250af6016401f86c30d8e01d4065853f007201742c6839e8037003c012958d0af6016401f86c30042037400d8acd2abe03bc347831d23ea16342608a1f0abe004a00dc02102860374012800b096212b42bd84552b1a462c9e7803f0d861b1c29f854725a2026401b8049029616a415c81952616398c06a802908ba1e243818b2b1cba043c00d955c8093003c07c4021801e00fc3638021078e00e6012857b2b1a002c25680370132462c96885470a7e003c00086c30962591c22a8563279e016401f86c7029616e42d482b9032a4c2c313806f01aa00a43c480971496229402b8647149e034a010c00f004a002c25686c30962591c9e7803f159a008415e822a80431b1c01f8059004a563400584b1001e000456687510b7218442bd80ef0d1e008418e92b30c4e1b0c2568deb2d9a591c22a85630a3242b4037805f1496195c52786e9100a201c3a486f9073e164c26085550026064443d854b26b602940f2891f14860a1c2ef825f1501008626384c30026237c266806f02b1003e012800b095a1b0c25896470af61154ac6918b279e016401f86b90d8e0eec3738e63001e00840aa92b30d1e14ac18e8415009200e426384c31aa6037406f801303163f7c5cd938329f21ab40ac4039a09a018432d806700723af47d3804b2db100e632d91d523ea00e46a8858d03164282033cac517350186826805f17363dcc0cb8f0c80bf018402f8fb280c3475401c8f89032e3cb202fcff500963b42024ce63209a3d9c149804900c2017c7d6406192862fba02fcec91fde012e01c82308093017c71c80db06be3fdc7d68fef16f21d7a010c18f031a157c04894d9017a0a9401d82790e1a5b6c85480211ece0a4c7418f5b01b62ed47d68b371c89008672e90831cc64134024899500cd003e012800b095a4f3c36184b12c8e462c3738e630d8e0eec826857b08aa563402c803f0d7e1ae429f854725a20264007816b02e2047c152803721060654014831b0666074c010804900ce196c03080871cd61e140254087810e3b7478e827d03e1021e151878520d901868698f0d205a42fc73f841904fa0182033d04d176e019c1af8e6d211a0aec77740679cc61d7c3b087650e0a1c5c432803517562a248e94049a106037406f8fdf173639141518ebc80431154258819500520c6c0e9833321060084741804906be1d84399806705d2036c0f58fa080cf424477b82a31ce5012695a9086806f1ae4959808f0d1d008625884ad08aa420c0ca8021005321c4b6d8066804303841998e83005200dc20a80210fd2012201bd1d30eca0d7c73d81151e0900a601a80371cbd008620a87e91c86427c88195f71d31002e012857b08aa00fc0059529004200a40438db680530084012857b08aa002ca94805907621ab4014408782e20ec202bc6c7073e006c4fe4021804a15ec22a800b2a52462c9e78059007e1b0c15b8893060a4c24014400b804a462c9e7803f0d861b1c02b800b00c608b40868243291e0992005c059007e1b0c1dd800b010e0b245cd400b877600fc361800b047e090c6fa400b807e0eec6f6908309560fe4ac6857b0ac601643618519001639bca458df50a7e151c0b5816f2c12047c0109151014238bc77b8ebd064216348fa40a1808e0a8c7388e731c8a33dc772400b877637b4841800b01420a8c7228d87033e196c6c540a19fbe381c0cf89d6801758b4025800b13d5012e71e865b1c6d002e1cc832106be1d7c3b087130e2e1c1ca718ba7001603ec07e80c3054a0b8415380a9072e16b41be8a070ede1e742764025a3164f3c02c803f0d861b1c0128011096a580466a83bb00ae090c3328dc52106078c32d82a3273a597c6d04025a3164f3c02c803f0d861afc35c86c700960eec63992d101420a9401d82cd00ae10bc826952d27b6420c1eb960f2b9e0384a2d8183063a0094b1090d71d2e0b0c15187fb1a310096014802520de3ef2012cd532106040c0d180251a261fec78241039aa2354c8268ebb236e0ca496440a1a5a2123401d84030141012e8c5803f0d7e1ae407a800125a2026402584032ade1e82025d18b007e03d49688001017e016436186b9085e03e42d4952d27b60f5cb0795cf28b6060c00981030052012a081c2df02061a8c26084cb2005040e0f0958481f300fc36383c681ef32c40d08bdc81e3) (q (ReplayFast.packedGroup 6 0x13940368a0d05660c2452a4015802a01b41b2839f0ade001c323895700660edc0004015800e00540368a54802b0e7c9dd88030eba0d941a980070d520054273932f261226bc5068b05069a083c10a921516490056354839f2776200c3ae88050f4e0dac1b28353000e191c00984c1287e5bd42ee82df00da2834582834d0d664dc41078b250a6a085459089af0d3a185c053863500d5001e00a80070aea14b48e2839f27764ab440087ad22ce00dc0b3815b00f6292401292b1284500de00a8007150900561cf8019277620143a692ad0f5a00041dd80090076001c2ba8015006248ac01f8051129500c6296927300e1005601d89a5000f15d400a93691002483c01b80030a5a02b4009857b073e156437b96c30cd214cc302866b0d2a08ec0af83fd2e421eac402874d075a0a940039413003e27dc01e863b2426243200fc0090042504c1b28b8f2b024d2c021801f0c2209d40a3849f2cee00c41f58a8c800f0ec44ea80ff000d00de2ba801526d2200437b88050e9a02b4009839f0f56156411d83fd2d86057c01b89d5144e24e400888e3125614845404037854a20d40589413138e243cb44852113f1005602086a50aea490c40086f7006e00542ba80ad00260104352924310021bdc01b932f0076483c3e885fb073d005601d8575248620143e6972f1002483c401875d0d4a02b4009852d12ee0e7c0228559037208dc99d86690cd624e40af81610a6618ec4a880150402012c14a80a30af61acc14a8365171e4cbc01d805b06ca0f1c02a805c809718ec100801512a24cbc01d892b144e0e7c4bb8365171e1a942ba852d0776012c35983bd00ae016c02e8121010a02e4268955880bb0d9434f818d22f202e434880ae80b7112c9f485070e3a041c0c682712a521214a6340578d66015c09293e924e20d441a7827102160844a4740579056025433a404b90fa0e7c2ba852d0c8e15ec53c80ff024e549c91e8efd0a3a146c119821305d2110c37a40378aea02b4009852d29ea01144c286d7001200041dd922b006e0d945c7958106220e7ca3c933b2e42057c4cf88492696504c41a82750af6010c0188487028e0f5c13d40418aea02b4009804108021aa440086f7009601144c28001077648ac4d0803706ca0e7c0249721133d012e0228575015a004c997803b15020e7c0dc8939105a0d94024c92f11c6000a022c7ab073d01064bc8575015a004c323803b265e247c1318a26807f29244a5963d15ed00f632389f112d627e44e383a9042a05cc1584039804a004a01bc90122d625aa01ac047008a0712019ca0d0c622a52017c15b135e148c506402d8bba4dc4592402b8056009400980330aaa45bc0458ad4805749cc012c025265e02c41d880bb00560b6c2aa807f01060094058830107e607fc122802d0246065401e81931316158c902826b02ee057c0e390a704a218fc85c849328ea175c1ed81e5265e21b443a805922de00bc43a8a4b20ee29a4af386dd13fe269c09b8a86805f191c37788051002201c92f86f70e5200bc92582c113ee0e4453f402f949245cc56a402d8c7e02ec85c802d092500ae05d8555005e00ac01a8037032a04040c840378c7e02ec0e883c5010a42e41f68492806b073c01a402b805e00ac05d80250aaa20dc10483c507e600d608e8194805f02ec2aa802f078a06440ca8303004a02c431f894523b6048c4738089010200d4ac9916f08824aec14583eb0b6a11e43df40358c7e02ec226928b2da607e2017c63f017600942aa90b9007a1dac41b40298c7e02ecadd8195039e07441e2808529f242e42274025804a15541b2801124e602ec31f8817004e1c840c9402786ca1f1c5c78719002218fc05d830f09264cfc34f812107e60ee419781fd240a021431081d10b02064435981b0804b016422a855522de00941cf963f06ca00443e1856300060084154809d023650b400982ef158e177401340258aaa00bc3f380250af202241b291791276073c0e896450d0a02d46308615011d009e260897704b5009601787e70af2000a010c0030111006eb548012802f59b41fa83f728ea47ac5aa401583f60c4c6e6401186ca080c9a49237066e17cc0908085077248d2005d71126f900162ac862b0026031c26092bd2e1a05942ca97110392039a001d31f23164f3c01f86c30d8e002ca8d84390a5604cc0aa80050042005c007801b2d9a00442bd958d0942128c2a39647021a08b408f8243002a363c763841d004a4a4c06680d11a12010424080f100050096a48806e802b090c08682a304c9004600d96cd0022055c00a8ecf1ff63fac808841d068e0f72008c00f00225a3c9978099094a15cc36a855f0fce09b43928194802f008421c803f0d860eec01b91c7004a005c0f186651b8a016caea803505460d7c7678d8f0eca15cc06891d30abe108c0ca847b0251005e13883bb2d1e4cbc00b81950abe009c2b98c26804300fc35f86b9181600e401b82712c023f44252968f00420afc07280288073018c0d484a31fa1001600584390a5605548c5951b279e00fc36380050072018c0d484a300d100e601f803704e23804b47932f004206541688689027a321a010c55f004e15cc6434005801610e429581550266462ca8d93cf007e1b0c3638021077609c401b8025000a5a3c15282cd265e005c0ca855f004e15cc5b58c7118ae) (ReplayFast.packedGroup 6 0x840e381cf03a20ef4026891f0f8229a40939173061a1b6c5e4815f0fca1354a80402d80560034323839f000e006c001802324a2201c39488010dee00942af86ad125645ac4ea869f06ca03fc01081c7039e07441de8a27009a049c8b982910f8229a47818bc91dc6057c31986db0686135414f402b80361ab44bb4025a65e542c01240238d5a29e401183a50049008e53c82631281006e009801b003225da00dc02b073e1304006855d0c8e008c00d800d073e1f6c3ec86f722a64afc33391f680570e7c260800d0aba001c31586470732000c2b793bb04925144185825b100620040e381c9039610a43ca87a70bba1d743ce86f724aa5bd495f83fd04821a5433486670cd601ac342868300564df4087936b138e0d9407f917908aa0aa401785528057086c44d4007801a0e7c359802b0732001ca2e880510021e9c37b802d00261574260943f257e177434a806b0a3215bca28402dad520052003c00702a200ac1cc839f2776200437b88050f4e1e542b7800d0c5600b41d896a9002600f425d8a42805b13640158399073e4eec40086f7001a1bac0b8938b0aaa0ff44e3402b802a00341cf96a900261574323856f06165aac3d3801b915204ea00ac00702a1003600381510036000c1cf80372776201c37c856f0c8e00340128013098200542cb8591038e155404440258abe00949848089097e008e0e38248802b003400d8003073e00dc9dd88070e521be440287a7002a15bc260943f0bba50b422a8023038e16542aa802b037e1542011c00d0036000c00a839f006e4eec40287a7287e1774b2296930c8e5bd416f8429098222dc13c8795011204ec2aa9255049207240e5819d054a0ec2006c01b00060e7c01b93bb100a1e9c3e68795002a15bc3238455001a1774b22942d0046004c26096f5048200b418e869f01fe45e4365809d05521ac404496eb0aaa4954a2882490852072c01791d52e5e23ca017c29309462b02016c39f006e4eec40287a70c8e5bd42b7894b13fa0b8431889a500762a12011c01b0006005400685dd285a59141cf84550daa00dc9dd88070e5215bc356855f28b64c0c0b582a902de008c8bc84a109364d9c0179643005a1e22017c39f0ade191cb43829b0c622412016c69d03e9003600d839f0006115436a80372776201c39488050f4e00542b7943f0026157c0069645285a516c981816b055205bc8bc8023097e128412d8627208a167434e81f5297a590a011c15f0112071c0bd80cf038100361cf8037277620143d3943f0026157c356801b000620048b387cd0ade001c323802304b6197c4a58c3305ce02240e781d10bde00b458b800d151d00b61cf80370036000c9dd88050f4e50fc009855f0ade008c12d8089039e07442f784552a0a071c323865f129630cc26284c7100e1ca400a802d134a2bdc32a9391044e13a4459402d805a0ef4790402d808e049c17383bd21d6430c14092931ac6061474540238036000c82289510bea0a54044401b80365a2c00d80090076001c011895700e602c403e803f00f1008e00d803b000e26bc52a839f006e4eec40287a70e9a30cc290802c80370e7c01b93bb1002459c402874d002a001c323801b006a5aa401785fd0c5218bc0208b2112ae28344a89237265e02ec9608295135e057c0c691db00460b7c87e4023a71a02fc011948a805f00d4b54839f006e4eec40287a7002a001c3238043097e00bc32f82df009600cc4ab932f017618fc90280452cee2804853826704d62c945c7840e8067012c323839f006e4eec40287a7005e197c02184bf006a5aa422e801b09ca20048b387cd002a15bc0038279006630cc17389af001a2c942f68d9f081217c488580c51241003612f93910b961f4c1e795470f1a1e3c2248743001a058ca2482168097191c1cf8037277620140178043006a5aa422e801b09ca001c9b88b250b364e44022895704be5b7c1e795470f1a112452a81630fad011699789af086e2952017c39f0086131426384bf006a5aa400d80372776201c37c880122ce20143a680150ade001c32385dd0cb64dc4592859b0bbe179459080e92c8614640228957265e009400889af005e5c0c2c9404583ca234c468845d0e9215bc367825f00660a1c5c78153011a155405585930e1607243804043800e00d4b5488d311a2006c1cf80372776201c37c880122ce200c3ae88050f4e00542b786470cc2096c12085dd26e22c9435285350bc62c8407485190b2e16440e481cb004a1bfc4ab87670c62097c52a835f061a5c041a740418c5e18a42fe86b30d3e01044ab801116410106a1294270ced00fe2aa852e806b00541cf8037277620143d38013287e1774260856f000e00d493994510a324dc407480c9164900d6009839f006e4eec40287a7287e191cb7a824105be130427288070e521e542b796ab22da45bc2bc815f0aaa060c01a925528a209244588429028a4df200dc39f006e4eec40287a7002a001c3238a9500365aa400996f505be5aac87e401b803618b43178013265e24ca00dc007152a006c1cf8037277620143d387950ade00f626c86d50d660e7c32a916f0af25aa42aa8013098250fc23394510bba1464195401b800e2a541cf8037277620143d3803d2d0e50fc00d403d800e4aa454a4015802a00de00c91c4802b0d941a9839f000e4eec401875d002a)))) (q (q (ReplayFast.packedGroup 5 0x1400e802d0d320ff43fb87a700165aa4b5592a922da45bc0af818300460be433c839925be2a1a011c013076204ec4ad82df0069002e006801d0c56001c005932f0055002e006839f005a0ff43fc86f90fde1ffc3fb87a70f2a007400d862b000e004c260925500460094324807701d619844478a9705c615a495e800b03921652012c9852dc626c2011c39f00261304006802d07fa1fdc3d38795003a001400382a5004a0e8434c8007152e008c52b402585f21acc34e88e3246e18f49968809014a02dc8cd91e10c6a0094079401d803a00b600389fe804b1774035401d873e02c400984c1003200ec002800d0036001c34c83fd0fee1fd43f787f90f2a1d743ff86f924aa5a2c00e8843052e260c4d885910b2a0c248f28637028a5c440e5819726fa0d541a7401d873e004c004803b0c56192411a85dd26e200740188150803b0e7c26080010776217c00680070ac615a41988b27014a02cc0e6846916460f6c34e814c800b0e7c006801b04f218ac0038a071192232c001869907fa1fdc3f787f90f2a1e9c3ff86f9003a2a4401d80b1057e00044d580130c92130411a86610bba09040028b07088a5a4a00ec6990036001c528839f001a18ac1c8880d1356024c00e401b80360036006839e80371394012802f003618ac1cf86df0ff21be43fa875d0fee1e5418e8007005a4cbc00984c124aa15b42c88595117e2a1c525851b03960c34aee932904424daa017d5812b96000c154402d89ca000c00d862b004a0e7c36f87ef0ffe1fdc3d387f500220d940038037005e004c26087cf005a00545438a4b02a2166429a86d30daa2be426a86b10eae5722017c037003618ac01286df0fee1e9c3fa801106ca00cc25f802d004e061c01783c6806f006c3158025073e1b7c3fb87a70fea0d943e3800705be438c01a8013006612fc3308649134d00d600396f52712192432285dd126226fa019c00726124e5400a8a8714961664369402f803618ac012839f0dbe1fdc92f83650f8e2e3c1dd802f097e130400980bb0c7e5be418781e5091e0f6c9258014805f006c31580250dbe1fdc3d38011000e00b40c58299002a0794a1d8535250607b457c402d86ca18ac003833722f20794b2285dd2506197432489b8804b0e7c012801b09ca18ac0038003005602c4004801300421584b4989a70cfa1a14324824f036d00ae4ff8a87149620344d3402580360e7c997801300760a9400389ff150e292c011c3910125006e34b800707be0056003801115e500362ae8038800f0054323839f000e006c00180250abe003436780230d4e494440188070e5200ac016882504c6243c34f836501fe) (q (ReplayFast.packedGroup 4 0x3edc11e80c1039217a2008c01100360e54016801702a1006e00280071299005e1cf86ad002613040b8800900020eec0058005000e03fc9a5895529161ad47b34011ad160542005c00700160f7c01d8005129a2a1c3fe8a4a801700ec002800706ca2e3c1cf8011150e07cc4a681db0726005c0e781d1077a006ca29800b14d2292a00dc3c506ca0c74003942502f221b452580e31d0240ccaa690b6802f0e7c00881db0aaa45bc01040158af604b4b9280a280230e7c01d8005000e253454381b502a2038c006400f9502258c3fe8a66801b0014003894d1496014c543400b86ca1a7c001804c800b00141b287c700222e3c00d83610016003405d863f002a157c00b812127d206040c395cb076221ac07a800f0e8e15ec24784b10d6609fc1f38380802f00542af801106ca2e3c34f80072b0202a419b91792b762cd4407868b0d0a1a440278017003a008c2938529052a21aa011d2bb16aa101c112401da4e204aca3e92ba802f0d941cf800714a203fc2bd940511b900560138028801b004c005800506ca1f1c00d8007001a5a2456b400d800a0e7c0038015039a2be2005c00506ca1f1c0088b8f0d3e0e7c003803b265e004c006800b002a05445438569197d003600d800715ad002e26c885b0af2005cb5188a0800b0e7c006862b000e) (ReplayFast.packedGroup 3 0x2c003880f000a0c7434c91b52ed21fdc3f787490e9a461c00c943d131a261451880d70a420124007401980160014003890700ee24d200bc01b000e005c1ef89df0ffa274200bc007150e1a7c00583b1000e203c0028393002e216c183877312aa155484780b5078a529407640178726002c1d88007101e0e7c00190eb001a162404f89a68023004400c801b02a20e7c00580070dd61ab42aa8013098215944b9858b002d006600d8011073e002c00380190dd61ab42aa8013098215944d3401980225af43fb87a70e9a1d2400083bb001200641cf800b000e26c446b88d914ae076c17082892b0e1484ade8c330aca))) (q (ReplayFast.packedGroup 2 0x14003800107760ec40548ba50b164fa4a1d89551252292a000c00f073e156400580070002203c0064003873e003c296800b000e03fc2bd801b036a000c0048a4b101e0ec41488a908007003c296857b01fe0d945c7800b0042158400180010029000e0018365076202a4154801e801f00440a8806d002e) (q (ReplayFast.packedGroup 1 0xe7c00d8007000227fc1ca83df05c20974324800f0ab24804bb482850bba1fdc0f287950d3a003cab288ef027e004a000c003001e0e7c2ac83650016) (ReplayFast.packedGroup 0 0x164000800715fd0006003800f00020e840058007134e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33865 : (runProg 6 (evenMask 217) (s33865,get4 s33865 0) p33865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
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
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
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
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h42 h64 h78 h91 h94 h96 h103 h106 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s33865 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,Z7475,(R u1 Z4 1)⟩,⟨Z905,Z5382,Z905,Z905⟩,⟨Z1789,Z6286,Z1789,Z1789⟩,⟨(R u53 Z2729 53),Z6989,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4384 u42 42) u106 106),Z7630,(R u68 Z172 68)⟩,⟨Z1090,(R (R Z5546 u42 42) u106 106),Z1090,Z1090⟩,⟨Z1966,Z6518,Z1966,Z1966⟩,⟨(R u121 Z2936 121),(R Z7128 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5063 u42 42) u106 106),(R Z7756 u94 94),(R u65 Z418 65)⟩,⟨(R u96 Z1219 96),(R Z5789 u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2223,Z6728,Z2223,Z2223⟩,⟨Z3353,(R Z7238 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z5220 u91 91) u126 126),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1487,Z6070,Z1487,Z1487⟩,⟨Z2458,Z6886,Z2458,Z2458⟩,⟨Z3633,Z7366,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4171,Z7508,(R u65 Z26 65)⟩,⟨Z950,(R (R Z5414 u120 120) u127 127),Z950,Z950⟩,⟨(R u4 Z1833 4),Z6334,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2750 117),Z7023,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4562 u42 42) u106 106) u112 112),Z7663,(R u65 Z219 65)⟩,⟨(R Z1127 u94 94),(R Z5576 u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2011 103),(R Z6562 u94 94),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u121 Z2981 121),Z7170,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z5095 u91 91) u112 112),Z7792,(R u78 Z478 78)⟩,⟨Z1300,(R Z5826 u126 126),Z1300,Z1300⟩,⟨(R (R Z2266 u42 42) u60 60),Z6770,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3422,Z7260,Z3422,Z3422⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z5272 u42 42) u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u15 Z1567 15),Z6134,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6911,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3727,Z7405,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4250 u127 127),Z7536,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z989 4),(R (R (R (R Z5466 u42 42) u91 91) u106 106) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,Z6394,Z1871,Z1871⟩,⟨(R (R Z2805 u120 120) u126 126),Z7065,(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨(R u15 Z289 15),(R (R (R Z4588 u42 42) u106 106) u127 127),Z7699,(R u15 Z289 15)⟩,⟨Z1163,(R (R Z5691 u112 112) u126 126),Z1163,Z1163⟩,⟨Z2044,Z6630,Z2044,Z2044⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7192 u94 94),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z5148 u42 42) u106 106),Z7837,(R u4 Z561 4)⟩,⟨(R Z1340 u94 94),(R (R Z5868 u126 126) u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2328,Z6801,Z2328,Z2328⟩,⟨Z3503,Z7288,Z3503,Z3503⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z5309 u120 120) u127 127),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6186,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2610,Z6934,Z2610,Z2610⟩,⟨Z3778,Z7430,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4310 u127 127),Z7585,(R u4 Z153 4)⟩,⟨(R u53 Z1033 53),(R (R Z5497 u91 91) u126 126),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1937,Z6462,Z1937,Z1937⟩,⟨(R Z2883 u64 64),Z7091,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4655 u112 112),Z7728,(R u68 Z361 68)⟩,⟨Z1186,(R (R (R Z5766 u42 42) u106 106) u126 126),Z1186,Z1186⟩,⟨(R u121 Z2128 121),Z6682,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3180 u64 64),(R Z7217 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z612 15),(R Z5185 u126 126),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u96 Z1431 96),Z6006,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),(R Z6846 u94 94),(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,⟨Z3582,Z7332,Z3582,Z3582⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5353 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1735,Z6234,Z1735,Z1735⟩,⟨Z2669,Z6962,Z2669,Z2669⟩,⟨Z3830,Z7453,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3886,Z7480,(R u1 Z11 1)⟩,⟨Z914,(R Z5390 u112 112),Z914,Z914⟩,⟨(R u103 Z1797 103),Z6306,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u117 Z2737 117),(R Z6996 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4415 u126 126),Z7639,(R u1 Z176 1)⟩,⟨Z1101,Z5551,Z1101,Z1101⟩,⟨Z1970,Z6526,Z1970,Z1970⟩,⟨(R u121 Z2940 121),(R Z7135 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5073 u91 91),(R Z7763 u94 94),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R Z5796 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2233,Z6749,Z2233,Z2233⟩,⟨Z3373,Z7244,Z3373,Z3373⟩⟩,⟨⟨(R u78 Z693 78),(R Z5231 u120 120),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1497 u94 94),Z6086,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2465,Z6898,Z2465,Z2465⟩,⟨Z3641,Z7375,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4187 u127 127),Z7516,(R u65 Z30 65)⟩,⟨(R Z967 u91 91),(R Z5423 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1838 4),Z6342,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2754 53),Z7034,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4568 u42 42) u106 106),Z7674,(R Z249 u14 14)⟩,⟨Z1134,(R (R Z5663 u42 42) u106 106),Z1134,Z1134⟩,⟨(R u103 Z2018 103),Z6582,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u57 Z3012 57),(R Z7178 u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z517,Z5103,Z7803,Z517⟩,⟨Z1313,(R (R Z5837 u126 126) u127 127),Z1313,Z1313⟩,⟨(R u124 Z2278 124),Z6781,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3465,Z7266,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z715 15),(R Z5278 u112 112),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1571,Z6148,Z1571,Z1571⟩,⟨Z2581,Z6915,Z2581,Z2581⟩,⟨Z3733,Z7412,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4256 u91 91),Z7558,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),(R (R (R (R Z5471 u42 42) u91 91) u106 106) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1893 u39 39),Z6414,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u53 Z2810 53),(R Z7072 u94 94),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4617 u127 127),Z7703,(R Z328 u79 79)⟩,⟨Z1167,(R (R Z5703 u120 120) u126 126),Z1167,Z1167⟩,⟨(R Z2052 u39 39),Z6646,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u124 Z3098 124),Z7196,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5153 u42 42) u106 106) u120 120),Z7846,(R u68 Z574 68)⟩,⟨Z1349,Z5962,Z1349,Z1349⟩,⟨Z2336,Z6814,Z2336,Z2336⟩,⟨Z3531,(R Z7297 u94 94),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5320 u91 91) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1659,Z6197,Z1659,Z1659⟩,⟨Z2634,Z6938,Z2634,Z2634⟩,⟨Z3786,Z7435,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4315 u91 91),(R Z7592 u94 94),(R u4 Z157 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z5505 u91 91) u120 120) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1946,Z6474,Z1946,Z1946⟩,⟨(R u57 Z2917 57),Z7104,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4668 u112 112) u126 126),(R Z7735 u94 94),(R u68 Z372 68)⟩,⟨Z1198,(R (R (R (R Z5770 u42 42) u106 106) u112 112) u120 120),Z1198,Z1198⟩,⟨Z2198,Z6696,Z2198,Z2198⟩,⟨(R Z3232 u64 64),Z7222,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z5194,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u124 Z1436 124),Z6018,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u15 Z2405 15),Z6857,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3587,Z7339,Z3587,Z3587⟩⟩,⟨⟨Z882,Z5358,Z882,Z882⟩,⟨Z1741,Z6246,Z1741,Z1741⟩,⟨(R Z2690 u60 60),(R Z6972 u94 94),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3861,Z7457,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4134,Z7486,(R u1 Z15 1)⟩,⟨Z926,(R (R Z5401 u112 112) u126 126),Z926,Z926⟩,⟨(R u103 Z1808 103),Z6314,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u117 Z2741 117),Z7003,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4474 u42 42) u106 106),(R Z7646 u94 94),(R u65 Z202 65)⟩,⟨Z1114,(R Z5558 u127 127),Z1114,Z1114⟩,⟨Z1974,(R Z6542 u94 94),Z1974,Z1974⟩,⟨(R u121 Z2944 121),Z7155,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z436,Z5079,Z7773,Z436⟩,⟨(R u121 Z1268 121),Z5802,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2238,Z6756,Z2238,Z2238⟩,⟨Z3380,(R Z7249 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5250,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1507,Z6102,Z1507,Z1507⟩,⟨(R Z2475 u64 64),Z6903,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3651,Z7389,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4198,(R Z7523 u94 94),(R u65 Z34 65)⟩,⟨(R u4 Z973 4),(R (R Z5430 u91 91) u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1854 68),(R Z6362 u94 94),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2758 53),Z7042,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z254 u14 14),(R (R (R Z4576 u42 42) u106 106) u120 120),Z7679,(R Z254 u14 14)⟩,⟨Z1151,(R (R Z5667 u42 42) u106 106),Z1151,Z1151⟩,⟨(R u103 Z2023 103),Z6592,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7182,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z5111 u120 120),Z7810,(R (R Z545 u79 79) u91 91)⟩,⟨Z1328,(R (R (R Z5848 u112 112) u120 120) u126 126),Z1328,Z1328⟩,⟨Z2304,Z6787,Z2304,Z2304⟩,⟨Z3488,Z7274,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z719 15),(R Z5291 u127 127),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),Z6160,(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨Z2598,Z6923,Z2598,Z2598⟩,⟨Z3756,Z7420,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4287 u112 112),Z7573,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z5480 u91 91) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1907 117),Z6430,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7078,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4641 u126 126),Z7715,(R u4 Z340 4)⟩,⟨Z1175,(R (R Z5755 u42 42) u106 106),Z1175,Z1175⟩,⟨(R u103 Z2060 103),Z6660,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7200,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z5158 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1367,Z5978,Z1367,Z1367⟩,⟨Z2346,Z6821,Z2346,Z2346⟩,⟨Z3547,Z7301,Z3547,Z3547⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z5326 u91 91) u127 127),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u65 Z1689 65),Z6210,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,Z6943,Z2658,Z2658⟩,⟨Z3800,Z7441,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4352 u91 91),Z7600,(R u68 Z162 68)⟩,⟨(R u117 Z1065 117),(R Z5525 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1954,Z6484,Z1954,Z1954⟩,⟨(R u57 Z2928 57),Z7110,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4688 u126 126),(R Z7739 u94 94),(R u68 Z379 68)⟩,⟨(R Z1206 u32 32),(R (R (R Z5777 u42 42) u106 106) u126 126),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2214,Z6716,Z2214,Z2214⟩,⟨Z3237,(R Z7228 u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u78 Z635 78),(R Z5206 u126 126),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1449,Z6034,Z1449,Z1449⟩,⟨Z2413,Z6869,Z2413,Z2413⟩,⟨Z3595,Z7350,Z3595,Z3595⟩⟩,⟨⟨Z890,(R (R Z5373 u42 42) u106 106),Z890,Z890⟩,⟨Z1761,Z6262,Z1761,Z1761⟩,⟨(R u124 Z2701 124),Z6978,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3874,Z7464,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4152 u42 42) u106 106),Z7501,(R u65 Z20 65)⟩,⟨Z940,(R Z5407 u127 127),Z940,Z940⟩,⟨(R u4 Z1825 4),Z6326,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2745 117),Z7007,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4499 u120 120),Z7656,(R u65 Z212 65)⟩,⟨(R Z1123 u94 94),(R Z5566 u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u103 Z2007 103),(R Z6554 u94 94),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u57 Z2953 57),Z7161,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z5084 u120 120),Z7784,(R Z464 u42 42)⟩,⟨(R u121 Z1280 121),(R (R Z5816 u126 126) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,Z6761,Z2242,Z2242⟩,⟨Z3415,(R Z7253 u94 94),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z5268 u42 42) u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1553,Z6122,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6907 u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3691,Z7399,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4216 u42 42) u106 106),(R Z7528 u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z5452 u91 91) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1862 68),Z6378,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2762 53),Z7048,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z269 78),(R (R (R Z4584 u42 42) u106 106) u126 126),(R Z7691 u94 94),(R u78 Z269 78)⟩,⟨Z1158,(R Z5679 u127 127),Z1158,Z1158⟩,⟨(R u103 Z2027 103),Z6610,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u128 (R u124 Z3084 124) 128),Z7186,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u4 Z554 4),(R Z5131 u112 112),Z7827,(R u4 Z554 4)⟩,⟨(R Z1336 u94 94),(R Z5856 u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2321,Z6791,Z2321,Z2321⟩,⟨Z3495,Z7280,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z723 15),(R Z5302 u127 127),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u96 Z1640 96),Z6174,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2606,Z6927,Z2606,Z2606⟩,⟨Z3762,Z7425,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4295,(R Z7578 u94 94),(R u4 Z145 4)⟩,⟨Z1018,(R (R Z5488 u91 91) u112 112),Z1018,Z1018⟩,⟨(R u117 Z1914 117),Z6442,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2866,(R Z7085 u94 94),Z2866,Z2866⟩⟩,⟨⟨(R u4 Z347 4),(R Z4647 u127 127),Z7721,(R u4 Z347 4)⟩,⟨Z1179,(R (R (R Z5761 u42 42) u106 106) u112 112),Z1179,Z1179⟩,⟨(R u121 Z2121 121),Z6674,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3175,Z7206,Z3175,Z3175⟩⟩,⟨⟨(R u68 Z590 68),(R Z5171 u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1417 u32 32) u60 60),Z5994,(R (R Z1417 u32 32) u60 60),(R (R Z1417 u32 32) u60 60)⟩,⟨Z2351,Z6826,Z2351,Z2351⟩,⟨Z3568,Z7308,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z843 65),Z5332,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,Z6220,Z1706,Z1706⟩,⟨Z2663,Z6954,Z2663,Z2663⟩,⟨Z3826,(R Z7448 u94 94),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4368 u91 91) u127 127),Z7615,(R u68 Z168 68)⟩,⟨Z1076,(R (R Z5542 u42 42) u106 106),Z1076,Z1076⟩,⟨Z1962,Z6502,Z1962,Z1962⟩,⟨(R u121 Z2932 121),Z7119,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4708 u127 127),(R Z7748 u94 94),(R u1 Z392 1)⟩,⟨(R u96 Z1210 96),(R (R (R Z5782 u42 42) u106 106) u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2219,(R Z6721 u94 94),Z2219,Z2219⟩,⟨Z3337,Z7233,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z679 78),(R (R (R Z5212 u42 42) u91 91) u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1471,Z6050,Z1471,Z1471⟩,⟨(R u103 Z2438 103),Z6875,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3603,(R Z7358 u94 94),Z3603,Z3603⟩⟩,⟨⟨Z897,(R (R Z5377 u42 42) u106 106),Z897,Z897⟩,⟨Z1765,Z6274,Z1765,Z1765⟩,⟨(R u53 Z2721 53),Z6983,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3878,Z7470,Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3883,Z7476,(R u1 Z8 1)⟩,⟨Z908,(R Z5383 u112 112),Z908,Z908⟩,⟨(R Z1790 u39 39),Z6294,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u53 Z2731 53),Z6990,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z173 68),Z4391,(R Z7633 u94 94),(R u68 Z173 68)⟩,⟨Z1093,(R (R (R Z5547 u42 42) u106 106) u120 120),Z1093,Z1093⟩,⟨Z1967,Z6520,Z1967,Z1967⟩,⟨(R u121 Z2937 121),(R Z7131 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5066 u112 112),(R Z7757 u94 94),(R u65 Z421 65)⟩,⟨(R u96 Z1222 96),Z5790,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2224,Z6734,Z2224,Z2224⟩,⟨Z3355,Z7239,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z5221 u91 91) u127 127),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1490,Z6074,Z1490,Z1490⟩,⟨Z2459,(R Z6891 u94 94),Z2459,Z2459⟩,⟨Z3635,Z7367,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4175 u120 120),Z7509,(R u65 Z27 65)⟩,⟨Z956,(R (R Z5417 u126 126) u127 127),Z956,Z956⟩,⟨(R u4 Z1834 4),Z6336,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2751 117),Z7024,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z225,(R (R (R Z4563 u42 42) u106 106) u112 112),Z7665,Z225⟩,⟨(R Z1128 u94 94),(R (R Z5582 u120 120) u126 126),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2012 103),Z6570,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2999,Z7173,Z2999,Z2999⟩⟩,⟨⟨(R Z490 u106 106),(R Z5097 u91 91),Z7794,(R Z490 u106 106)⟩,⟨Z1302,(R Z5827 u127 127),Z1302,Z1302⟩,⟨(R Z2267 u60 60),Z6775,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3424,Z7261,Z3424,Z3424⟩⟩,⟨⟨(R u15 Z712 15),(R (R (R Z5273 u42 42) u106 106) u120 120),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1568,Z6138,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6912,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3729,Z7407,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z88,(R Z4251 u127 127),Z7549,Z88⟩,⟨(R u4 Z990 4),(R (R (R Z5467 u42 42) u91 91) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1879 53),Z6402,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2806,Z7068,Z2806,Z2806⟩⟩,⟨⟨(R Z304 u39 39),Z4592,Z7700,(R Z304 u39 39)⟩,⟨Z1164,(R (R Z5692 u112 112) u127 127),Z1164,Z1164⟩,⟨Z2046,Z6634,Z2046,Z2046⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7193,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z5149 u42 42) u106 106),Z7838,(R u4 Z563 4)⟩,⟨Z1343,(R (R (R Z5871 u120 120) u126 126) u127 127),Z1343,Z1343⟩,⟨Z2330,Z6803,Z2330,Z2330⟩,⟨Z3505,Z7290,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5312 u126 126) u127 127),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6190,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2611,Z6935,Z2611,Z2611⟩,⟨Z3780,Z7431,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4311 u127 127),Z7586,(R u4 Z154 4)⟩,⟨(R u53 Z1038 53),(R (R Z5498 u91 91) u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1939,Z6466,Z1939,Z1939⟩,⟨(R Z2884 u64 64),Z7095,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4656 u112 112),Z7730,(R u68 Z365 68)⟩,⟨Z1189,(R (R (R Z5767 u42 42) u106 106) u127 127),Z1189,Z1189⟩,⟨(R Z2131 u106 106),Z6690,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3181 u64 64),Z7218,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u15 Z613 15),(R Z5186 u127 127),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u96 Z1432 96),Z6010,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2401,Z6851,Z2401,Z2401⟩,⟨Z3583,(R Z7333 u94 94),Z3583,Z3583⟩⟩,⟨⟨Z859,Z5355,Z859,Z859⟩,⟨(R Z1736 u42 42),Z6236,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2672,Z6967,Z2672,Z2672⟩,⟨Z3835,Z7454,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3934 u42 42) u106 106),Z7481,(R u1 Z12 1)⟩,⟨Z915,(R Z5393 u120 120),Z915,Z915⟩,⟨(R u103 Z1802 103),Z6308,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u117 Z2738 117),(R Z6997 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4416 u126 126),Z7640,(R u1 Z180 1)⟩,⟨Z1103,(R Z5552 u112 112),Z1103,Z1103⟩,⟨Z1971,(R Z6534 u94 94),Z1971,Z1971⟩,⟨(R u121 Z2941 121),Z7140,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z428 65),Z5074,(R Z7764 u94 94),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R (R Z5798 u112 112) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2235,Z6752,Z2235,Z2235⟩,⟨Z3375,Z7245,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z696 78),(R Z5233 u126 126),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1498 u94 94),Z6090,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2467,Z6899,Z2467,Z2467⟩,⟨Z3642,Z7380,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4188 u127 127),Z7518,(R u65 Z31 65)⟩,⟨(R Z968 u91 91),(R (R Z5424 u91 91) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1848 68),Z6350,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2755 53),Z7038,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4569 u42 42) u106 106),Z7675,(R Z250 u14 14)⟩,⟨Z1135,(R (R Z5664 u42 42) u106 106),Z1135,Z1135⟩,⟨(R u103 Z2020 103),Z6586,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u57 Z3013 57),Z7179,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z5105 u42 42) u106 106),Z7805,(R (R Z540 u79 79) u91 91)⟩,⟨Z1316,(R (R Z5839 u112 112) u120 120),Z1316,Z1316⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6783 u94 94),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3470,Z7269,Z3470,Z3470⟩⟩,⟨⟨(R u15 Z716 15),(R Z5284 u127 127),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u15 Z1572 15),Z6150,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2582,Z6917,Z2582,Z2582⟩,⟨Z3735,Z7414,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4274 u42 42) u106 106),Z7562,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),(R (R (R (R Z5472 u42 42) u91 91) u106 106) u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6418,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2817 53),Z7073,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z334,(R Z4619 u127 127),Z7706,Z334⟩,⟨Z1169,(R (R Z5707 u126 126) u127 127),Z1169,Z1169⟩,⟨(R Z2055 u39 39),Z6654,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u124 Z3102 124),Z7197,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5155 u42 42) u106 106) u126 126),Z7849,(R u68 Z577 68)⟩,⟨Z1358,Z5966,Z1358,Z1358⟩,⟨Z2342,Z6815,Z2342,Z2342⟩,⟨Z3534,Z7298,Z3534,Z3534⟩⟩,⟨⟨(R u15 Z767 15),(R Z5322 u91 91),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u1 Z1663 1),Z6198,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,Z6939,Z2635,Z2635⟩,⟨Z3787,Z7438,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4316 u91 91),(R Z7594 u94 94),(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z5508 u91 91) u126 126) u127 127),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1948,Z6478,Z1948,Z1948⟩,⟨(R u57 Z2918 57),Z7105,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4674,(R Z7736 u94 94),(R u68 Z373 68)⟩,⟨(R Z1203 u32 32),(R (R (R (R Z5772 u42 42) u106 106) u112 112) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2207,Z6702,Z2207,Z2207⟩,⟨(R Z3233 u64 64),Z7223,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z5198 u42 42) u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u124 (R u96 Z1438 96) 124),Z6020,(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨Z2407,Z6860,Z2407,Z2407⟩,⟨Z3589,Z7340,Z3589,Z3589⟩⟩,⟨⟨Z885,(R Z5359 u120 120),Z885,Z885⟩,⟨Z1744,(R Z6254 u94 94),Z1744,Z1744⟩,⟨(R Z2692 u60 60),Z6973,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3866,Z7458,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4135,Z7492,(R u1 Z16 1)⟩,⟨Z932,(R (R Z5402 u112 112) u127 127),Z932,Z932⟩,⟨Z1815,Z6316,Z1815,Z1815⟩,⟨(R u117 Z2742 117),Z7004,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4476 u42 42) u106 106),(R Z7647 u94 94),(R u65 Z206 65)⟩,⟨Z1115,(R Z5559 u112 112),Z1115,Z1115⟩,⟨Z1975,(R Z6546 u94 94),Z1975,Z1975⟩,⟨(R u121 Z2945 121),Z7158,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z440,Z5080,Z7779,Z440⟩,⟨(R u121 Z1270 121),(R Z5805 u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2239,Z6758,Z2239,Z2239⟩,⟨Z3382,(R Z7250 u94 94),Z3382,Z3382⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5251 u112 112),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1509,Z6110,Z1509,Z1509⟩,⟨(R Z2477 u64 64),Z6904,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3663,Z7392,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4199,(R Z7525 u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z976 4),(R (R (R Z5444 u42 42) u91 91) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1857 68),Z6370,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2759 53),(R Z7043 u94 94),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z262 78),(R (R (R Z4581 u42 42) u106 106) u126 126),Z7682,(R u78 Z262 78)⟩,⟨Z1153,(R (R (R Z5668 u42 42) u106 106) u120 120),Z1153,Z1153⟩,⟨(R u103 Z2024 103),Z6594,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7183,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z546,(R Z5113 u126 126),Z7812,Z546⟩,⟨Z1329,(R (R (R Z5849 u112 112) u120 120) u127 127),Z1329,Z1329⟩,⟨Z2316,Z6788,Z2316,Z2316⟩,⟨Z3489,Z7275,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z720 15),(R Z5292 u112 112),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u96 Z1637 96),Z6162,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2599,Z6924,Z2599,Z2599⟩,⟨Z3758,Z7421,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4288 u112 112),Z7574,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5481 u91 91) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6434,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2845 117),Z7079,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4643 u126 126),Z7716,(R u4 Z341 4)⟩,⟨Z1176,(R (R (R Z5757 u42 42) u106 106) u120 120),Z1176,Z1176⟩,⟨(R (R Z2082 u112 112) u120 120),Z6662,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7203,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z5164 u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1394,Z5982,Z1394,Z1394⟩,⟨Z2347,Z6823,Z2347,Z2347⟩,⟨Z3548,Z7303,Z3548,Z3548⟩⟩,⟨⟨Z811,Z5328,Z811,Z811⟩,⟨(R u65 Z1692 65),Z6212,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2660,Z6944,Z2660,Z2660⟩,⟨Z3803,Z7442,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4355 u91 91) u120 120),Z7601,(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),Z5526,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1957,Z6486,Z1957,Z1957⟩,⟨(R u57 Z2929 57),Z7112,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z384,(R Z4703 u126 126),(R Z7742 u94 94),Z384⟩,⟨(R Z1207 u32 32),(R (R (R Z5778 u42 42) u106 106) u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2215,Z6717,Z2215,Z2215⟩,⟨Z3317,Z7229,Z3317,Z3317⟩⟩,⟨⟨Z644,(R Z5207 u127 127),Z644,Z644⟩,⟨Z1450,Z6038,Z1450,Z1450⟩,⟨(R u15 Z2414 15),Z6870,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3596,Z7351,Z3596,Z3596⟩⟩,⟨⟨Z892,(R (R Z5374 u42 42) u106 106),Z892,Z892⟩,⟨(R Z1762 u106 106),Z6266,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u124 Z2706 124),Z6979,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3875,Z7465,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4159,(R Z7502 u94 94),(R u65 Z21 65)⟩,⟨Z941,(R Z5410 u126 126),Z941,Z941⟩,⟨(R u4 Z1827 4),Z6328,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2747 117),Z7010,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4555 u42 42) u106 106),Z7657,(R u65 Z213 65)⟩,⟨(R Z1124 u94 94),(R (R Z5570 u112 112) u126 126),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u103 Z2008 103),(R Z6556 u94 94),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u57 Z2955 57),Z7163,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z5087 u127 127),Z7787,(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1282 u91 91),(R Z5817 u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2247,Z6762,Z2247,Z2247⟩,⟨Z3417,(R Z7254 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z5269 u42 42) u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1564,Z6124,Z1564,Z1564⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6908,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3696,Z7400,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4224,(R Z7529 u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z5453 u91 91) u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1863 68),Z6382,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2785 117),Z7050,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z274 78),(R (R (R Z4585 u42 42) u106 106) u127 127),(R Z7693 u94 94),(R u78 Z274 78)⟩,⟨Z1160,(R Z5683 u120 120),Z1160,Z1160⟩,⟨(R u103 Z2028 103),Z6614,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7189,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u4 Z555 4),Z5133,Z7833,(R u4 Z555 4)⟩,⟨(R Z1337 u94 94),(R (R Z5859 u120 120) u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2322,Z6797,Z2322,Z2322⟩,⟨Z3496,Z7283,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z724 15),(R Z5303 u120 120),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6176,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2607,Z6928,Z2607,Z2607⟩,⟨Z3763,Z7426,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4296,Z7582,(R u4 Z146 4)⟩,⟨Z1023,(R (R (R Z5492 u91 91) u112 112) u126 126),Z1023,Z1023⟩,⟨(R u117 Z1917 117),Z6450,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2878,Z7086,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z351 4),(R Z4648 u127 127),Z7723,(R u4 Z351 4)⟩,⟨Z1180,(R (R Z5762 u42 42) u106 106),Z1180,Z1180⟩,⟨(R u121 Z2123 121),Z6676,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3177,Z7212,Z3177,Z3177⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z5176 u112 112) u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1418 u60 60),Z5998,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2356,(R Z6839 u94 94),Z2356,Z2356⟩,⟨Z3570,Z7317,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z845 65),(R Z5333 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,Z6222,Z1712,Z1712⟩,⟨Z2665,Z6956,Z2665,Z2665⟩,⟨Z3827,(R Z7449 u94 94),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4376,Z7620,(R u68 Z169 68)⟩,⟨Z1078,(R (R Z5543 u42 42) u106 106),Z1078,Z1078⟩,⟨Z1963,Z6510,Z1963,Z1963⟩,⟨(R u121 Z2933 121),Z7122,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4719 u120 120) u127 127),(R Z7751 u94 94),(R u1 Z395 1)⟩,⟨Z1211,(R (R (R (R Z5784 u42 42) u106 106) u120 120) u126 126),Z1211,Z1211⟩,⟨Z2220,Z6722,Z2220,Z2220⟩,⟨Z3341,Z7234,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z680 78),(R Z5214 u91 91),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1472,Z6054,Z1472,Z1472⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),Z6878,(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,⟨Z3613,(R Z7359 u94 94),Z3613,Z3613⟩⟩,⟨⟨Z899,(R (R (R Z5378 u42 42) u106 106) u120 120),Z899,Z899⟩,⟨Z1773,Z6278,Z1773,Z1773⟩,⟨(R u53 Z2724 53),Z6986,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3879,Z7471,Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3884,Z7477,(R u1 Z9 1)⟩,⟨Z911,Z5384,Z911,Z911⟩,⟨(R u103 Z1792 103),Z6298,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R u53 Z2735 53),(R Z6992 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z174 68),Z4392,Z7634,(R u68 Z174 68)⟩,⟨Z1098,(R (R (R Z5549 u42 42) u106 106) u126 126),Z1098,Z1098⟩,⟨Z1968,Z6522,Z1968,Z1968⟩,⟨(R u121 Z2938 121),(R Z7133 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z422 65),Z5068,(R Z7759 u94 94),(R u65 Z422 65)⟩,⟨(R Z1231 u120 120),(R Z5794 u126 126),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2225,(R Z6738 u94 94),Z2225,Z2225⟩,⟨Z3357,Z7242,Z3357,Z3357⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z5225 u42 42) u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1495 u94 94),Z6078,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2461,Z6892,Z2461,Z2461⟩,⟨Z3637,Z7368,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4184 u126 126),Z7510,(R u65 Z28 65)⟩,⟨(R Z964 u91 91),(R Z5419 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1836 4),Z6338,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2752 117),Z7031,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z228,(R (R (R Z4564 u42 42) u106 106) u112 112),Z7669,Z228⟩,⟨Z1129,(R (R Z5583 u120 120) u127 127),Z1129,Z1129⟩,⟨(R u103 Z2013 103),Z6578,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u57 Z3010 57),Z7176,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z493,(R (R Z5100 u91 91) u126 126),Z7797,Z493⟩,⟨Z1305,(R Z5830 u126 126),Z1305,Z1305⟩,⟨(R (R Z2268 u42 42) u60 60),Z6779,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3430,Z7262,Z3430,Z3430⟩⟩,⟨⟨(R u15 Z713 15),(R (R (R Z5275 u42 42) u106 106) u126 126),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u15 Z1569 15),Z6142,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2560,Z6913,Z2560,Z2560⟩,⟨Z3730,Z7408,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4252 u127 127),Z7553,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),(R (R (R Z5468 u42 42) u91 91) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1888 53),Z6406,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2807 53),Z7070,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u103 Z317 103),Z4602,Z7701,(R u103 Z317 103)⟩,⟨Z1165,(R Z5694 u120 120),Z1165,Z1165⟩,⟨Z2047,Z6638,Z2047,Z2047⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7194,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5150 u42 42) u106 106) u112 112),Z7843,(R u4 Z564 4)⟩,⟨Z1346,Z5954,Z1346,Z1346⟩,⟨Z2332,Z6809,Z2332,Z2332⟩,⟨Z3506,Z7295,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z731 15),(R Z5313 u91 91),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z6194 u94 94),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2613,(R Z6936 u94 94),Z2613,Z2613⟩,⟨Z3782,Z7432,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4312 u127 127),(R Z7588 u94 94),(R u4 Z155 4)⟩,⟨(R u117 Z1053 117),(R (R Z5501 u91 91) u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1942,Z6468,Z1942,Z1942⟩,⟨(R Z2885 u64 64),Z7096,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4659 u112 112) u120 120),(R Z7733 u94 94),(R u68 Z366 68)⟩,⟨Z1192,(R (R (R Z5768 u42 42) u106 106) u112 112),Z1192,Z1192⟩,⟨Z2189,Z6692,Z2189,Z2189⟩,⟨(R Z3182 u64 64),Z7220,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z5192 u126 126) u127 127),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u124 (R u96 Z1433 96) 124),Z6014,(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨Z2402,Z6852,Z2402,Z2402⟩,⟨Z3585,Z7334,Z3585,Z3585⟩⟩,⟨⟨Z864,(R Z5356 u112 112),Z864,Z864⟩,⟨(R Z1738 u42 42),Z6238,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2673,Z6968,Z2673,Z2673⟩,⟨Z3837,Z7455,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4126,Z7483,(R u1 Z13 1)⟩,⟨Z916,(R Z5395 u126 126),Z916,Z916⟩,⟨(R u103 Z1803 103),(R Z6310 u94 94),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2739 117),(R Z6998 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4417 u127 127),Z7641,(R u1 Z181 1)⟩,⟨Z1105,(R Z5555 u120 120),Z1105,Z1105⟩,⟨Z1972,(R Z6536 u94 94),Z1972,Z1972⟩,⟨(R u121 Z2942 121),Z7141,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z430 65),Z5076,(R Z7766 u94 94),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),(R (R Z5800 u112 112) u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2236,(R Z6754 u94 94),Z2236,Z2236⟩,⟨Z3376,Z7246,Z3376,Z3376⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5234 u127 127),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1499,Z6092,Z1499,Z1499⟩,⟨Z2469,Z6901,Z2469,Z2469⟩,⟨Z3644,Z7384,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4194 u91 91),Z7520,(R u65 Z32 65)⟩,⟨(R Z969 u91 91),(R (R Z5427 u91 91) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1851 68),Z6354,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2756 53),Z7040,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z251,(R (R Z4572 u42 42) u106 106),Z7676,Z251⟩,⟨Z1137,(R (R (R Z5665 u42 42) u106 106) u112 112),Z1137,Z1137⟩,⟨(R u103 Z2021 103),Z6588,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u57 Z3014 57),Z7180,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z543 u91 91),Z5107,Z7806,(R Z543 u91 91)⟩,⟨Z1317,(R (R Z5842 u112 112) u127 127),Z1317,Z1317⟩,⟨Z2295,Z6785,Z2295,Z2295⟩,⟨Z3471,Z7270,Z3471,Z3471⟩⟩,⟨⟨(R u15 Z717 15),(R Z5285 u112 112),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u15 Z1573 15),Z6154,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2583,Z6920,Z2583,Z2583⟩,⟨Z3739,Z7417,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4275 u42 42) u106 106),Z7567,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z5474 u91 91) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1903 117),Z6422,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2819 53),Z7076,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4624 u112 112),Z7708,(R u4 Z335 4)⟩,⟨Z1172,(R (R Z5753 u42 42) u106 106),Z1172,Z1172⟩,⟨Z2056,Z6656,Z2056,Z2056⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7198,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5156 u42 42) u106 106) u127 127),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1363,Z5970,Z1363,Z1363⟩,⟨Z2344,(R Z6819 u94 94),Z2344,Z2344⟩,⟨Z3540,Z7299,Z3540,Z3540⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5323 u91 91) u120 120),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u1 Z1666 1),Z6202,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2639,Z6940,Z2639,Z2639⟩,⟨Z3789,Z7439,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4330 u42 42) u91 91) u106 106),(R Z7595 u94 94),(R u68 Z160 68)⟩,⟨(R u117 Z1062 117),(R (R Z5522 u42 42) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1950,Z6480,Z1950,Z1950⟩,⟨(R u57 Z2921 57),Z7107,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4676,(R Z7737 u94 94),(R u68 Z377 68)⟩,⟨(R Z1204 u32 32),(R (R (R (R Z5773 u42 42) u106 106) u112 112) u127 127),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2211,Z6704,Z2211,Z2211⟩,⟨(R Z3234 u64 64),Z7224,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),Z5200,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u124 (R u96 Z1439 96) 124),Z6022,(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨(R u15 Z2408 15),Z6861,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3591,Z7344,Z3591,Z3591⟩⟩,⟨⟨Z887,(R Z5361 u126 126),Z887,Z887⟩,⟨Z1750,Z6258,Z1750,Z1750⟩,⟨(R u124 Z2694 124),Z6976,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3868,Z7459,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4143,Z7498,(R u1 Z17 1)⟩,⟨Z935,Z5403,Z935,Z935⟩,⟨Z1818,Z6318,Z1818,Z1818⟩,⟨(R u117 Z2743 117),Z7005,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4487 u112 112),(R Z7648 u94 94),(R u65 Z207 65)⟩,⟨Z1118,(R Z5564 u126 126),Z1118,Z1118⟩,⟨Z1976,(R Z6548 u94 94),Z1976,Z1976⟩,⟨Z2946,Z7159,Z2946,Z2946⟩⟩,⟨⟨(R Z461 u14 14),(R Z5081 u112 112),Z7782,(R Z461 u14 14)⟩,⟨(R u121 Z1271 121),(R Z5806 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2240,Z6759,Z2240,Z2240⟩,⟨Z3412,(R Z7251 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5256 u126 126),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1518,Z6114,Z1518,Z1518⟩,⟨(R Z2478 u64 64),Z6905,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3675,Z7393,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4208,(R Z7526 u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z978 4),(R Z5446 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1859 68),Z6374,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2760 53),Z7044,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z263 78),(R (R (R Z4582 u42 42) u106 106) u126 126),Z7683,(R u78 Z263 78)⟩,⟨Z1156,(R (R (R Z5670 u42 42) u106 106) u126 126),Z1156,Z1156⟩,⟨(R u103 Z2025 103),Z6602,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u121 Z3039 121),Z7184,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z5114 u127 127),Z7818,(R u4 Z548 4)⟩,⟨Z1330,(R (R (R Z5852 u112 112) u126 126) u127 127),Z1330,Z1330⟩,⟨Z2318,Z6789,Z2318,Z2318⟩,⟨Z3491,Z7278,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z5296 u112 112) u126 126),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u96 Z1638 96),Z6164,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2602,Z6925,Z2602,Z2602⟩,⟨Z3759,Z7423,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z4291,Z7575,(R u4 Z143 4)⟩,⟨(R u68 Z1015 68),(R (R Z5486 u91 91) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6438,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7080,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4644 u126 126),Z7719,(R u4 Z345 4)⟩,⟨Z1177,(R (R (R Z5759 u42 42) u106 106) u126 126),Z1177,Z1177⟩,⟨Z2083,Z6664,Z2083,Z2083⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7204,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z5165 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1396,Z5986,Z1396,Z1396⟩,⟨Z2348,Z6824,Z2348,Z2348⟩,⟨Z3550,Z7304,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5330 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z6214,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2661,(R Z6949 u94 94),Z2661,Z2661⟩,⟨Z3806,(R Z7444 u94 94),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4366 u91 91) u127 127),Z7602,(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),(R Z5530 u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1959,(R Z6494 u94 94),Z1959,Z1959⟩,⟨(R u121 Z2930 121),Z7114,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z387,(R Z4704 u126 126),(R Z7745 u94 94),Z387⟩,⟨(R Z1208 u32 32),(R (R (R Z5779 u42 42) u106 106) u120 120),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2216,Z6718,Z2216,Z2216⟩,⟨Z3325,Z7231,Z3325,Z3325⟩⟩,⟨⟨Z645,(R Z5208 u91 91),Z645,Z645⟩,⟨Z1469,Z6042,Z1469,Z1469⟩,⟨(R u15 Z2417 15),Z6871,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3599,(R Z7353 u94 94),Z3599,Z3599⟩⟩,⟨⟨Z894,(R (R (R Z5375 u42 42) u106 106) u112 112),Z894,Z894⟩,⟨(R Z1763 u106 106),Z6270,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u124 Z2707 124),Z6980,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3876,Z7466,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4163 u112 112),Z7503,(R u65 Z24 65)⟩,⟨Z942,(R Z5411 u127 127),Z942,Z942⟩,⟨(R u4 Z1828 4),Z6330,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2748 117),Z7013,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4556 u42 42) u106 106),Z7658,(R u65 Z214 65)⟩,⟨Z1125,(R (R Z5571 u112 112) u127 127),Z1125,Z1125⟩,⟨(R u103 Z2009 103),(R Z6558 u94 94),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7164,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u78 Z467 78),(R Z5088 u91 91),Z7788,(R u78 Z467 78)⟩,⟨Z1288,(R (R Z5821 u112 112) u126 126),Z1288,Z1288⟩,⟨Z2249,Z6765,Z2249,Z2249⟩,⟨Z3418,(R Z7255 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z709 15),(R (R (R Z5270 u42 42) u106 106) u112 112),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u15 Z1565 15),Z6126,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6909,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3719,(R Z7401 u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4236,Z7534,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z986 4),(R (R (R Z5464 u42 42) u91 91) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1864 68),Z6386,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2786 117),Z7051,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z277,(R (R (R Z4586 u42 42) u106 106) u127 127),(R Z7694 u94 94),Z277⟩,⟨Z1161,(R Z5686 u127 127),Z1161,Z1161⟩,⟨(R u103 Z2029 103),Z6618,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7190,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u4 Z557 4),(R Z5134 u120 120),Z7834,(R u4 Z557 4)⟩,⟨Z1338,(R (R Z5862 u126 126) u127 127),Z1338,Z1338⟩,⟨Z2323,Z6798,Z2323,Z2323⟩,⟨Z3498,Z7284,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z725 15),(R Z5305 u126 126),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6178,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2608,Z6929,Z2608,Z2608⟩,⟨Z3775,Z7428,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4307 u126 126),Z7583,(R u4 Z147 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z5493 u91 91) u112 112) u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1924,(R Z6454 u94 94),Z1924,Z1924⟩,⟨(R Z2880 u64 64),Z7087,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4649 u112 112),Z7724,(R u4 Z352 4)⟩,⟨Z1181,(R (R Z5763 u42 42) u106 106),Z1181,Z1181⟩,⟨(R u121 Z2125 121),Z6678,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3178,Z7213,Z3178,Z3178⟩⟩,⟨⟨Z595,(R (R Z5177 u112 112) u127 127),Z595,Z595⟩,⟨(R (R Z1419 u32 32) u60 60),Z6002,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2362,(R Z6843 u94 94),Z2362,Z2362⟩,⟨Z3575,Z7323,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z849 65),(R Z5336 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1724,Z6224,Z1724,Z1724⟩,⟨Z2666,Z6960,Z2666,Z2666⟩,⟨Z3828,(R Z7450 u94 94),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4381 u42 42) u106 106),Z7624,(R u68 Z170 68)⟩,⟨Z1087,(R (R (R Z5544 u42 42) u106 106) u112 112),Z1087,Z1087⟩,⟨Z1964,Z6512,Z1964,Z1964⟩,⟨(R u121 Z2934 121),Z7124,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z5058 u91 91),(R Z7754 u94 94),(R u1 Z396 1)⟩,⟨(R u96 Z1213 96),(R (R (R (R Z5785 u42 42) u106 106) u120 120) u127 127),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2221,Z6725,Z2221,Z2221⟩,⟨Z3351,Z7235,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z5215 u91 91) u112 112),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1473,Z6058,Z1473,Z1473⟩,⟨Z2455,Z6879,Z2455,Z2455⟩,⟨Z3620,Z7364,Z3620,Z3620⟩⟩,⟨⟨Z901,(R (R (R Z5380 u42 42) u106 106) u126 126),Z901,Z901⟩,⟨(R Z1787 u39 39),Z6282,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2725 53),Z6987,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3880,Z7472,Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3885,Z7479,(R u1 Z10 1)⟩,⟨Z913,(R Z5389 u127 127),Z913,Z913⟩,⟨(R u103 Z1796 103),Z6302,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u53 Z2736 53),(R Z6995 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z175,(R Z4395 u112 112),Z7637,Z175⟩,⟨Z1099,(R (R (R Z5550 u42 42) u106 106) u127 127),Z1099,Z1099⟩,⟨Z1969,Z6524,Z1969,Z1969⟩,⟨(R u121 Z2939 121),(R Z7134 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5072 u127 127),(R Z7760 u94 94),(R u65 Z424 65)⟩,⟨Z1235,(R Z5795 u127 127),Z1235,Z1235⟩,⟨Z2228,Z6740,Z2228,Z2228⟩,⟨Z3359,Z7243,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z691 78),(R Z5228 u112 112),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1496 u94 94),Z6082,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2463,Z6895,Z2463,Z2463⟩,⟨Z3639,Z7371,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4186 u127 127),Z7513,(R u65 Z29 65)⟩,⟨Z966,(R (R (R Z5421 u42 42) u91 91) u106 106),Z966,Z966⟩,⟨(R u4 Z1837 4),Z6340,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2753,Z7032,Z2753,Z2753⟩⟩,⟨⟨Z244,(R (R Z4566 u42 42) u106 106),Z7673,Z244⟩,⟨Z1132,(R (R Z5586 u126 126) u127 127),Z1132,Z1132⟩,⟨(R u103 Z2016 103),Z6580,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u57 Z3011 57),Z7177,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z5101 u91 91) u127 127),Z7801,(R u15 Z512 15)⟩,⟨Z1310,(R Z5831 u127 127),Z1310,Z1310⟩,⟨(R u124 Z2276 124),Z6780,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3462,Z7263,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z714 15),(R (R (R Z5276 u42 42) u106 106) u127 127),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u15 Z1570 15),Z6146,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2576,Z6914,Z2576,Z2576⟩,⟨Z3732,Z7411,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4255 u91 91),Z7557,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),(R (R (R (R Z5469 u42 42) u91 91) u106 106) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1891 53),(R Z6410 u94 94),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2808 53),Z7071,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u103 Z323 103),(R Z4616 u126 126),Z7702,(R u103 Z323 103)⟩,⟨Z1166,(R Z5696 u126 126),Z1166,Z1166⟩,⟨Z2050,Z6644,Z2050,Z2050⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7195,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z5151 u42 42) u106 106),Z7844,(R u4 Z566 4)⟩,⟨Z1347,Z5958,Z1347,Z1347⟩,⟨Z2334,Z6813,Z2334,Z2334⟩,⟨Z3530,Z7296,Z3530,Z3530⟩⟩,⟨⟨Z758,(R (R (R Z5317 u42 42) u91 91) u106 106),Z758,Z758⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z6196 u94 94),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2623,Z6937,Z2623,Z2623⟩,⟨Z3783,(R Z7434 u94 94),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4314 u91 91),(R Z7591 u94 94),(R u4 Z156 4)⟩,⟨(R u117 Z1056 117),(R (R Z5502 u91 91) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1945,Z6470,Z1945,Z1945⟩,⟨(R u57 Z2914 57),Z7098,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4660 u112 112) u120 120),(R Z7734 u94 94),(R u68 Z367 68)⟩,⟨Z1195,(R (R (R Z5769 u42 42) u106 106) u112 112),Z1195,Z1195⟩,⟨Z2196,Z6694,Z2196,Z2196⟩,⟨Z3183,Z7221,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z615 15),(R Z5193 u91 91),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u124 Z1435 124),Z6016,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2404,Z6853,Z2404,Z2404⟩,⟨Z3586,Z7337,Z3586,Z3586⟩⟩,⟨⟨Z879,Z5357,Z879,Z879⟩,⟨Z1739,Z6242,Z1739,Z1739⟩,⟨Z2689,Z6971,Z2689,Z2689⟩,⟨Z3854,Z7456,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4127,Z7484,(R u1 Z14 1)⟩,⟨Z917,(R Z5396 u127 127),Z917,Z917⟩,⟨Z1805,(R Z6312 u94 94),Z1805,Z1805⟩,⟨(R u117 Z2740 117),(R Z6999 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4419 u127 127),(R Z7643 u94 94),(R u1 Z182 1)⟩,⟨Z1108,(R Z5557 u126 126),Z1108,Z1108⟩,⟨Z1973,(R Z6538 u94 94),Z1973,Z1973⟩,⟨(R u121 Z2943 121),Z7142,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5078 u42 42) u106 106),Z7772,(R u65 Z431 65)⟩,⟨(R u57 Z1253 57),(R (R Z5801 u112 112) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2237,Z6755,Z2237,Z2237⟩,⟨Z3378,(R Z7248 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z5248 u42 42) u106 106),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1505,Z6094,Z1505,Z1505⟩,⟨Z2472,Z6902,Z2472,Z2472⟩,⟨Z3649,Z7385,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4195 u91 91),(R Z7522 u94 94),(R u65 Z33 65)⟩,⟨Z970,(R (R Z5429 u91 91) u126 126),Z970,Z970⟩,⟨(R u68 Z1853 68),Z6358,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2757 53),Z7041,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z253 u14 14),(R (R (R Z4574 u42 42) u106 106) u120 120),Z7678,(R Z253 u14 14)⟩,⟨Z1146,(R (R Z5666 u42 42) u106 106),Z1146,Z1146⟩,⟨(R u103 Z2022 103),Z6590,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u57 Z3015 57),Z7181,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z5108 u112 112),Z7809,(R (R Z544 u79 79) u91 91)⟩,⟨Z1322,(R (R Z5846 u112 112) u127 127),Z1322,Z1322⟩,⟨Z2299,Z6786,Z2299,Z2299⟩,⟨Z3472,Z7273,Z3472,Z3472⟩⟩,⟨⟨(R u15 Z718 15),(R Z5290 u126 126),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u96 Z1581 96),Z6158,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2585,Z6921,Z2585,Z2585⟩,⟨Z3741,Z7418,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4276 u42 42) u106 106),(R Z7568 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5476 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1905 117),Z6426,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2821 53),Z7077,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4632,Z7710,(R u4 Z339 4)⟩,⟨Z1174,(R (R (R Z5754 u42 42) u106 106) u112 112),Z1174,Z1174⟩,⟨(R u103 Z2057 103),Z6658,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7199,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),Z5157,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1364,Z5974,Z1364,Z1364⟩,⟨Z2345,Z6820,Z2345,Z2345⟩,⟨Z3546,Z7300,Z3546,Z3546⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z5325 u91 91) u126 126),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u1 Z1672 1),Z6206,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2649,Z6942,Z2649,Z2649⟩,⟨Z3799,Z7440,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4332 u42 42) u91 91) u106 106),Z7599,(R u68 Z161 68)⟩,⟨(R u117 Z1064 117),Z5524,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1951,Z6482,Z1951,Z1951⟩,⟨(R u57 Z2922 57),(R Z7108 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4679 u120 120),(R Z7738 u94 94),(R u68 Z378 68)⟩,⟨Z1205,(R (R (R Z5775 u42 42) u106 106) u120 120),Z1205,Z1205⟩,⟨Z2212,Z6714,Z2212,Z2212⟩,⟨(R Z3235 u64 64),Z7227,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),(R Z5201 u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1447,Z6030,Z1447,Z1447⟩,⟨(R u15 Z2411 15),Z6865,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3593,Z7347,Z3593,Z3593⟩⟩,⟨⟨Z888,(R Z5362 u127 127),Z888,Z888⟩,⟨(R Z1760 u106 106),Z6260,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u124 Z2700 124),Z6977,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3873,Z7462,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4150 u42 42) u106 106),Z7499,(R u1 Z18 1)⟩,⟨Z938,(R Z5406 u126 126),Z938,Z938⟩,⟨(R u4 Z1822 4),Z6322,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2744 117),Z7006,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4488 u112 112),(R Z7649 u94 94),(R u65 Z208 65)⟩,⟨Z1121,(R Z5565 u127 127),Z1121,Z1121⟩,⟨(R u103 Z2004 103),(R Z6550 u94 94),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u57 Z2951 57),Z7160,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z5083,Z7783,(R (R Z462 u14 14) u42 42)⟩,⟨(R u121 Z1279 121),(R Z5809 u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2241,Z6760,Z2241,Z2241⟩,⟨Z3413,(R Z7252 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z706 15),(R Z5257 u127 127),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6118,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R Z2479 u64 64),Z6906,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3677,Z7395,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4214 u42 42) u106 106),(R Z7527 u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z5447 u91 91) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1860 68),Z6376,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2761 53),Z7047,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z268 78),(R (R (R Z4583 u42 42) u106 106) u126 126),(R Z7688 u94 94),(R u78 Z268 78)⟩,⟨Z1157,(R (R (R Z5671 u42 42) u106 106) u127 127),Z1157,Z1157⟩,⟨(R u103 Z2026 103),Z6606,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7185,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z5128 u42 42) u106 106),Z7824,(R u4 Z551 4)⟩,⟨(R Z1335 u94 94),(R Z5855 u126 126),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2319,Z6790,Z2319,Z2319⟩,⟨Z3493,Z7279,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z5297 u112 112) u127 127),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6170,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2605,Z6926,Z2605,Z2605⟩,⟨Z3761,(R Z7424 u94 94),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4292,Z7576,(R u4 Z144 4)⟩,⟨(R u68 Z1016 68),(R (R Z5487 u91 91) u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6440,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2865,Z7083,Z2865,Z2865⟩⟩,⟨⟨(R u4 Z346 4),(R Z4645 u127 127),Z7720,(R u4 Z346 4)⟩,⟨Z1178,(R (R (R Z5760 u42 42) u106 106) u127 127),Z1178,Z1178⟩,⟨(R u57 Z2095 57),Z6666,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7205 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z5170 u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1415 u32 32),(R Z5990 u94 94),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2350,Z6825,Z2350,Z2350⟩,⟨Z3566,Z7305,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z840 65),Z5331,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z6218,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2662,Z6950,Z2662,Z2662⟩,⟨Z3823,(R Z7447 u94 94),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4367 u91 91) u127 127),Z7603,(R u68 Z165 68)⟩,⟨Z1070,(R Z5531 u127 127),Z1070,Z1070⟩,⟨Z1961,Z6498,Z1961,Z1961⟩,⟨(R u121 Z2931 121),Z7115,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4706 u127 127),(R Z7746 u94 94),(R u1 Z389 1)⟩,⟨Z1209,(R (R (R Z5781 u42 42) u106 106) u126 126),Z1209,Z1209⟩,⟨Z2217,Z6719,Z2217,Z2217⟩,⟨Z3331,Z7232,Z3331,Z3331⟩⟩,⟨⟨(R Z651 u79 79),(R Z5210 u91 91),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1470,Z6046,Z1470,Z1470⟩,⟨(R u15 Z2420 15),Z6874,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3602,(R Z7356 u94 94),Z3602,Z3602⟩⟩,⟨⟨Z895,(R (R Z5376 u42 42) u106 106),Z895,Z895⟩,⟨(R Z1764 u106 106),Z6272,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2715 u120 120),(R Z6982 u94 94),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3877,Z7468,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4167,Z7507,(R u65 Z25 65)⟩,⟨Z944,(R (R Z5413 u120 120) u126 126),Z944,Z944⟩,⟨(R u4 Z1831 4),Z6332,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2749 117),Z7018,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4560 u42 42) u106 106),Z7661,(R u65 Z218 65)⟩,⟨(R Z1126 u94 94),(R Z5575 u126 126),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u103 Z2010 103),(R Z6560 u94 94),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7167,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u78 Z472 78),(R (R (R Z5092 u42 42) u91 91) u106 106),Z7791,(R u78 Z472 78)⟩,⟨Z1299,(R (R Z5822 u112 112) u127 127),Z1299,Z1299⟩,⟨(R Z2264 u42 42),Z6767,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3420,Z7259,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z5271 u42 42) u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1566,(R Z6130 u94 94),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6910,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3726,Z7402,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4248 u126 126),Z7535,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z987 4),(R (R (R Z5465 u42 42) u91 91) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1865,Z6390,Z1865,Z1865⟩,⟨(R u117 Z2789 117),Z7059,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z281,(R (R (R Z4587 u42 42) u106 106) u127 127),(R Z7695 u94 94),Z281⟩,⟨Z1162,(R (R Z5689 u112 112) u120 120),Z1162,Z1162⟩,⟨Z2030,Z6622,Z2030,Z2030⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7191,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u4 Z560 4),(R Z5136 u126 126),Z7835,(R u4 Z560 4)⟩,⟨(R Z1339 u94 94),(R (R Z5865 u120 120) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2325,Z6800,Z2325,Z2325⟩,⟨Z3500,Z7287,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z728 15),(R Z5306 u127 127),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u96 Z1649 96),Z6182,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2609,Z6930,Z2609,Z2609⟩,⟨Z3776,Z7429,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4309 u127 127),Z7584,(R u4 Z152 4)⟩,⟨(R u53 Z1032 53),(R Z5494 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1935,Z6458,Z1935,Z1935⟩,⟨(R Z2881 u64 64),Z7089,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4651 u112 112),Z7727,(R u4 Z353 4)⟩,⟨Z1182,(R (R (R Z5764 u42 42) u106 106) u120 120),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z6680,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3179 u64 64),Z7216,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z599,(R Z5179 u120 120),Z599,Z599⟩,⟨(R (R Z1420 u32 32) u60 60),Z6004,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u78 Z2383 78),(R Z6845 u94 94),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3581,Z7329,Z3581,Z3581⟩⟩,⟨⟨(R u65 Z851 65),(R Z5339 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1734 u42 42),Z6226,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2667,(R Z6961 u94 94),Z2667,Z2667⟩,⟨Z3829,(R Z7451 u94 94),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4382 u42 42) u106 106),Z7627,(R u68 Z171 68)⟩,⟨Z1088,(R (R Z5545 u42 42) u106 106),Z1088,Z1088⟩,⟨Z1965,Z6514,Z1965,Z1965⟩,⟨(R u121 Z2935 121),Z7126,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z415 65),Z5059,(R Z7755 u94 94),(R u65 Z415 65)⟩,⟨(R u96 Z1216 96),(R (R (R (R Z5788 u42 42) u106 106) u126 126) u127 127),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2222,Z6726,Z2222,Z2222⟩,⟨Z3352,Z7236,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z5218 u91 91) u120 120),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1485,(R Z6062 u94 94),Z1485,Z1485⟩,⟨Z2456,Z6884,Z2456,Z2456⟩,⟨Z3632,Z7365,Z3632,Z3632⟩⟩,⟨⟨Z903,(R (R (R Z5381 u42 42) u106 106) u127 127),Z903,Z903⟩,⟨(R Z1788 u39 39),Z6284,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u53 Z2728 53),Z6988,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3881,Z7474,Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33865 ok33865)
