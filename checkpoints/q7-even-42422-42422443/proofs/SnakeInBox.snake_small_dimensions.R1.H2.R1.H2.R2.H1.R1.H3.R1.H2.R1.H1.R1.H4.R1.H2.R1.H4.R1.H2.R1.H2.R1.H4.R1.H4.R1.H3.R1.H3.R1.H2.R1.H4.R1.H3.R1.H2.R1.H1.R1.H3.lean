import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s31120 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17249067233) (lf 90117) (lf 90117)) (node (lf 88255274378863047984037892) (lf 981886982408585274) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153025970560958624) (lf 131953475846244) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 1859683) (lf 140754334302278) (lf 1859683) (lf 1859683))) (node (node (lf 1646725) (lf 3326247) (lf 1646725) (lf 1646725)) (node (lf 90673421238059478307651620) (lf 1080987064797626464) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249052438445024641036) (lf 8855446081551400173658) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 909355) (lf 1153040261392826382) (lf 909355) (lf 909355))) (node (node (lf 1204243) (lf 3457381) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 1116994972773449786) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 1022425976594284558) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248952557) (lf 8117360113933724549152) (lf 17248952557) (lf 17248952557))) (node (node (lf 10805797005) (lf 126454441484390) (lf 10805797005) (lf 10805797005)) (node (lf 9224227824150620029082) (lf 98967724261422) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1567305453124927564) (lf 1022439172210409508) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 13872496543863466033208) (lf 1153025970560024632) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 11745435815) (lf 963882479369502796) (lf 11745435815) (lf 11745435815)) (node (lf 13758963909) (lf 8486466146488078221370) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563847118798886) (lf 738667307118788620) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11476770955) (lf 3473723) (lf 11476770955) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 139647037456484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1958031) (lf 9372026976508780085344) (lf 1958031) (lf 1958031)) (node (lf 1663147) (lf 140748494503956) (lf 1663147) (lf 1663147))) (node (node (lf 1252013892092182534) (lf 3457393) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1098981675520925860) (lf 1080983767940464730) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8191327264458147414166) (lf 124809334456340) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 111830139851395718072385586) (lf 1153042461624074272) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88521357615255) (lf 1008900883457245228) (lf 88521357615255) (lf 88521357615255)) (node (lf 16980091061) (lf 8855419035764380090414) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 846773493613166640) (lf 16980353229) (lf 16980353229)) (node (lf 2056315) (lf 1153042463637340222) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1351813) (lf 3260687) (lf 1351813) (lf 1351813)) (node (lf 7046832169) (lf 1008923973201428566) (lf 7046832169) (lf 7046832169)) (node (lf 1646665) (lf 9298194943326812946490) (lf 1646665) (lf 1646665)) (node (lf 62129454243913) (lf 1153011673955860492) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13758472331) (lf 3293511) (lf 13758472331) (lf 13758472331)) (node (lf 8781442908838841073806) (lf 1144050653250650117) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16175079625) (lf 9372081028500401651824) (lf 16175079625) (lf 16175079625)) (node (lf 16980484301) (lf 140752387293204) (lf 16980484301) (lf 16980484301))) (node (node (lf 5972893719) (lf 3416479) (lf 5972893719) (lf 5972893719)) (node (lf 1107989974287171734) (lf 1144040759793533030) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 16711885015) (lf 140752723296278) (lf 16711885015) (lf 16711885015)) (node (lf 9224480056518695862450) (lf 8560081975002093977638) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122606218043535) (lf 1135002772535476270) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325167) (lf 1144016572014116922) (lf 17114325167) (lf 17114325167)) (node (lf 140202699612375) (lf 1022438074040942648) (lf 140202699612375) (lf 140202699612375)) (node (lf 14020088513050138345532) (lf 1153049062720471132) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 335877) (lf 3195163) (lf 335877) (lf 335877)) (node (lf 3959808043) (lf 119855693725786) (lf 3959808043) (lf 3959808043)) (node (lf 15638143177) (lf 9372062994310682837068) (lf 15638143177) (lf 15638143177)) (node (lf 136904835915977) (lf 8117243010447808053262) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1140973581) (lf 3440987) (lf 1140973581) (lf 1140973581)) (node (lf 132503030849705) (lf 1144009973467955246) (lf 132503030849705) (lf 132503030849705)) (node (lf 14564352197) (lf 1022425976460066828) (lf 14564352197) (lf 14564352197)) (node (lf 1958119) (lf 1153040261929697302) (lf 1958119) (lf 1958119))) (node (node (lf 1270046982567772170) (lf 12080889861) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12416622745) (lf 1144013272942362668) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608357357961242) (lf 846764697520144416) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8523800663) (lf 8117423173124600873008) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805829777) (lf 126455917625351) (lf 10805829777) (lf 10805829777)) (node (lf 17248542897) (lf 1135024765922148438) (lf 17248542897) (lf 17248542897)) (node (lf 1585320401457348640) (lf 1022424880303865918) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 115457101795695841518534718)))) (node (node (node (node (lf 286727) (lf 17249050865) (lf 286727) (lf 286727)) (node (lf 774711505958748292) (lf 1035930175722176517) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13356277955) (lf 1080990366486626406) (lf 13356277955) (lf 13356277955)) (node (lf 811043) (lf 140752723837016) (lf 811043) (lf 811043))) (node (node (lf 1384601) (lf 3457327) (lf 1384601) (lf 1384601)) (node (lf 95119232770189) (lf 1144037459580928096) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832738501) (lf 1144034160576069722) (lf 14832738501) (lf 14832738501)) (node (lf 1958125) (lf 1153049057485979662) (lf 1958125) (lf 1958125))) (node (node (lf 3422740499) (lf 3211625) (lf 3422740499) (lf 3422740499)) (node (lf 1466515) (lf 1008918477321011276) (lf 1466515) (lf 1466515)) (node (lf 103367511432038389123694614) (lf 1044959917650018318) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17248952497) (lf 8560118000500578123808) (lf 17248952497) (lf 17248952497))) (node (node (lf 14832328845) (lf 136350046134392) (lf 14832328845) (lf 14832328845)) (node (lf 1548349) (lf 1135006073821823022) (lf 1548349) (lf 1548349)) (node (lf 15101305051) (lf 1022413883576811558) (lf 15101305051) (lf 15101305051)) (node (lf 136905641238745) (lf 1153043562746331192) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1204363) (lf 3260681) (lf 1204363) (lf 1204363)) (node (lf 15503515811) (lf 1008918475777507404) (lf 15503515811) (lf 15503515811)) (node (lf 12027664485213765386246) (lf 9371909862027747311674) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 135805189808295) (lf 140746883760140) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 13624270987) (lf 3350935) (lf 13624270987) (lf 13624270987)) (node (lf 26941189316623) (lf 1135033558861054054) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679561) (lf 1135033558256894052) (lf 1679561) (lf 1679561)) (node (lf 8389533805) (lf 140749299908628) (lf 8389533805) (lf 8389533805))) (node (node (lf 10671562903) (lf 3473779) (lf 10671562903) (lf 10671562903)) (node (lf 12416508055) (lf 123155906330720) (lf 12416508055) (lf 12416508055)) (node (lf 9076798001593970114710) (lf 17181728788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007251) (lf 6789194542823244169252) (lf 2007251) (lf 2007251))) (node (node (lf 88521357582479) (lf 1116987274514333740) (lf 88521357582479) (lf 88521357582479)) (node (lf 12685058221) (lf 8855473078959908634670) (lf 12685058221) (lf 12685058221)) (node (lf 69825498701911) (lf 1022425978875985968) (lf 69825498701911) (lf 69825498701911)) (node (lf 1007675) (lf 8191345268403510935620) (lf 1007675) (lf 1007675)))) (node (node (node (lf 188423) (lf 3195157) (lf 188423) (lf 188423)) (node (lf 12416524455) (lf 1035945570965700694) (lf 12416524455) (lf 12416524455)) (node (lf 5973286981) (lf 8265123241897275113548) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642341) (lf 8191183108030599725068) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7527046280383705464964) (lf 3359063) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 1144052852743716988) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 1022395190134030348) (lf 6107619411) (lf 6107619411)) (node (lf 1957999) (lf 6789122477532624715798) (lf 1957999) (lf 1957999))) (node (node (lf 3825475609) (lf 3539325) (lf 3825475609) (lf 3825475609)) (node (lf 171531867463704) (lf 810743601981407276) (lf 171531867463704) (lf 171531867463704)) (node (lf 15101272265) (lf 1022413882771505178) (lf 15101272265) (lf 15101272265)) (node (lf 8389566565) (lf 1153024869840420902) (lf 8389566565) (lf 8389566565))) (node (node (lf 8191075032088930599054) (lf 112162266718284) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819226783) (lf 112162266447948) (lf 12819226783) (lf 12819226783)) (node (lf 17114587351) (lf 140754334187576) (lf 17114587351) (lf 17114587351)) (lf 9445872513900345131196))) (node (node (node (lf 335897) (lf 3244321) (lf 335897) (lf 335897)) (node (lf 11611234443) (lf 1080983766262743130) (lf 11611234443) (lf 11611234443)) (node (lf 1679563) (lf 8855446079352376918102) (lf 1679563) (lf 1679563)) (node (lf 1117024664621465800) (lf 1153009475066789902) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 3288473613) (lf 3342685) (lf 3288473613) (lf 3288473613)) (node (lf 11879686313) (lf 119858848317530) (lf 11879686313) (lf 11879686313)) (node (lf 1098999269854691524) (lf 140752723214348) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1958063) (lf 1153009475872096282) (lf 1958063) (lf 1958063))) (node (node (lf 10671579283) (lf 102265185689658) (lf 10671579283) (lf 10671579283)) (node (lf 1531963) (lf 8265060173910305767468) (lf 1531963) (lf 1531963)) (node (lf 122610379350171) (lf 1022435873407041568) (lf 122610379350171) (lf 122610379350171)) (node (lf 16712130775) (lf 1153030368069730352) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805829777) (lf 136351522422791) (lf 10805829777) (lf 10805829777)) (node (lf 17248526521) (lf 1035947773143072858) (lf 17248526521) (lf 17248526521)) (node (lf 15101321433) (lf 140754334236734) (lf 15101321433) (lf 15101321433)) (lf 141304358756543)))) (node (node (node (node (lf 548875) (lf 17248952545) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 1080966174076698682) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 1117024661063794800) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 140754334482524) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1138699) (lf 3309873) (lf 1138699) (lf 1138699)) (node (lf 130304007577765) (lf 131950321729636) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906480269) (lf 9372026973210245202010) (lf 15906480269) (lf 15906480269)) (node (lf 1941675) (lf 999881586956746772) (lf 1941675) (lf 1941675))) (node (node (lf 12013756563) (lf 3359083) (lf 12013756563) (lf 12013756563)) (node (lf 103915996995749) (lf 1008923974879150166) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610110881943) (lf 124805307432980) (lf 122610110881943) (lf 122610110881943)) (node (lf 958547) (lf 1153024869437767712) (lf 958547) (lf 958547))) (node (node (lf 14832607393) (lf 139648581017726) (lf 14832607393) (lf 14832607393)) (node (lf 12685107373) (lf 8855274920576303972398) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 1022424878693253158) (lf 14832853197) (lf 14832853197)) (node (lf 141303956054201) (lf 1153030368875036732) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1597587) (lf 3195149) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 1080976069681348684) (lf 2751782949) (lf 2751782949)) (node (lf 14430052551) (lf 9298140900131284402234) (lf 14430052551) (lf 14430052551)) (node (lf 9076843046387410583718) (lf 1153006176397639692) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1155085) (lf 3227973) (lf 1155085) (lf 1155085)) (node (lf 91277957880799342247591950) (lf 1144040757645852679) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1843401) (lf 1144050653250650212) (lf 1843401) (lf 1843401)) (node (lf 7315693645) (lf 999902477677985812) (lf 7315693645) (lf 7315693645))) (node (node (lf 118208171532435) (lf 3408249) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819161239) (lf 126454441230436) (lf 12819161239) (lf 12819161239)) (node (lf 53332287348761) (lf 1022418280549646358) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023635) (lf 6936804524210208047140) (lf 2023635) (lf 2023635))) (node (node (lf 122608365609119) (lf 98967724531758) (lf 122608365609119) (lf 122608365609119)) (node (lf 1564859) (lf 918836590645182522) (lf 1564859) (lf 1564859)) (node (lf 15101321435) (lf 1130525564072607792) (lf 15101321435) (lf 15101321435)) (node (lf 2056379) (lf 1153042464174211142) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1237127) (lf 3326229) (lf 1237127) (lf 1237127)) (node (lf 15637749925) (lf 1117010364258517078) (lf 15637749925) (lf 15637749925)) (node (lf 1646791) (lf 1008918473428697164) (lf 1646791) (lf 1646791)) (node (lf 66527500738601) (lf 8191237151226128269324) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1215997189231337478) (lf 3178841) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 11215841098488869093392) (lf 1080958479173025836) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728707) (lf 1022405085738827788) (lf 1728707) (lf 1728707)) (node (lf 8523735143) (lf 7305658333195195957270) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416393367) (lf 3441023) (lf 12416393367) (lf 12416393367)) (node (lf 1515701) (lf 918833291573428268) (lf 1515701) (lf 1515701)) (node (lf 16711884953) (lf 1022438072027676698) (lf 16711884953) (lf 16711884953)) (node (lf 2072821) (lf 1153049059096592422) (lf 2072821) (lf 2072821))) (node (node (lf 8191210140077751713934) (lf 119858848112730) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819341497) (lf 1135019268364009548) (lf 12819341497) (lf 12819341497)) (node (lf 9371954918371161194654) (lf 891816086956720188) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 2089087))) (node (node (node (lf 1106053) (lf 3227941) (lf 1106053) (lf 1106053)) (node (lf 12550758563) (lf 1135026961791287386) (lf 12550758563) (lf 12550758563)) (node (lf 1663171) (lf 1144031961552814166) (lf 1663171) (lf 1663171)) (node (lf 9150666052579047833768) (lf 1153018271159943182) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 11879456911) (lf 3375457) (lf 11879456911) (lf 11879456911)) (node (lf 16174686377) (lf 131953476223088) (lf 16174686377) (lf 16174686377)) (node (lf 134155184259268) (lf 1022405085873045518) (lf 134155184259268) (lf 134155184259268)) (node (lf 13577312605488510992432) (lf 1153025968546758682) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12550627475) (lf 117658348478550) (lf 12550627475) (lf 12550627475)) (node (lf 34638576050203) (lf 9150620983040286703660) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029609626) (lf 140754333990944) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2089207) (lf 8191345257408394657840) (lf 2089207) (lf 2089207))) (node (node (lf 1843361) (lf 138550545711111) (lf 1843361) (lf 1843361)) (node (lf 12416589985) (lf 1144034164200161370) (lf 12416589985) (lf 12416589985)) (node (lf 15101321377) (lf 1044959921273897028) (lf 15101321377) (lf 15101321377)) (lf 9445881521099197104318)))) (node (node (node (node (lf 1138821) (lf 3227907) (lf 1138821) (lf 1138821)) (node (lf 10847144904496058220550) (lf 1116994971229945914) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 11953940559313576148996) (lf 1144050656874578040) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 107598678076771388835266596) (lf 140753059471464) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 2885902347) (lf 3277113) (lf 2885902347) (lf 2885902347)) (node (lf 6936768500368374268044) (lf 138547525812324) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1827015) (lf 1135030259721994336) (lf 1827015) (lf 1827015)) (node (lf 1958059) (lf 828750296124751892) (lf 1958059) (lf 1958059))) (node (node (lf 1243006692703223812) (lf 3285391) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9002857885867424759972) (lf 1144031963700510806) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 124806918242324) (lf 118211661586583) (lf 118211661586583)) (node (lf 974899) (lf 8560181050895361425440) (lf 974899) (lf 974899))) (node (node (lf 120958896832666) (lf 837764097616855084) (lf 120958896832666) (lf 120958896832666)) (node (lf 12685107373) (lf 8855401021365870575662) (lf 12685107373) (lf 12685107373)) (node (lf 1843421) (lf 1044959919260631078) (lf 1843421) (lf 1843421)) (node (lf 9445854497302812229816) (lf 8560280145480326545468) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 172037) (lf 3326221) (lf 172037) (lf 172037)) (node (lf 3288670245) (lf 1144026464464650316) (lf 3288670245) (lf 3288670245)) (node (lf 15503777987) (lf 1135009369001066554) (lf 15503777987) (lf 15503777987)) (node (lf 66527500755045) (lf 8191075021639542636556) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9887797121270128132100) (lf 3162439) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015240155279) (lf 1144046255673950320) (lf 105015240155279) (lf 105015240155279)) (node (lf 1974417) (lf 9372026979807314968678) (lf 1974417) (lf 1974417)) (node (lf 7315497005) (lf 140750642249748) (lf 7315497005) (lf 7315497005))) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (node (lf 855785096216887446) (lf 139648580960356) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 12691900403601495359512) (lf 1022435872735952918) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056371) (lf 8191345250811324891172) (lf 2056371) (lf 2056371))) (node (node (lf 105014032031887) (lf 95666437914670) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564847) (lf 102266661797946) (lf 1564847) (lf 1564847)) (node (lf 17114603743) (lf 846777891659677752) (lf 17114603743) (lf 17114603743)) (node (lf 68726792364093) (lf 1153042465382170712) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 139271) (lf 3277079) (lf 139271) (lf 139271)) (node (lf 8560118009301034123428) (lf 1144031962022789206) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564270277) (lf 8855473095452583051340) (lf 14564270277) (lf 14564270277)) (node (lf 108807751456828358694338600) (lf 1153043559793541132) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11745222795) (lf 3293529) (lf 11745222795) (lf 11745222795)) (node (lf 97318524526761) (lf 95668115636270) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134419) (lf 1022418279878557708) (lf 14430134419) (lf 14430134419)) (node (lf 17114734831) (lf 1153022669743390742) (lf 17114734831) (lf 17114734831))) (node (node (lf 14564139161) (lf 136348368306183) (lf 14564139161) (lf 14564139161)) (node (lf 1515673) (lf 98967590043692) (lf 1515673) (lf 1515673)) (node (lf 1794139) (lf 1022407286104293408) (lf 1794139) (lf 1794139)) (node (lf 8523817079) (lf 1153022671488221232) (lf 8523817079) (lf 8523817079))) (node (node (lf 158336117121048) (lf 12080685156) (lf 158336117121048) (lf 158336117121048)) (node (lf 12819308721) (lf 117659824586838) (lf 12819308721) (lf 12819308721)) (node (lf 53332690018337) (lf 1044959920737026108) (lf 53332690018337) (lf 53332690018337)) (lf 14093884496544902529118))) (node (node (node (lf 1646727) (lf 3162407) (lf 1646727) (lf 1646727)) (node (lf 33538393350181) (lf 123154228609120) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504331) (lf 9298239994716249522262) (lf 14698504331) (lf 14698504331)) (node (lf 892971) (lf 1153025967741452302) (lf 892971) (lf 892971))) (node (node (lf 1187981) (lf 3514795) (lf 1187981) (lf 1187981)) (node (lf 3959840803) (lf 963872585442574394) (lf 3959840803) (lf 3959840803)) (node (lf 52232775720983) (lf 1022418280012775438) (lf 52232775720983) (lf 52232775720983)) (node (lf 16175194345) (lf 8560027928508030550048) (lf 16175194345) (lf 16175194345))) (node (node (lf 14698373275) (lf 119857371734106) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550600218) (lf 918833291707645998) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555817037) (lf 846766896543399972) (lf 53332555817037) (lf 53332555817037)) (node (lf 2039929) (lf 8191201146618365050936) (lf 2039929) (lf 2039929))) (node (node (lf 11476967587) (lf 918836587491065914) (lf 11476967587) (lf 11476967587)) (node (lf 855787295642878112) (lf 1117015864970772576) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 17248821465) (lf 1022438074980466758) (lf 17248821465) (lf 17248821465)) (lf 17249067261))))) (node (node (node (node (node (lf 548869) (lf 141304224751857) (lf 548869) (lf 548869)) (node (lf 10773348921001831055364) (lf 1008908580172857402) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1153024871049330848) (lf 136351522422884) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 827491) (lf 1022438076188426328) (lf 827491) (lf 827491))) (node (node (lf 1253521) (lf 3375405) (lf 1253521) (lf 1253521)) (node (lf 90673421238059478307651596) (lf 1080987064931844192) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124496039062568972) (lf 9371954915616207143002) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 811051) (lf 8191345238716696985614) (lf 811051) (lf 811051))) (node (node (lf 1543675923) (lf 3359079) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 1135009371282964538) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 1022435872199081998) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175177905) (lf 8191147090228696973344) (lf 16175177905) (lf 16175177905))) (node (node (lf 12684894363) (lf 126454441500774) (lf 12684894363) (lf 12684894363)) (node (lf 9224227824150619963546) (lf 1035926882019491886) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1567320846489067610) (lf 1044959919126413348) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 141303956299993) (lf 8191237175415384080440) (lf 141303956299993) (lf 141303956299993)))) (node (node (node (lf 1204359) (lf 3178761) (lf 1204359) (lf 1204359)) (node (lf 15503532199) (lf 981896877879017548) (lf 15503532199) (lf 15503532199)) (node (lf 918844288368394372) (lf 8855401027962940342330) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214755541699262988326) (lf 846753699786293260) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 13624254603) (lf 3506491) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488437388) (lf 1080990363332509798) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966939791) (lf 9372081019704308629600) (lf 14966939791) (lf 14966939791)) (node (lf 9224444023323630321834) (lf 140748628738068) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10256777027746147745798) (lf 3482023) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416606359) (lf 1117012564959494234) (lf 12416606359) (lf 12416606359)) (node (lf 9076798002144061571222) (lf 124809468690452) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023669) (lf 1153043561135718432) (lf 2023669) (lf 2023669))) (node (node (lf 88521357615247) (lf 94566926286892) (lf 88521357615247) (lf 88521357615247)) (node (lf 1548461) (lf 9298140893534214635566) (lf 1548461) (lf 1548461)) (node (lf 1826911) (lf 1022420481317765168) (lf 1826911) (lf 1826911)) (node (lf 1024123) (lf 1153043563148984382) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1613957) (lf 3293455) (lf 1613957) (lf 1613957)) (node (lf 7046897705) (lf 1008923973335646294) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 9371981919621785370682) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243881) (lf 8117360102938608271372) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11611021453) (lf 3342663) (lf 11611021453) (lf 11611021453)) (node (lf 8781505959783715651726) (lf 1144050653720461432) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16175079569) (lf 9372081032898448162936) (lf 16175079569) (lf 16175079569)) (node (lf 16980484269) (lf 140753058463764) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214797333) (lf 3441021) (lf 2214797333) (lf 2214797333)) (node (lf 1107989973884518550) (lf 1144046257351671920) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14564384921) (lf 140754333909014) (lf 14564384921) (lf 14564384921)) (node (lf 2007157) (lf 1153018272770555942) (lf 2007157) (lf 2007157))) (node (node (lf 122608365592727) (lf 1135002772669693998) (lf 122608365592727) (lf 122608365592727)) (node (lf 17114325151) (lf 963882482523619404) (lf 17114325151) (lf 17114325151)) (node (lf 122610245099679) (lf 1130525564609478712) (lf 122610245099679) (lf 122610245099679)) (node (lf 114852565098911132447113276) (lf 1153049062854688862) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 204817) (lf 3244315) (lf 204817) (lf 204817)) (node (lf 11745468587) (lf 119855827943514) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 981902373222563926) (lf 1663051) (lf 1663051)) (node (lf 136904835915945) (lf 1153003977508569102) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2214731791) (lf 3473755) (lf 2214731791) (lf 2214731791)) (node (lf 11879702673) (lf 102266662273082) (lf 11879702673) (lf 11879702673)) (node (lf 14832836805) (lf 1022438071088152588) (lf 14832836805) (lf 14832836805)) (node (lf 16040911023) (lf 1153042460952985622) (lf 16040911023) (lf 16040911023))) (node (node (lf 1270064574753816586) (lf 12080889989) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 16711622837) (lf 7896044227642150830124) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825608357357895706) (lf 1022420480244023328) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986798679) (lf 1153025970023153712) (lf 7986798679) (lf 7986798679))) (node (node (lf 1319071) (lf 126455917895782) (lf 1319071) (lf 1319071)) (node (lf 17248542881) (lf 1144031965176905814) (lf 17248542881) (lf 17248542881)) (node (lf 1585320401457315872) (lf 990896378270679102) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 141304358953183)))) (node (node (node (node (lf 548871) (lf 17249050849) (lf 548871) (lf 548871)) (node (lf 810740302977712260) (lf 1035930177802911802) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13624713411) (lf 1117019163505655910) (lf 13624713411) (lf 13624713411)) (node (lf 1892579) (lf 140754334449752) (lf 1892579) (lf 1892579))) (node (node (lf 1646745) (lf 3211569) (lf 1646745) (lf 1646745)) (node (lf 103915460059277) (lf 1144037459715145824) (lf 103915460059277) (lf 103915460059277)) (node (lf 15906480325) (lf 8855473103149164445786) (lf 15906480325) (lf 15906480325)) (node (lf 1941731) (lf 720658405899026452) (lf 1941731) (lf 1941731))) (node (node (lf 10403111059) (lf 3228009) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 1080976071359070284) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 140752723230734) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445818464107210014896) (lf 1153022670414479392) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14832607387) (lf 136350046150776) (lf 14832607387) (lf 14832607387)) (node (lf 68723570860077) (lf 1144013273076580398) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832853197) (lf 1022418281623388198) (lf 14832853197) (lf 14832853197)) (node (lf 136905641107641) (lf 1153049060304551992) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1335435) (lf 3293449) (lf 1335435) (lf 1335435)) (node (lf 15503581351) (lf 112159112331340) (lf 15503581351) (lf 15503581351)) (node (lf 12027736542807803314182) (lf 8265123232001670463546) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870068535266394310) (lf 5903633720499123699724) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11476885643) (lf 3547567) (lf 11476885643) (lf 11476885643)) (node (lf 34637904994319) (lf 1135033558995271782) (lf 34637904994319) (lf 34637904994319)) (node (lf 1843405) (lf 1144040757645852772) (lf 1843405) (lf 1843405)) (node (lf 7584194637) (lf 999900278654697492) (lf 7584194637) (lf 7584194637))) (node (node (lf 118208171548823) (lf 3506547) (lf 118208171548823) (lf 118208171548823)) (node (lf 16577405079) (lf 1080987066475348064) (lf 16577405079) (lf 16577405079)) (node (lf 1777753) (lf 17181925396) (lf 1777753) (lf 1777753)) (node (lf 2007219) (lf 8117360116132747804708) (lf 2007219) (lf 2007219))) (node (node (lf 122606352326807) (lf 1135001673023848492) (lf 122606352326807) (lf 122606352326807)) (node (lf 16980091053) (lf 9298194936729743179822) (lf 16980091053) (lf 16980091053)) (node (lf 69825364451415) (lf 1022435874480783408) (lf 69825364451415) (lf 69825364451415)) (node (lf 2072827) (lf 1153049061109858372) (lf 2072827) (lf 2072827)))) (node (node (node (lf 319495) (lf 3227925) (lf 319495) (lf 319495)) (node (lf 15637749927) (lf 1035945571099918422) (lf 15637749927) (lf 15637749927)) (node (lf 7047028805) (lf 981896875664425036) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227529) (lf 1153022669072302092) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1171471) (lf 3408215) (lf 1171471) (lf 1171471)) (node (lf 62125695688749) (lf 1144052852877934716) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107586579) (lf 124803965157388) (lf 6107586579) (lf 6107586579)) (node (lf 7584211047) (lf 8560009908611962896406) (lf 7584211047) (lf 7584211047))) (node (node (lf 5972959257) (lf 3359103) (lf 5972959257) (lf 5972959257)) (node (lf 1405189058262794264) (lf 7527055302971760164908) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 16711950553) (lf 846761398985261082) (lf 16711950553) (lf 16711950553)) (node (lf 16980582645) (lf 1153030367398641702) (lf 16980582645) (lf 16980582645))) (node (node (lf 8191210140627843104918) (lf 112162266251271) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325167) (lf 1035940076561678412) (lf 17114325167) (lf 17114325167)) (node (lf 14967038111) (lf 855787289937690684) (lf 14967038111) (lf 14967038111)) (lf 9445872513900345000124))) (node (node (node (lf 598041) (lf 3277089) (lf 598041) (lf 598041)) (node (lf 11745452195) (lf 1080983766396960858) (lf 11745452195) (lf 11745452195)) (node (lf 13758980291) (lf 1035945568885309526) (lf 13758980291) (lf 13758980291)) (node (lf 1117024664621465768) (lf 8191093037137563779086) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 3288604689) (lf 3162463) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833321) (lf 123157383200864) (lf 132503030833321) (lf 132503030833321)) (node (lf 120960776290500) (lf 140754333827084) (lf 120960776290500) (lf 120960776290500)) (node (lf 1974385) (lf 1153018271965249562) (lf 1974385) (lf 1974385))) (node (node (lf 10671579275) (lf 112160790323276) (lf 10671579275) (lf 10671579275)) (node (lf 34638710399003) (lf 9298077842039919706156) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610245001371) (lf 1022439171941974048) (lf 122610245001371) (lf 122610245001371)) (node (lf 2040055) (lf 8117540266714912718896) (lf 2040055) (lf 2040055))) (node (node (lf 15100813471) (lf 136351522545784) (lf 15100813471) (lf 15100813471)) (node (lf 12685025441) (lf 1080983769416859738) (lf 12685025441) (lf 12685025441)) (node (lf 141302345490649) (lf 1022425980218163268) (lf 141302345490649) (lf 141302345490649)) (lf 9445881521099734106334)))) (node (node (node (node (lf 286739) (lf 9482770506747171700960) (lf 286739) (lf 286739)) (node (lf 56628003282983) (lf 1080966174210916410) (lf 56628003282983) (lf 56628003282983)) (node (lf 55530505183301) (lf 1135039059573309552) (lf 55530505183301) (lf 55530505183301)) (node (lf 64328208785445) (lf 1044959923018727518) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1006739467) (lf 3178809) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577741) (lf 136348368306276) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 9372063002007264231514) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958115) (lf 1044917583901540372) (lf 1958115) (lf 1958115))) (node (node (lf 14161240211) (lf 3391851) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447589) (lf 117658348191830) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441649815) (lf 124805575901204) (lf 119311441649815) (lf 119311441649815)) (node (lf 958515) (lf 8117423164328507850784) (lf 958515) (lf 958515))) (node (node (lf 14832607373) (lf 139648581034110) (lf 14832607373) (lf 14832607373)) (node (lf 1548475) (lf 9150422825756193669166) (lf 1548475) (lf 1548475)) (node (lf 16980353243) (lf 1022425978204897318) (lf 16980353243) (lf 16980353243)) (node (lf 136904835801273) (lf 8117540273311982485564) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1597603) (lf 3244301) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 1117004866700378188) (lf 3288670247) (lf 3288670247)) (node (lf 15503794375) (lf 8486511182484352008250) (lf 15503794375) (lf 15503794375)) (node (lf 9076870067985174806694) (lf 7010483400919983849484) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9887652990688889487364) (lf 3260741) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 91277957943850287122169870) (lf 1144040758250029158) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1974473) (lf 1144052852273938532) (lf 1974473) (lf 1974473)) (node (lf 7315693613) (lf 140750105313300) (lf 7315693613) (lf 7315693613))) (node (node (lf 14429642899) (lf 3424633) (lf 14429642899) (lf 14429642899)) (node (lf 16577454247) (lf 131951999451236) (lf 16577454247) (lf 16577454247)) (node (lf 66526963769417) (lf 846759199962005526) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023603) (lf 8560118002699601379364) (lf 2023603) (lf 2023603))) (node (node (lf 87421577519247) (lf 918829990421299246) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325103) (lf 963872586918969402) (lf 12819325103) (lf 12819325103)) (node (lf 123710025195679) (lf 1044959919931719728) (lf 123710025195679) (lf 123710025195679)) (node (lf 2072701) (lf 1153043563685855302) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1368199) (lf 3162391) (lf 1368199) (lf 1368199)) (node (lf 12416589993) (lf 1117010364392734806) (lf 12416589993) (lf 12416589993)) (node (lf 14564270279) (lf 8486511192379956658252) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642313) (lf 1153030365653811212) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10671497359) (lf 3211609) (lf 10671497359) (lf 10671497359)) (node (lf 11216124826914795126800) (lf 1144008873956327468) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728659) (lf 1022407284762116108) (lf 1728659) (lf 1728659)) (node (lf 7449927727) (lf 1153012774138593302) (lf 7449927727) (lf 7449927727))) (node (node (lf 14563877015) (lf 3473791) (lf 14563877015) (lf 14563877015)) (node (lf 12416622745) (lf 963869287847215148) (lf 12416622745) (lf 12416622745)) (node (lf 136904298930377) (lf 1022439171539320858) (lf 136904298930377) (lf 136904298930377)) (node (lf 16980549813) (lf 8117396151526836600880) (lf 16980549813) (lf 16980549813))) (node (node (lf 1318945) (lf 119858848129114) (lf 1318945) (lf 1318945)) (node (lf 12819341489) (lf 1144026467618766924) (lf 12819341489) (lf 12819341489)) (node (lf 1843297) (lf 972880880249536572) (lf 1843297) (lf 1843297)) (lf 69826975227967))) (node (node (node (lf 1187975) (lf 3260709) (lf 1187975) (lf 1187975)) (node (lf 12550758539) (lf 1135026961925505114) (lf 12550758539) (lf 12550758539)) (node (lf 1794251) (lf 8855473100950141190230) (lf 1794251) (lf 1794251)) (node (lf 1117024664621220008) (lf 1153022669206519822) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 1187983) (lf 3408225) (lf 1187983) (lf 1187983)) (node (lf 16174686353) (lf 136351522734200) (lf 16174686353) (lf 16174686353)) (node (lf 134155184308420) (lf 1022407284896333838) (lf 134155184308420) (lf 134155184308420)) (node (lf 1657386792662171696) (lf 1153040262198132762) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14698111123) (lf 119857371365381) (lf 14698111123) (lf 14698111123)) (node (lf 32439015923739) (lf 9372026947921477763116) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224362949183415074970) (lf 1022408385884373028) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16577781975) (lf 1153042462697816112) (lf 16577781975) (lf 16577781975))) (node (node (lf 15100813465) (lf 138550545801340) (lf 15100813465) (lf 15100813465)) (node (lf 17248493745) (lf 123157382725728) (lf 17248493745) (lf 17248493745)) (node (lf 15101305049) (lf 140752723673156) (lf 15101305049) (lf 15101305049)) (lf 9408965512754617893054)))) (node (node (node (node (lf 1204357) (lf 3326211) (lf 1204357) (lf 1204357)) (node (lf 10847144907794660253702) (lf 1135009369605242938) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 11953940561512599404548) (lf 1144052855897833596) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892455) (lf 5903597691702104670220) (lf 1892455) (lf 1892455))) (node (node (lf 5033385995) (lf 3309881) (lf 5033385995) (lf 5033385995)) (node (lf 8707709976289488486564) (lf 139646433263621) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1630351) (lf 1144037459110953056) (lf 1630351) (lf 1630351)) (node (lf 1859787) (lf 1044923081459761172) (lf 1859787) (lf 1859787))) (node (node (lf 151734014066692) (lf 3375473) (lf 151734014066692) (lf 151734014066692)) (node (lf 1098981675520925874) (lf 1008926173902405722) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 122609976533143) (lf 103360737280020) (lf 122609976533143) (lf 122609976533143)) (node (lf 811091) (lf 1153030366995988512) (lf 811091) (lf 811091))) (node (node (lf 990895282853200012) (lf 918828890909671468) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 16980091067) (lf 9298122879135705120814) (lf 16980091067) (lf 16980091067)) (node (lf 16980353229) (lf 140752723427366) (lf 16980353229) (lf 16980353229)) (node (lf 9187586568371679461560) (lf 1153042463503122492) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 303109) (lf 3162383) (lf 303109) (lf 303109)) (node (lf 3825541157) (lf 1144026464598868044) (lf 3825541157) (lf 3825541157)) (node (lf 127008023044291) (lf 1144016568390025274) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273498697) (lf 8560009903114404757516) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9887797121270329483268) (lf 3211591) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105015105904783) (lf 1144046255808168048) (lf 105015105904783) (lf 105015105904783)) (node (lf 16174915785) (lf 9298276032309361573990) (lf 16174915785) (lf 16174915785)) (node (lf 16980517101) (lf 1044943972181000212) (lf 16980517101) (lf 16980517101))) (node (node (lf 1677910037) (lf 3219847) (lf 1677910037) (lf 1677910037)) (node (lf 1107989974287270054) (lf 1080990365010231398) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 12691900407449987383320) (lf 1022438071759241238) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1859795) (lf 1153043561404153892) (lf 1859795) (lf 1859795))) (node (node (lf 122606218076303) (lf 1035923580867362862) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564831) (lf 1080966177230815290) (lf 1564831) (lf 1564831)) (node (lf 15101321375) (lf 1022420481854636088) (lf 15101321375) (lf 15101321375)) (node (lf 14020088513050675347548) (lf 1153043564893814872) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 204807) (lf 3293463) (lf 204807) (lf 204807)) (node (lf 1400875) (lf 1144031962157006934) (lf 1400875) (lf 1400875)) (node (lf 15638012101) (lf 9371981929517390020684) (lf 15638012101) (lf 15638012101)) (node (lf 108807751488355205353373736) (lf 1153049057351761932) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11745353871) (lf 3342681) (lf 11745353871) (lf 11745353871)) (node (lf 11879702701) (lf 1035923582410866734) (lf 11879702701) (lf 11879702701)) (node (lf 14698569923) (lf 846753702403866636) (lf 14698569923) (lf 14698569923)) (node (lf 1974511) (lf 8191201127926667378710) (lf 1974511) (lf 1974511))) (node (node (lf 972878685320454294) (lf 139647037456389) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 2039993) (lf 1080962878159061036) (lf 2039993) (lf 2039993)) (node (lf 52233044189211) (lf 1022408385615937568) (lf 52233044189211) (lf 52233044189211)) (node (lf 8121147495) (lf 8117414165925346115632) (lf 8121147495) (lf 8121147495))) (node (node (lf 158336117121040) (lf 12080414727) (lf 158336117121040) (lf 158336117121040)) (node (lf 12819308705) (lf 1035945574119817302) (lf 12819308705) (lf 12819308705)) (node (lf 53332555800609) (lf 140750105632828) (lf 53332555800609) (lf 53332555800609)) (lf 14093884496544902529086))) (node (node (node (lf 1187973) (lf 3211559) (lf 1187973) (lf 1187973)) (node (lf 26941055082509) (lf 123154362826848) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 9372026971011221946454) (lf 1679437) (lf 1679437)) (node (lf 909411) (lf 1153029266276384782) (lf 909411) (lf 909411))) (node (node (lf 11879587985) (lf 3375461) (lf 11879587985) (lf 11879587985)) (node (lf 3959840787) (lf 102265185402938) (lf 3959840787) (lf 3959840787)) (node (lf 48934106488855) (lf 846754801915494414) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248952559) (lf 1153011675298037792) (lf 17248952559) (lf 17248952559))) (node (node (lf 102815008776331) (lf 123155906601056) (lf 102815008776331) (lf 102815008776331)) (node (lf 94905178115550791936065562) (lf 963869287981432878) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725987057755) (lf 1022420480512458788) (lf 68725987057755) (lf 68725987057755)) (node (lf 66527500640313) (lf 1153024871048380472) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013838499) (lf 918836587625283642) (lf 12013838499) (lf 12013838499)) (node (lf 1153025970829459632) (lf 1135030263480287328) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 15101272225) (lf 1022439174492110918) (lf 15101272225) (lf 15101272225)) (lf 141304358969585))))) (node (node (node (node (node (lf 90119) (lf 17249050873) (lf 90119) (lf 90119)) (node (lf 99517413499043) (lf 102263507681338) (lf 99517413499043) (lf 99517413499043)) (node (lf 1597507) (lf 138550545711204) (lf 1597507) (lf 1597507)) (node (lf 843875) (lf 1022439175700070488) (lf 843875) (lf 843875))) (node (node (lf 1384593) (lf 3457325) (lf 1384593) (lf 1384593)) (node (lf 97318390292645) (lf 1135030260326170720) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124504285601153036) (lf 1035947767908565082) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 614443) (lf 1153042460416114702) (lf 614443) (lf 614443))) (node (node (lf 1812111379) (lf 3424615) (lf 1812111379) (lf 1812111379)) (node (lf 1532083) (lf 1144016570537721914) (lf 1532083) (lf 1532083)) (node (lf 103367511432038939215151126) (lf 1022438071222370318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248952553) (lf 8560081971703559094304) (lf 17248952553) (lf 17248952553))) (node (node (lf 14832378011) (lf 131951999623280) (lf 14832378011) (lf 14832378011)) (node (lf 9224218816401005428890) (lf 1080962878293278766) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1567320846287716428) (lf 140752723410980) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 136905775456473) (lf 8191345261806441168952) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1335431) (lf 3211529) (lf 1335431) (lf 1335431)) (node (lf 11745419427) (lf 981896878013235276) (lf 11745419427) (lf 11745419427)) (node (lf 1630279) (lf 9150548933142830039098) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 882782497342128140) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403045515) (lf 3522875) (lf 10403045515) (lf 10403045515)) (node (lf 1433647) (lf 1080990363466727526) (lf 1433647) (lf 1433647)) (node (lf 14966907023) (lf 1080990361923141732) (lf 14966907023) (lf 14966907023)) (node (lf 1941613) (lf 999895880608120852) (lf 1941613) (lf 1941613))) (node (node (lf 1252047977019793414) (lf 3359091) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 12819308711) (lf 1135026963469008986) (lf 12819308711) (lf 12819308711)) (node (lf 9076770979996205891734) (lf 138003608223764) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056437) (lf 1153049058693939232) (lf 2056437) (lf 2056437))) (node (node (lf 105014166282395) (lf 1035922481221517356) (lf 105014166282395) (lf 105014166282395)) (node (lf 16980091053) (lf 9298167915131978907694) (lf 16980091053) (lf 16980091053)) (node (lf 53332690034775) (lf 1022421580829409328) (lf 53332690034775) (lf 53332690034775)) (node (lf 1040507) (lf 1153049060707205182) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1105927) (lf 3326223) (lf 1105927) (lf 1105927)) (node (lf 11342766245) (lf 117656670470230) (lf 11342766245) (lf 11342766245)) (node (lf 5973286983) (lf 9298276008120105762874) (lf 5973286983) (lf 5973286983)) (node (lf 66527500755017) (lf 8560081960708442816524) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13758505101) (lf 3375437) (lf 13758505101) (lf 13758505101)) (node (lf 8781505959783715618958) (lf 1144050653250650119) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1080987069563076752) (lf 138001326563388) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 15906480301) (lf 8559982887014198624278) (lf 15906480301) (lf 15906480301))) (node (node (lf 3825410069) (lf 3473789) (lf 3825410069) (lf 3825410069)) (node (lf 1515577) (lf 1144050655398183032) (lf 1515577) (lf 1515577)) (node (lf 136904298930391) (lf 1022405086678351898) (lf 136904298930391) (lf 136904298930391)) (node (lf 8389599349) (lf 8560118003799113007142) (lf 8389599349) (lf 8389599349))) (node (node (lf 122608365592719) (lf 102266662068282) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325103) (lf 981896881033134156) (lf 12819325103) (lf 12819325103)) (node (lf 17114587355) (lf 1044959920468590648) (lf 17114587355) (lf 17114587355)) (lf 141304224522429))) (node (node (node (lf 335889) (lf 3178785) (lf 335889) (lf 335889)) (node (lf 11611234467) (lf 1035947769988956250) (lf 11611234467) (lf 11611234467)) (node (lf 6107537483) (lf 8855419057754612645974) (lf 6107537483) (lf 6107537483)) (node (lf 136905372803273) (lf 1153006176531857422) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3288473615) (lf 3490139) (lf 3288473615) (lf 3288473615)) (node (lf 16174686383) (lf 112162266923084) (lf 16174686383) (lf 16174686383)) (node (lf 16443482329) (lf 1022439170599796748) (lf 16443482329) (lf 16443482329)) (node (lf 2089199) (lf 1153043560464629782) (lf 2089199) (lf 2089199))) (node (node (lf 1270064576834265106) (lf 12080889863) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 16711622825) (lf 9297996777246626889772) (lf 16711622825) (lf 16711622825)) (node (lf 104576584816600607743361050) (lf 1022424878290599968) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17114800375) (lf 8191237171017337569328) (lf 17114800375) (lf 17114800375))) (node (node (lf 15100813471) (lf 131953476018288) (lf 15100813471) (lf 15100813471)) (node (lf 12685090993) (lf 1008926175378800730) (lf 12685090993) (lf 12685090993)) (node (lf 1585320401323098144) (lf 999903577525436478) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 141304358953151)))) (node (node (node (node (lf 155659) (lf 17249018097) (lf 155659) (lf 155659)) (node (lf 810742502000967812) (lf 1035930175722176519) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14161600707) (lf 1135033562015170662) (lf 14161600707) (lf 14161600707)) (node (lf 1859779) (lf 1044959922884509788) (lf 1859779) (lf 1859779))) (node (node (lf 1646761) (lf 3244337) (lf 1646761) (lf 1646761)) (node (lf 103915728511141) (lf 126452763508836) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758931085) (lf 9298194960918998990938) (lf 13758931085) (lf 13758931085)) (node (lf 2056429) (lf 828744798566531092) (lf 2056429) (lf 2056429))) (node (node (lf 12013723795) (lf 3309929) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 1135019266887614540) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 140754333843470) (lf 122610110881991) (lf 122610110881991)) (node (lf 974965) (lf 8117414157129253093408) (lf 974965) (lf 974965))) (node (node (lf 12684894349) (lf 138549069389948) (lf 12684894349) (lf 12684894349)) (node (lf 173731159187500) (lf 7896044228741662457902) (lf 173731159187500) (lf 173731159187500)) (node (lf 16980353243) (lf 846767996055027750) (lf 16980353243) (lf 16980353243)) (node (lf 141303956185305) (lf 1153025970828460092) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1597579) (lf 3326217) (lf 1597579) (lf 1597579)) (node (lf 8486285992611741450374) (lf 1035940073407561804) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 981886980059775034) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394278) (lf 8559964867118130970636) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13624369291) (lf 3178821) (lf 13624369291) (lf 13624369291)) (node (lf 34637770711055) (lf 1144040757645852677) (lf 34637770711055) (lf 34637770711055)) (node (lf 1974477) (lf 1144046255204073572) (lf 1974477) (lf 1974477)) (node (lf 7584194605) (lf 140749836845076) (lf 7584194605) (lf 7584194605))) (node (node (lf 14429659287) (lf 3252619) (lf 14429659287) (lf 14429659287)) (node (lf 12819259543) (lf 1135030262003892320) (lf 12819259543) (lf 12819259543)) (node (lf 53332287348809) (lf 1022405086409916438) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056439) (lf 8560081973902582349860) (lf 2056439) (lf 2056439))) (node (node (lf 105014166282383) (lf 1135001673158066220) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 9298239972726016966702) (lf 1564735) (lf 1564735)) (node (lf 1576312652513886294) (lf 1022438073504071728) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 2089211) (lf 1153040265150922822) (lf 2089211) (lf 2089211)))) (node (node (node (lf 581639) (lf 3277077) (lf 581639) (lf 581639)) (node (lf 11879653541) (lf 1080981567239487574) (lf 11879653541) (lf 11879653541)) (node (lf 7047159881) (lf 8486484170782192386124) (lf 7047159881) (lf 7047159881)) (node (lf 62129454227497) (lf 1153024868095590412) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1215980696489771014) (lf 3424599) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 62125695688721) (lf 98967590518828) (lf 62125695688721) (lf 62125695688721)) (node (lf 1761491) (lf 1022399588180606988) (lf 1761491) (lf 1761491)) (node (lf 8523751535) (lf 1153009475603660822) (lf 8523751535) (lf 8523751535))) (node (node (lf 5973155865) (lf 3383707) (lf 5973155865) (lf 5973155865)) (node (lf 1405189058262794264) (lf 7895990184446622285868) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 15101272217) (lf 1022424877887946778) (lf 15101272217) (lf 15101272217)) (node (lf 2040053) (lf 1153040263003439142) (lf 2040053) (lf 2040053))) (node (node (lf 8191210140627843104910) (lf 117659824857174) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325151) (lf 1080976072835465292) (lf 17114325151) (lf 17114325151)) (node (lf 140202699579551) (lf 882808887701962812) (lf 140202699579551) (lf 140202699579551)) (lf 9445872513899808129212))) (node (node (node (lf 598057) (lf 3178789) (lf 598057) (lf 598057)) (node (lf 12550791339) (lf 1117012563281772634) (lf 12550791339) (lf 12550791339)) (node (lf 14698520779) (lf 1080981565830103126) (lf 14698520779) (lf 14698520779)) (node (lf 1080992019110232232) (lf 1153011674090078222) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9731956877) (lf 3318163) (lf 9731956877) (lf 9731956877)) (node (lf 11879686289) (lf 12080889956) (lf 11879686289) (lf 11879686289)) (node (lf 134155184308434) (lf 124804099375118) (lf 134155184308434) (lf 134155184308434)) (node (lf 1657386792662171752) (lf 8191183115727181119514) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12550660251) (lf 112160790339660) (lf 12550660251) (lf 12550660251)) (node (lf 33539064422427) (lf 8855401020266358947884) (lf 33539064422427) (lf 33539064422427)) (node (lf 9224371956933029675210) (lf 1044959918857977888) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17114783975) (lf 8191327243009885143088) (lf 17114783975) (lf 17114783975))) (node (node (lf 1319065) (lf 138550545711109) (lf 1319065) (lf 1319065)) (node (lf 17248526513) (lf 1117012566435889242) (lf 17248526513) (lf 17248526513)) (node (lf 123710025179297) (lf 1022435875822960708) (lf 123710025179297) (lf 123710025179297)) (lf 9445881521099734106302)))) (node (node (node (node (lf 548883) (lf 3162371) (lf 548883) (lf 548883)) (node (lf 10846892702916925472774) (lf 1116994971095728186) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 11953832472922519257092) (lf 1144046258828066928) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 107598678076773038304280644) (lf 140752723886174) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1812045835) (lf 3211577) (lf 1812045835) (lf 1812045835)) (node (lf 130303739076749) (lf 136347495727111) (lf 130303739076749) (lf 130303739076749)) (node (lf 1827019) (lf 1035951066443448416) (lf 1827019) (lf 1827019)) (node (lf 2056431) (lf 140747554865172) (lf 2056431) (lf 2056431))) (node (node (lf 945853788618670227) (lf 3441003) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 134702591025317) (lf 1035945572643422294) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415255) (lf 124805710135316) (lf 135804250415255) (lf 135804250415255)) (node (lf 974947) (lf 7305793446681575456800) (lf 974947) (lf 974947))) (node (node (lf 103364831690892) (lf 98967590314028) (lf 103364831690892) (lf 103364831690892)) (node (lf 16980091067) (lf 8043699246124900122670) (lf 16980091067) (lf 16980091067)) (node (lf 15101305037) (lf 1022438072832983078) (lf 15101305037) (lf 15101305037)) (node (lf 9445854497302812360920) (lf 1153040264479834172) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 7158066364012550996100) (lf 3260685) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 1135019265209892940) (lf 3825541159) (lf 3825541159)) (node (lf 127008023060679) (lf 9298167921729048674362) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 7231844329804901122060) (lf 1908841) (lf 1908841))) (node (node (lf 9887797105876965343236) (lf 3293509) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015240155303) (lf 1135039056419192944) (lf 105015240155303) (lf 105015240155303)) (node (lf 1974497) (lf 9150666050922397696102) (lf 1974497) (lf 1974497)) (node (lf 8389501005) (lf 140750239547412) (lf 8389501005) (lf 8389501005))) (node (node (lf 14429708439) (lf 3449251) (lf 14429708439) (lf 14429708439)) (node (lf 16577454231) (lf 136350046027876) (lf 16577454231) (lf 16577454231)) (node (lf 66526963769369) (lf 1022424877619511318) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056419) (lf 1153024869706203172) (lf 2056419) (lf 2056419))) (node (node (lf 105014032031895) (lf 963865986829303854) (lf 105014032031895) (lf 105014032031895)) (node (lf 12819325087) (lf 981886985428484154) (lf 12819325087) (lf 12819325087)) (node (lf 15101321431) (lf 140752723509296) (lf 15101321431) (lf 15101321431)) (node (lf 68727329366109) (lf 1153049061244076102) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1630343) (lf 3211543) (lf 1630343) (lf 1630343)) (node (lf 15637815465) (lf 1135024762768031830) (lf 15637815465) (lf 15637815465)) (node (lf 15638012103) (lf 9371954907919625748556) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642281) (lf 1153040261258608652) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 96217938911371) (lf 3227993) (lf 96217938911371) (lf 96217938911371)) (node (lf 11216124826914795094032) (lf 98967724736558) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698602707) (lf 1022408384273760268) (lf 14698602707) (lf 14698602707)) (node (lf 8523735087) (lf 1153018271696814102) (lf 8523735087) (lf 8523735087))) (node (node (lf 12416458905) (lf 3506559) (lf 12416458905) (lf 12416458905)) (node (lf 16711622837) (lf 981883686356729900) (lf 16711622837) (lf 16711622837)) (node (lf 136904298930329) (lf 1044959918455324698) (lf 136904298930329) (lf 136904298930329)) (node (lf 2007221) (lf 8191183127821809025072) (lf 2007221) (lf 2007221))) (node (node (lf 158331889188880) (lf 123157382996064) (lf 158331889188880) (lf 158331889188880)) (node (lf 12819341473) (lf 981902378591273046) (lf 12819341473) (lf 12819341473)) (node (lf 53332690051161) (lf 1022435875286089788) (lf 53332690051161) (lf 53332690051161)) (lf 69826975096895))) (node (node (node (lf 1253511) (lf 3309861) (lf 1253511) (lf 1253511)) (node (lf 6862972516324592599178) (lf 1144034161046044762) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663115) (lf 9298194958719975735382) (lf 1663115) (lf 1663115)) (node (lf 909421) (lf 8191201123528620867598) (lf 909421) (lf 909421))) (node (node (lf 10805715085) (lf 3473761) (lf 10805715085) (lf 10805715085)) (node (lf 8855234388183685070992) (lf 138550545989756) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1761367) (lf 1022408384407977998) (lf 1761367) (lf 1761367)) (node (lf 1657386792662138928) (lf 1153043560733065242) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 12550627467) (lf 119857371717722) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665770) (lf 9372080991117006307372) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956382669815962) (lf 1022413883442593828) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023655) (lf 1153043562209460272) (lf 2023655) (lf 2023655))) (node (node (lf 2617548835) (lf 139650057412734) (lf 2617548835) (lf 2617548835)) (node (lf 17248493729) (lf 1035951071677956192) (lf 17248493729) (lf 17248493729)) (node (lf 123709890961569) (lf 140754334285892) (lf 123709890961569) (lf 123709890961569)) (lf 141304359002361)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 10847144907794593103878) (lf 1135009369739460666) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490495683) (lf 8265060181606887161914) (lf 13490495683) (lf 13490495683)) (node (lf 57731273252903) (lf 1152999579327774732) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9597722763) (lf 3359035) (lf 9597722763) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 139646903238756) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1958111) (lf 8855473106447699329120) (lf 1958111) (lf 1958111)) (node (lf 1859755) (lf 140748226035732) (lf 1859755) (lf 1859755))) (node (node (lf 151734215417860) (lf 3408241) (lf 151734215417860) (lf 151734215417860)) (node (lf 1098979476296319140) (lf 119857371447386) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804116066455) (lf 124807723646996) (lf 135804116066455) (lf 135804116066455)) (node (lf 811059) (lf 1153040262600785952) (lf 811059) (lf 811059))) (node (node (lf 120958896783500) (lf 963864887183458348) (lf 120958896783500) (lf 120958896783500)) (node (lf 12685058221) (lf 8265123225404600696878) (lf 12685058221) (lf 12685058221)) (node (lf 1810637) (lf 140754334040102) (lf 1810637) (lf 1810637)) (node (lf 9445854497302006923448) (lf 1153043563014766652) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 565253) (lf 3211535) (lf 565253) (lf 565253)) (node (lf 7046766629) (lf 981902375437156438) (lf 7046766629) (lf 7046766629)) (node (lf 15503909063) (lf 8855473085556978401338) (lf 15503909063) (lf 15503909063)) (node (lf 57731273498665) (lf 1153009474932572172) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 9731940491) (lf 3227975) (lf 9731940491) (lf 9731940491)) (node (lf 7010555477762724118670) (lf 1135043454465704056) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16175079629) (lf 9372063008604333998182) (lf 16175079629) (lf 16175079629)) (node (lf 16175177933) (lf 140750776483860) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214797335) (lf 3375485) (lf 2214797335) (lf 2214797335)) (node (lf 1107989974287270038) (lf 1117019162029260902) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 15101272279) (lf 1022439171270885398) (lf 15101272279) (lf 15101272279)) (node (lf 1859763) (lf 1153049058962374692) (lf 1859763) (lf 1859763))) (node (node (lf 122608365592731) (lf 1080959577006932014) (lf 122608365592731) (lf 122608365592731)) (node (lf 2089151) (lf 1116994974249844794) (lf 2089151) (lf 2089151)) (node (lf 140202833862815) (lf 1022424879901212728) (lf 140202833862815) (lf 140202833862815)) (node (lf 14020088513050675347516) (lf 1153049062452035672) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 335879) (lf 3326231) (lf 335879) (lf 335879)) (node (lf 3154485291) (lf 1008926172224684122) (lf 3154485291) (lf 3154485291)) (node (lf 1777865) (lf 9372026965513663807564) (lf 1777865) (lf 1777865)) (node (lf 136905372803303) (lf 140747017977870) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 6420178585566483398790) (lf 3359067) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 132503030849709) (lf 1080959578684653614) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569875) (lf 1022420478901846028) (lf 14698569875) (lf 14698569875)) (node (lf 16175194287) (lf 1153024868766679062) (lf 16175194287) (lf 16175194287))) (node (node (lf 1269787) (lf 94568604278828) (lf 1269787) (lf 1269787)) (node (lf 16711622825) (lf 1116991675178090540) (lf 16711622825) (lf 16711622825)) (node (lf 51133398212635) (lf 1022413883174158368) (lf 51133398212635) (lf 51133398212635)) (node (lf 8121147479) (lf 8560136023695180660784) (lf 8121147479) (lf 8121147479))) (node (node (lf 1297089471455625232) (lf 12080701540) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 17248542905) (lf 1080981570393604182) (lf 17248542905) (lf 17248542905)) (node (lf 1585320401457348696) (lf 140752723607612) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14093884496544902398014))) (node (node (node (lf 1253509) (lf 3227943) (lf 1253509) (lf 1253509)) (node (lf 33538393350157) (lf 1035951068523839584) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132458639373) (lf 9298276023513268551766) (lf 51132458639373) (lf 51132458639373)) (node (lf 1007727) (lf 8117459183229922230286) (lf 1007727) (lf 1007727))) (node (node (lf 1319057) (lf 3391845) (lf 1319057) (lf 1319057)) (node (lf 1482931) (lf 1035930179480633402) (lf 1482931) (lf 1482931)) (node (lf 52232641470535) (lf 1022420479036063758) (lf 52232641470535) (lf 52232641470535)) (node (lf 16175194289) (lf 1153012774809681952) (lf 16175194289) (lf 16175194289))) (node (node (lf 120409073901723) (lf 123155906617440) (lf 120409073901723) (lf 120409073901723)) (node (lf 94905178124557991190806554) (lf 981883686490947630) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718605901) (lf 1022424878559035428) (lf 68725718605901) (lf 68725718605901)) (node (lf 13872496543863466164312) (lf 8117423177522647384120) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1351717) (lf 963872583899070522) (lf 1351717) (lf 1351717)) (node (lf 1153025970829459616) (lf 1144037462735044704) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 17248821409) (lf 1044959921408114758) (lf 17248821409) (lf 17248821409)) (lf 17249067257))))) (node (node (node (node (node (lf 155655) (lf 141304224686305) (lf 155655) (lf 155655)) (node (lf 6641602578041397330052) (lf 102263641899066) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4765294659) (lf 139650057355364) (lf 4765294659) (lf 4765294659)) (node (lf 811075) (lf 1044959922616074328) (lf 811075) (lf 811075))) (node (node (lf 1646737) (lf 3522861) (lf 1646737) (lf 1646737)) (node (lf 97318390292621) (lf 1135030260460388448) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124504285601103884) (lf 1135026961187111002) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 109412288176133264657432618) (lf 1153043559927758862) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1812127763) (lf 3457383) (lf 1812127763) (lf 1812127763)) (node (lf 1466531) (lf 981896879556739148) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215052822) (lf 1022439170734014478) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16175145137) (lf 1153018272367902752) (lf 16175145137) (lf 16175145137))) (node (node (lf 12684845197) (lf 131951999639664) (lf 12684845197) (lf 12684845197)) (node (lf 9224227823600260169882) (lf 1116991675312308270) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305051) (lf 140754334023716) (lf 15101305051) (lf 15101305051)) (node (lf 136905775325369) (lf 8560289150480558047288) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1597575) (lf 3227913) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 1008918475643289676) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630687899719) (lf 9298122885732774887482) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 999876089398591500) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11476787339) (lf 3326269) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994343) (lf 1117019160351539302) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071978770662473870) (lf 1117019159478976612) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7584194661) (lf 1044931877552914452) (lf 7584194661) (lf 7584194661))) (node (node (lf 118207768879251) (lf 3424627) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819308695) (lf 1144034162723766362) (lf 12819308695) (lf 12819308695)) (node (lf 9076798002144061472918) (lf 127558583386132) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007267) (lf 1153012775078117412) (lf 2007267) (lf 2007267))) (node (node (lf 122606352326811) (lf 1080958477495304236) (lf 122606352326811) (lf 122606352326811)) (node (lf 2072765) (lf 1135002771931299886) (lf 2072765) (lf 2072765)) (node (lf 69825498701915) (lf 1022424879364341808) (lf 69825498701915) (lf 69825498701915)) (node (lf 1007707) (lf 1153030369411907652) (lf 1007707) (lf 1007707)))) (node (node (node (lf 122887) (lf 3178773) (lf 122887) (lf 122887)) (node (lf 11879653543) (lf 117656804687958) (lf 11879653543) (lf 11879653543)) (node (lf 7047028807) (lf 9298122895628379537484) (lf 7047028807) (lf 7047028807)) (node (lf 66527500754985) (lf 1153018271025725452) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13758734477) (lf 3457357) (lf 13758734477) (lf 13758734477)) (node (lf 8781505959233624260750) (lf 1144050653854679160) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 127558583541864) (lf 1728595) (lf 1728595)) (node (lf 1135039063399170220) (lf 1153006177068728342) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 5972893717) (lf 3506557) (lf 5972893717) (lf 5972893717)) (node (lf 171527639466008) (lf 1144052854421438588) (lf 171527639466008) (lf 171527639466008)) (node (lf 136903762043033) (lf 1022407285701640218) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121131109) (lf 1153022670817132582) (lf 8121131109) (lf 8121131109))) (node (node (lf 7010483411371519295630) (lf 112162266251269) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325087) (lf 1008918478797406284) (lf 12819325087) (lf 12819325087)) (node (lf 14967070879) (lf 140752723574840) (lf 14967070879) (lf 14967070879)) (lf 9445872513900345131228))) (node (node (node (lf 598033) (lf 3211553) (lf 598033) (lf 598033)) (node (lf 12550774955) (lf 1035947770123173978) (lf 12550774955) (lf 12550774955)) (node (lf 5167996939) (lf 9298140915524447191126) (lf 5167996939) (lf 5167996939)) (node (lf 136905372803241) (lf 6051252710184853962766) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2214731789) (lf 3539291) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849681) (lf 117659825061974) (lf 132503030849681) (lf 132503030849681)) (node (lf 16443449541) (lf 1044959917515800588) (lf 16443449541) (lf 16443449541)) (node (lf 17114718383) (lf 1153049058022850582) (lf 17114718383) (lf 17114718383))) (node (node (lf 1270064576834265098) (lf 12080889991) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 16711622809) (lf 8043699245025388494892) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825607806998102042) (lf 1022425977802244128) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16712130791) (lf 1153029268558086192) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805829785) (lf 136351522529400) (lf 10805829785) (lf 10805829785)) (node (lf 12685090977) (lf 119858847842394) (lf 12685090977) (lf 12685090977)) (node (lf 123710025212121) (lf 1044959920871243838) (lf 123710025212121) (lf 123710025212121)) (lf 141304358887615)))) (node (node (node (node (lf 286731) (lf 17249018081) (lf 286731) (lf 286731)) (node (lf 810742502202318980) (lf 1035930177937129530) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8338874188302428700867) (lf 1144040761269928038) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859747) (lf 140752723869788) (lf 1859747) (lf 1859747))) (node (node (lf 7379454317793767374980) (lf 3260721) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 126452897726564) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832738445) (lf 9371981937213971415130) (lf 14832738445) (lf 14832738445)) (node (lf 1941707) (lf 846759197344448532) (lf 1941707) (lf 1941707))) (node (node (lf 14161207443) (lf 3342697) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 981902377114878038) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653084887) (lf 124804636262420) (lf 135804653084887) (lf 135804653084887)) (node (lf 958563) (lf 8191201133424225517600) (lf 958563) (lf 958563))) (node (node (lf 14832377997) (lf 138549069406332) (lf 14832377997) (lf 14832377997)) (node (lf 12685107381) (lf 8486340039101441851438) (lf 12685107381) (lf 12685107381)) (node (lf 1810651) (lf 1022421580158320678) (lf 1810651) (lf 1810651)) (node (lf 141303956185273) (lf 1153029269363392572) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1335443) (lf 3178765) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 1035940073541779532) (lf 1384489) (lf 1384489)) (node (lf 12027736550504451858438) (lf 8486484160886587736122) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 8781695141208057757862) (lf 1153003977374351372) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7453250302387237781643) (lf 3195205) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 1144040758115811430) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679505) (lf 1135043453861691492) (lf 1679505) (lf 1679505)) (node (lf 8389501029) (lf 990895278289027092) (lf 8389501029) (lf 8389501029))) (node (node (lf 10671546515) (lf 3375481) (lf 10671546515) (lf 10671546515)) (node (lf 12013854871) (lf 1144037461258649696) (lf 12013854871) (lf 12013854871)) (node (lf 66526963769431) (lf 1022413882503069718) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023651) (lf 1153018272636338212) (lf 2023651) (lf 2023651))) (node (node (lf 122606352326799) (lf 1144008872278605868) (lf 122606352326799) (lf 122606352326799)) (node (lf 69823216705583) (lf 9298276001523035996206) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025195735) (lf 1022439173015715888) (lf 123710025195735) (lf 123710025195735)) (node (lf 2056411) (lf 8191345269503022563398) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1171591) (lf 3293461) (lf 1171591) (lf 1171591)) (node (lf 12416524453) (lf 1080981567373705302) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 9371927886321861476428) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738633) (lf 1153025967607234572) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9961448974183116652550) (lf 3490135) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 62125695672337) (lf 837764099294576684) (lf 62125695672337) (lf 62125695672337)) (node (lf 1794259) (lf 1022401787203895308) (lf 1794259) (lf 1794259)) (node (lf 7584210991) (lf 1153011674626949142) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805780631) (lf 3408255) (lf 10805780631) (lf 10805780631)) (node (lf 1405189058262794264) (lf 8043564137036567134252) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 16711885001) (lf 1022425977399590938) (lf 16711885001) (lf 16711885001)) (node (lf 16712114357) (lf 1153042462026727462) (lf 16712114357) (lf 16712114357))) (node (node (lf 8191210140627843072142) (lf 119858847760389) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140200551768223) (lf 1117004869854494796) (lf 140200551768223) (lf 140200551768223)) (node (lf 17114587295) (lf 1022424880169648188) (lf 17114587295) (lf 17114587295)) (lf 9335178535360133824700))) (node (node (node (lf 79791760605869320014184452) (lf 3195173) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745452171) (lf 1117012563415990362) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 1135024762163855446) (lf 13758980235) (lf 13758980235)) (node (lf 1117020816129196200) (lf 1153012773601722382) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10805715087) (lf 3342687) (lf 10805715087) (lf 10805715087)) (node (lf 16174686381) (lf 126455918084198) (lf 16174686381) (lf 16174686381)) (node (lf 134154915823812) (lf 1022399588314824718) (lf 134154915823812) (lf 134154915823812)) (node (lf 13577312605488510992432) (lf 1153024869035114522) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14698143899) (lf 117658348462166) (lf 14698143899) (lf 14698143899)) (node (lf 34638576115739) (lf 8855473077860397006892) (lf 34638576115739) (lf 34638576115739)) (node (lf 9224371956933029675162) (lf 140752723378208) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114783959) (lf 1153040263674527792) (lf 17114783959) (lf 17114783959))) (node (node (lf 1319057) (lf 138550545784956) (lf 1319057) (lf 1319057)) (node (lf 17248526497) (lf 1135026964945403994) (lf 17248526497) (lf 17248526497)) (node (lf 17248821471) (lf 1022439174357893188) (lf 17248821471) (lf 17248821471)) (lf 9445881521099733975230)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195139) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 1116994970222804999) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 1135043457619820664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280612) (lf 140754334498910) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1812062219) (lf 3227961) (lf 1812062219) (lf 1812062219)) (node (lf 130304812884109) (lf 138547391594596) (lf 130304812884109) (lf 130304812884109)) (node (lf 1663119) (lf 1080987063388242016) (lf 1663119) (lf 1663119)) (node (lf 1958091) (lf 999883785980035092) (lf 1958091) (lf 1958091))) (node (node (lf 1243006692703223812) (lf 3457387) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 846777897163571364) (lf 1080981568917209174) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 122609976631447) (lf 124806381305876) (lf 122609976631447) (lf 122609976631447)) (node (lf 974931) (lf 8560172043696106668064) (lf 974931) (lf 974931))) (node (node (lf 120957017735308) (lf 98967589584903) (lf 120957017735308) (lf 120957017735308)) (node (lf 12685107381) (lf 8265060175009817395246) (lf 12685107381) (lf 12685107381)) (node (lf 16980386013) (lf 1022439172344627238) (lf 16980386013) (lf 16980386013)) (node (lf 9445854497302812360888) (lf 8191345264005464424508) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 106501) (lf 3293453) (lf 106501) (lf 106501)) (node (lf 7046766631) (lf 1135019265344110668) (lf 7046766631) (lf 7046766631)) (node (lf 14430036163) (lf 1035930175722520634) (lf 14430036163) (lf 14430036163)) (node (lf 62129454243941) (lf 7305631306099873546252) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81000834017446539126980612) (lf 3342661) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524477583) (lf 1135039056553410672) (lf 97318524477583) (lf 97318524477583)) (node (lf 1843345) (lf 9298240003512342544486) (lf 1843345) (lf 1843345)) (node (lf 8389500973) (lf 1044942872669356052) (lf 8389500973) (lf 8389500973))) (node (node (lf 7895918115861830975622) (lf 3473785) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16577257623) (lf 138549069316196) (lf 16577257623) (lf 16577257623)) (node (lf 12691792317210438467608) (lf 1022425977131155478) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056403) (lf 8191237164420267802660) (lf 2056403) (lf 2056403))) (node (node (lf 122606218076311) (lf 981880385338818606) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114325179) (lf 1008908583192756282) (lf 17114325179) (lf 17114325179)) (node (lf 123710025162911) (lf 140754334122032) (lf 123710025162911) (lf 123710025162911)) (node (lf 68727329366077) (lf 8191345279398627213400) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 57349) (lf 3227927) (lf 57349) (lf 57349)) (node (lf 15637881001) (lf 1135024762902249558) (lf 15637881001) (lf 15637881001)) (node (lf 1646789) (lf 1135019264605716556) (lf 1646789) (lf 1646789)) (node (lf 108807456308923179341512744) (lf 1153042460281896972) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10671480971) (lf 3277145) (lf 10671480971) (lf 10671480971)) (node (lf 11216124826914660876304) (lf 963865988372807726) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134467) (lf 1022413881831981068) (lf 14430134467) (lf 14430134467)) (node (lf 16175194343) (lf 8191183113528157863958) (lf 16175194343) (lf 16175194343))) (node (node (lf 14563942553) (lf 3539327) (lf 14563942553) (lf 14563942553)) (node (lf 1515689) (lf 1008905284121002028) (lf 1515689) (lf 1515689)) (node (lf 9150593986187843141784) (lf 140752723329050) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2023543) (lf 8560118009296671146032) (lf 2023543) (lf 2023543))) (node (node (lf 1297089471455625232) (lf 123157383012448) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 17248542909) (lf 1008923976355545174) (lf 17248542909) (lf 17248542909)) (node (lf 53332690051105) (lf 1044938474623098940) (lf 53332690051105) (lf 53332690051105)) (lf 69826438225983))) (node (node (node (lf 1384583) (lf 3326245) (lf 1384583) (lf 1384583)) (node (lf 1417261) (lf 1144034161180262490) (lf 1417261) (lf 1417261)) (node (lf 14698504387) (lf 9371981935014948159574) (lf 14698504387) (lf 14698504387)) (node (lf 893003) (lf 1153024868229808142) (lf 893003) (lf 893003))) (node (node (lf 11879456909) (lf 3490145) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 139650057617534) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 1022413881966198798) (lf 52232775721031) (lf 52232775721031)) (node (lf 1657386792527921200) (lf 1153049058291286042) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 14698111115) (lf 119857371365383) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550665754) (lf 837768498414829614) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 1022418281489170468) (lf 1810525) (lf 1810525)) (node (lf 2023639) (lf 1153049059767681072) (lf 2023639) (lf 2023639))) (node (node (lf 11208532131) (lf 139650057429118) (lf 11208532131) (lf 11208532131)) (node (lf 17248428193) (lf 1080987067951743072) (lf 17248428193) (lf 17248428193)) (node (lf 17248821469) (lf 1022435875957178438) (lf 17248821469) (lf 17248821469)) (lf 141304359002353)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 11342766243) (lf 1144016568994218042) (lf 11342766243) (lf 11342766243)) (node (lf 13758931139) (lf 8486421110491804434490) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798918) (lf 720652908340871180) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403029131) (lf 3391803) (lf 10403029131) (lf 10403029131)) (node (lf 8707709976289488486540) (lf 139646433263623) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1826959) (lf 9371981940512506298464) (lf 1826959) (lf 1826959)) (node (lf 2056363) (lf 1044925280483049492) (lf 2056363) (lf 2056363))) (node (node (lf 1237015) (lf 3441009) (lf 1237015) (lf 1237015)) (node (lf 1098981675319574692) (lf 1035947771666677850) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9076798002144061571270) (lf 124807857881108) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 679987) (lf 8191345248612301635616) (lf 679987) (lf 679987))) (node (node (lf 120958896832652) (lf 981879285692973100) (lf 120958896832652) (lf 120958896832652)) (node (lf 1548469) (lf 981880382990008366) (lf 1548469) (lf 1548469)) (node (lf 2072797) (lf 1022418282294476848) (lf 2072797) (lf 2072797)) (node (lf 9445854496202495295672) (lf 1153049060572987452) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1155205) (lf 3244303) (lf 1155205) (lf 1155205)) (node (lf 3825606697) (lf 981902375571374166) (lf 3825606697) (lf 3825606697)) (node (lf 8486466154191170060422) (lf 9150620990736868098106) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642343) (lf 8191093036038052151308) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11610988683) (lf 3260743) (lf 11610988683) (lf 11610988683)) (node (lf 8781505959783715651750) (lf 1135043454599921784) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174915729) (lf 9372081023002843512934) (lf 16174915729) (lf 16174915729)) (node (lf 16175177901) (lf 999920069864292372) (lf 16175177901) (lf 16175177901))) (node (node (lf 3825410071) (lf 3391869) (lf 3825410071) (lf 3825410071)) (node (lf 1107986675349635222) (lf 1135033560538775654) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14564384969) (lf 1044959918186889238) (lf 14564384969) (lf 14564384969)) (node (lf 1728691) (lf 6789194543922755797030) (lf 1728691) (lf 1728691))) (node (node (lf 105014031999119) (lf 1116988373152940039) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819226783) (lf 1135009372759359546) (lf 12819226783) (lf 12819226783)) (node (lf 14967070935) (lf 1022435875017654328) (lf 14967070935) (lf 14967070935)) (node (lf 14020088513050675216444) (lf 1153043565162250332) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 598023) (lf 3162395) (lf 598023) (lf 598023)) (node (lf 3959791659) (lf 1008926172358901850) (lf 3959791659) (lf 3959791659)) (node (lf 1908937) (lf 9298276018015710412876) (lf 1908937) (lf 1908937)) (node (lf 132506789404873) (lf 5903633721598635327502) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1187857) (lf 3391835) (lf 1187857) (lf 1187857)) (node (lf 11879702697) (lf 1135002774213197870) (lf 11879702697) (lf 11879702697)) (node (lf 14832836819) (lf 1022424876948422668) (lf 14832836819) (lf 14832836819)) (node (lf 17114718439) (lf 1153030366324899862) (lf 17114718439) (lf 17114718439))) (node (node (lf 50031738707979) (lf 95668115922990) (lf 50031738707979) (lf 50031738707979)) (node (lf 12416622761) (lf 1135006073687605292) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608357357961290) (lf 1022418281220735008) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8523800679) (lf 1153024870511509552) (lf 8523800679) (lf 8523800679))) (node (node (lf 1297089471455625232) (lf 126455917879398) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12819243169) (lf 1117010367412633686) (lf 12819243169) (lf 12819243169)) (node (lf 12986944728738600517664) (lf 140754334220348) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 14093884496544365527102))) (node (node (node (lf 1384581) (lf 3309863) (lf 1384581) (lf 1384581)) (node (lf 33538124849165) (lf 1035951068658057312) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124504285601153092) (lf 1008926170010091610) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 909387) (lf 1153030365788028942) (lf 909387) (lf 909387))) (node (node (lf 1450129) (lf 3424613) (lf 1450129) (lf 1450129)) (node (lf 12550840499) (lf 1080966175754420282) (lf 12550840499) (lf 12550840499)) (node (lf 47834326425623) (lf 1022424877082640398) (lf 47834326425623) (lf 47834326425623)) (node (lf 16175177961) (lf 7969786161343779700768) (lf 16175177961) (lf 16175177961))) (node (node (lf 8043618172539877081226) (lf 10604290148) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9224227824150620029098) (lf 1008905284255219758) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057741) (lf 1022425978070679588) (lf 68725987057741) (lf 68725987057741)) (node (lf 13872496543863466164280) (lf 8191210153817619808312) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10773096719422698307588) (lf 981886982274367546) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1153025970829394080) (lf 126455917625444) (lf 1153025970829394080) (lf 1153025970829394080)) (node (lf 9445746397716005191840) (lf 140752723689542) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 17249067249))))))
set_option maxRecDepth 524288 in
private def p31120 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f0282bc60b0c1e08b282acfd50fb107ce0f9835907f9414e41089110d0d239640f88e4a0a3250446f504f88f211dc01a446b88de11ac01a4cb5996a237a826c6370c41412e38b87d8a09318343078034a08f1b0460b90471805231e49188c6a08f1d243de50458dde410e49f8941123941067e7891aa07f253448d503d88ca1e9481dc94f103a237c4a58821127a15f43dd87110abd40e636690378f4a1f6a81ac777026a0cf2819d023129540c639f8528a05f1d7c1118c0aa05b24d4482491392261a1a815c393177940863f09021055d1f663d287d8a053165c813c7510f8d409646e9023929a24f2444c92311114086444892312a5407e3b5835b0f3540761a6806f1132406e48c8828a0330c243a0810f06790c86020824503ee082a18bc3170e560c8208bc143020a045c0ec90179092405649d886682cf13542b7416582ce00340b2501381ce0752030c06500c20254059501185fe0dfa807c777026d3f1e3ba8fc6a01b07dc1044f198eaa0c6a78bc247048a0a6a78acf151e32110c78b4f15888e112c78a500b8f62099c35140018022000420a5009807e0a5424880c8a00b014c124808ea00708fc1a35001801e000411d81fe9ff308e4007800104f207fc7fc82d09ff7117c3c787050ce13fe6445886f927621ba7fac00f000207fc35982029fcf0044002800100de10a441188b9927222e27f2c7ad0eca3f8e37383c10fd90d961b28367011d3f7e22f808e9fbb152c2ff4fdb899e161c3d785b11fe93f6637484a69faf253444e4fcd860e0d5c10f833a9973079c09481ce996f3ff42ee4cb5903a253a652c13503a1322e21b8034954b036c161489f8d860e9414f47d38f4a0ebc36a82610fbe3fbc1bc467d826a148a1bdcb3b19721e9444f87d3196e0dec49e8821113a23744a58ba9191619f438b8aa497531ebc2c78ba8954b40245524c598f5e16445d4437b86f61f4c65b8cb90f4a302465a8ca50d5e1eec2bb857f1ff2316265ac749194931661bd8b3b0752078c0cf47d38ea20dec1d586c31fd10dee5b787d3196e2cec1bd85931915227e2d18fd88b27164c0b787ab113d2ea60b7889f8b8e11cc2b8437b96de1f4c65b859f16de0dec61e8b3b02da1f4c65b83a70f56220e1da830507010dee65c8b3b16de1f4c65b8fcd0b4e0e9c3d5837b075a3fec65a8c090eb21d4c1df87cf17521b047eb8c5886f732e459d8b6f06f6208444187d3196e3f347ee894f103a237c44f85a71fbe3f6c17e8c089fbf1f4c65b83a7167630240f18fe302ba06627edc25f074e1e940f18fdf18121eac3a983511fb61f3a7efc7ab06d630242b1875308ca1f3c3608c589fbb169c1d387ab0f4a2a8c7fd8cb50eb21f743ec83ad0d921b545d480db18121d4c0f182fd06a21f3c18c83f90d220934163822504113f6e352831905030fe40fe82c905013f363e98cb716763f3464585791fba31627e6c5770f5605bc7f385770f561a3c3a88fda8fa70dec410893d167632e43d287d30aee15ec2bf8c8b18b21ebc0b785c708da15c23e9cc090d6e1f041c4838b1f9a0bfc61e437b967632e43d2889d11ba252c7f28cb720063f643e981e318e630f412f838b200a0ebc1d68ba9200e0574804871f06f531ce3d88305076a05b41c04aa5a0063f643d28aa51fbe31cc3b087d90cfa1b2436a8c8b17521ebc23980db0aea129c26d8451087d3f7e8018fdf2002322a7efd0031fb21e942bd867d0e2e157c33f81350fbe0eb48054fd98b4e16a46458c730f5e05bc7ec47d399722cec65b838920061e947ef87170ec231cc09a87d30fbe0eb4804900b83c6072a804c15d02de322c2bd85608fa71d8463981350e321e9434086d50fa62ea41ba83c901b630f40b681d09fbf400c3d287dd0fb20eb436a8ba901b619f464587af02de11cc0e681910ae119f63d287d90cfe1f741d6857b0abe3f7c2648c3d0cfa31ca801c7a50b46171c645857b0b9631cc3b084c92005401e06d81cca00b1e941ba83790e3205743ee85a30b4e16a46458c7320031ebc7ec4fe5874e167c3d58b3b2002322c0b790051fca1f3a802c7ab0d1e171c2b850018f562cec65c900118b21b047e550038fb219fc2af50018b4e252c46e87a50af211942af85630e2e132463987dd075a3f7c61e85cb06d63e5a7ffc59f0f953ff67e788f09ff71d2c3d588050f953fe60638c589fef1ebc26a85bf1feb11cc2b64ff38f5e13542df84730ae93fc62ce819a9fdf253c7f6c941113d3fae2cf87c69fd31eac2cf87ce9fcf133c2b94fe58f561ca423985729fc71d4c3d58cb90f4a1f3c3618b6f04be0df417b835106353f863d288dd11be208440e893d129e1eec33a87d89fbf1ec43d287d9060a19fc36a85631752057413683869fbb15dc2bd8cb70f561d443608fdb874e1f3a7ebc7a50fba253c40e88df08ca1ae47eb871b0abd3f6623984d50ae93f5e3d286d504ba1f6c7eac687129e244e4a089129fa71d1435a87bc9fa31eb440083c30fe119f638f85cb0daa2ea406d86810cfa3f441be815d03c60efc0e64fd1898e172c36a8ba901b619fc33e83ad0fae04d43bb852303a214f40ae8c9d0af6158a7e7c94d12953f3635b87bb0e861d146048cb506c60c6a7e5c7510f9d3f262b9873f070913762b984db09ba00d27e3c60b0dc608ac3194fc58ee21fca335c58d0ad919a6334808d0cd5) (ReplayFast.packedGroup 6 0x15042718df520e216a42d38c62a0e300f470b849f09323434700804708864072625c7af0a96312c2bd8c7f897240ba625ca6318fe12fc2bf8c4aa09b1c94396835b208f15443cc503f8e5a1c941ad87990aa21eb4392872d06b61e5c3338665207b12e47f54a6394c62984047502f94f229ec0475029940e28144a548299052046448c884ca03701bc80d88d690e324b44384feb953a2a840474de981e6023a62bc7a10f5a32cc3d78c870f6230e47f5872d0e4a37a43cc87970cce199432e8ca90ebe1b4454c8a97096a12b425c8c9918ae023c2d3857908ca151c3f08c6f129e41448534de987a21eb465987b118723fac6f4502782b2023a7f5c3ad075e2cdc5d3835b03c60b94200494b85e60bc4047492785ba1b741614911827e053428244f38f56167c7e544eb89d61ca427949078f5a1db436f87ec919b1ebc2c69026913b1eac81447df8f561d447f5437186e223dc5de47db926a2332335c4cf0cd51c0634386ed207e24421b8c371182e1c0434683a71ffd16ce36685ab0ec241522d7c0ff011d0dce45588a486e30dc41b990a518310dce1b885a30b662d743628bcf0d7e304436683730fb2252c4a6893d213e42a21b9c5b316ba1afc60886cd06e2168c3628bcf0f521a943b08bdf06e61f7c4a5903d129a2fb449e85af215215fc5fc43738ebe302c3488689124d0dc62d98b5d0d8a2f3c3d486910d12411c60c889d2152251449e8923129a241c4a5837106e62fb43ed87190ebe41c460590b5124f0eb41d78b8704560b6c15f47db8d7e30443668c030c061ea434886890fb60eb41d78b8705b6413415f43738d7e304436690a10b56169c5ef8af317f240bc86187da86e316cc5ae86bf1822411c60c86c5179e2274854893d129a23744a28923122e1b3460186030f521a9426384cf17da119434385650abe0dcc1b885ab124d22762be889d099e2fb2838c7010b662d748238c1907124244838892797be249c817c75f18161d5c3458689087a424c8178632a1271afc3458689087a18ac22f8672924f16cc5ae86bf1822411c60c86cd0f52249c3ed5091875a0ebc5c38af305b6078c1ff50718b662d7435f8c11208e306436687a90d221a243b089270fb60eb41d78af3170e036c16d82c2924f16cc5ae8c030e92180c3628bcf0f52252c4a8894d126a24f449390a90e42131c44e50478e021a3434490ab0fe13f464918906913b1a3c34685770afa15b45f645bd8b7a3f422d9caf3113a253449e838b0f521a948549047179e15fc2be8bf917da16cc858489d95e622745f685c7113a2fb40b7868f0d1a133c2ba489d95e6227460c85cf215d227612f87a90d2222741d683af170e41c406d9092a0e324441d6894b12061a443449071179e1af46018c110c06036c85082c70faa4136108822b209a302a838c6a50d221a2423286870c0a036c848489d84be0e2c44e87a906ea1c644a5905d21761f7460586d50b5641c45c34701a15a1c0460850ada15a306447b8bbd0f4a1a9485f894b129a24f486090bf1296253449e8c030c06254c4918917215a306436690b717da23dc5de87a50d4a1194343825f16ba1b0c60b857d215142fe8568c19217e168c85b8bed0b562f7c2d38bf915e6430c82e8c0b087a04d42fc8520a18723dc5de83ad075e2e1c09a80db03d6073a85fd0ad18321b3447b8bbd0f4a1a4434490bf0fb21f7c84e87570ec20eb41d78c0b17be2e1c579822b026a0afc1f98340a17f42b460c88f7177a1e94352894b129a24f485f90c1979e1b14360904716ba0e2c60b50bf92a6248c48b90ad18321b3485b8bed11ee2ef43d286a508ca40f460b86c318062d74301825f0d0d428647b8bbd0f4a1f643ef909d075e302c8508b86a17b10f431550bb9296227485cc7a50fb61c641ba50b7899e1a3c34690b70b8e2bca85bc58f0ad942d63d4868f0d1a15b42ba857702ba42a41bb8fd7127942ce37782c9057d42c6347868d0aee05bc2b850af8d1a1a241e68fc4a15b42ac852868d0d123f12855c3c315e542a63d486a50f761d2460150a7899216942af50a58b9e2bca851c94111e542863b09070a13f15fc2be8bf90b622fb284ec75f0da21f6284dc69b0e7615ca825c8df2095426620f8034a12f1ba435150958d7620243e450938d921b44848c2c70456302a827c45b011d3f2623684cf0b1615ca139c7b104e60e147e4830b061a413a42fc93910bd423e43584dda03601ba139c7b10d4209c413984dca11b21a444bc92d112d226e476889aa117132428250898a7a17fa843c6cd1041421636687d8a107245c34350818db21faa83fc6bf08e6418a40ec81d127d41f61829034a0771e9c23286b520750e0e3d8826d07660e0a410c7a711be2084825507b8e561cfc27650778d8a41da83cc267073241de063829e904323743ec88210e1a24f43dd5075929a2372825c7a70ac6158433f904aa0e71e943ef507197be41be21e8fc69fff1d447ff48f7a0d62bca46fc7a31296253c410881d127a237c837481f903e23da837c5630ac219dc38887baa0db1d44276506b82da0e4c4415069868a0b241fc48838f62220a82cc6b720b21f62833c4d109a600d2832c1350395149e3bb81350685148629387310a41418e36d86a2a0c311d42388034a0bf1e943dd903320bb1e943af86d10fb5416e30586e1087a1dcc3195059a066)) (q (ReplayFast.packedGroup 6 0x23b4486489191da224243fc8ed10fd21d64768874902f24ec40b48af927622ba430c93b10c1205649c881491d724e44754879927221e2390c92b0e4120b6494872090572494390406f905a01ba412c82b00dd208e412806e9037208c03740179036005a40cc819002d205e40b8016914b229445589570fc10dd63d4837486fb1ea41be43778f520dda3ddc7a30f751f0e3d187c28f831e8c3e04fd38f463f4a3f0c7a50fc1158e3d385628acf1e9c2b3455f8f4e157a2b0c7a70ac115963d385648c2f180c30b46198c06186236cc7ad0db141e63a790c08f571b1483c46878f561a1a493c263124d42563d59094a1031eb4840500f80a2403a7e5c7ab1f953ffe3d58ffe82cf1ebc0b350118f624042806c2452019402607c90089ff7095c7fd4fe38f5a3f8a116c053045910fe02a843e8fdf1eb43f747ed8f5a1fb23f8c7ad0fe11fae3d687ea8fe71eb43f94fc58f5a3f12104c041041115c63d785708adf1ebc2b743878f620e1a2bac7af0ae915b63d7856c8ae71ebc2b9466b8f5e19aa3e5c7ab0f95103e306840e8c67182c319413780a204da06ec04f01b9032601f80c88c63182c318462f8c1618ba316c60b0c5918ae305862a840f0104103420f8082083a105c04104150836020820c8847010c211437f8f620dfa1c0c7b107010e163d883848f9f1eac3e747cd8f561f323e4c7ab0f911f1e3d587c69f931ebc7e450b1808242c2864c6bf2191426e3d7909aa0af014c82b4fe58ffa3f92720c27d04f2390240ac815002d43d63b280a98e9a1e5a053c0dd014e02a435150f3887e1834206874089b31d0408a90f289af135c26c8034a1e71a7434d80af209143c60cf8199013e0322877c6d10c4143b6393872f0f2943ae02780530581245e305822b122d42f63b486db0c16197485e50478e9a411a874c75f0ec231d22dbc5b70cf9151e0968546a1cf1da43a685410f31439636a86d1175542a60168475215142fe26684ee8f3f1d3485f479d8f3a1c8c3cf50e388ea035c05750dd82a605443cc45478a8e1482868c74d099e1d02863c76b0cce0d743cb50b180ee00941054c4b8e9a312a00ec041218e0074172835b077210040f18962803b01048638687218a007486e90b121a226c44ec89c513ea1abc3a490e184c243624eec76b13b943661d790d8a147179449fd0a3127d437e0f58400a163431400e90b121bb00fc020838921b637d44e250db85de0a8a858c3ad003a42c435b89b113b2271412e8749077a27d486cc6d520471e8c81150d3828a4072867c043219d42c601f80412162265200ec07100fe007486950d78e921abc3dec7a30f7943563058916a1a71dac1828a05045a19743a687a0a1a31d9436c488592462212867c54b09d51efe3d187be922f19743b38916a17713242d58560a0471ef481190baa19b16ac3ec50c180824302858c2ef2161432e1dc835b0801432601f804105ba098c14e50c786c60e7c18b50c593de29c63a78a70a1630e8c1514a7180820bf48604a558462366250dc06f216202ea502c35b07620cea36cc6d90fd927761ad83bb067526d61ad89af8776100248bc6d70c592456267858f09e1237646e894d11e21772482c6dd05ca1c2a3d0c35b0ed61e5a343c9b5007e010450289dd0d3e1c1c14e84ad0e0e197431a86030f5e1eb43d087370e5a1ec486286b1135e29c45648a1b155226ac232825f0ebe1b443438915122e24d4491890511c6187c21284b508ca2a142bc90a714aa26342e58d878a82147a4d7c0430f5e1eb43d087370e4a1d2427884ef217e15dc2a08d87135e267c4d089a5133a11942d3875f1fc2429a6c3c03f0082361a480c9231201361e6db8d8704f633aa862ca39145a27e451a899b14461d7c368838b218612d451350c38af6169c82c50c186b60c7285fc54b09dd20ee023893910760332848c6d10c3d209e496882700dd40fe47f8935128538460a8808e856b0ad41164e0b8a1a144c0e748539272214a62bc1551c2126d65028c5709721cb4392903f0f321c1c4da8364905320a40374e0183ae36768488856936b382c6db87370e5a1a7c34a8051009e014c02a8d431a1a36741608e010a4a0aa427d89b4a16f234c424c93b109131562be8c54a16b112429d50b1a09a209246ac8d5125a42be43481dea07f12e43c986670aa240fc04750ad8afa15ec514503f80a6014481f50ab8206048a80ac1d51063405441850a9887e129a852c4c3011d428649688d4a13f2194849c939107542464968868a0e30d6c3cc504d927620c281fc7390e5a0cfa814c1571c2303ec0474df587162652502c7250e5a0d6c3cb49dd98ae1a5450289dd04a6199c3854c578e5a1c943328c4b88ba1e524eeca0518ae312c34f87b11bbe0d8c4ee8bb89b9303f40474a0598ae312c39687250f2e199c3328a0498c7074c2014a059bbe37243d88a07140a40a4631808e9b931ce434f872506362772631c0fd080527764ee8c0513b20e2c047894b16b2030c14f4c5798961ce439687b10e4a377c1b3879902ae0c6c6028bb908060e2c1778b5898971cb4392835b0f32318c62581571ae1312e63187250e5a0d6c3cb86650cce1e6462b8d71189606447084c638e4a1cb41ad87970f32315c6e4903f209a318a63fc83112762152631c1490cca199c3838db7047e03ac6258e110be631fc70887af0ef2) (ReplayFast.packedGroup 6 0x411290dc447104d486617e91e8a0631ddc09a90310a4d0d063ba86e3045618b219cc3410e660ce290bc77b0695485627084e70e81484e09d81030232484c06651e781da479a909c84b107d48460888740a41f040c08c51c78206471a906c7850ce619bc3b98557097a130c2118027209d21d60fd820a905f02cc41d882e906f01ac033806d03fe21d442788372417046400680b2a40b01ac033800f00264812191c32b06461d02904c32f0e81481e41980b2a40b02cc8de8118a407041408c5201909204628ffc875109d47f60fa8218a3ef024c8fb51fba09a20f28e3c119238e048a8fcc093019d47de06691f71079218e08381630246215c43151f7a09a02d285ccfcf1fae42e28fac73d0e5e0cfa38ec7a90e2a2484450895321711c5638a871d23e740dc8f8cfef06e947be23985c70ae9322e26b91d90a3e04c464551ed849a082a822d0450f7547ae1278208a3d31dac19d517f8af6169c8bf504f8086413a8f3c09d0191479647f877ea3c716ac8ac51e18eba14bc2d28502a3bf40fc30a47198e320dd28eec1070241476e04b80cc915322a442e51d989ae148a8ebc73f0a4540862279020a3ab23fc4a851d383ea07fa8e8c28f0411473e3a4905ea39b16742764ffd9ffa17828e5c6b70f81472681987c0a38f212442a51c58daa1f828e1c395237d47063a287bea37f0c141d88380a37b20d442648d789ba235a8ddc7590fb9235e46b85388e9f1dac3a751b98ec21f728dbc22b068546d60858136a3671c5c8d8c67f0abd44661aa9118a35f25544a391ada0e61f7433a91ab8e1a1eea8d4c7550e81253636a894ca34f0c141d8837ea34b1b843b9843d0c55468e2308672a3430d448cfc2fd1e31457636a9072a2330bf488c43978ed60e5a1c8c39122b946761ad83fca3371dc47f15199860e08b28cbc35105fa1d548cac39f0635464e1ad90e6a323098c14f518f84c60b0a8c6c0e70175462e3b883bd22e941c63b89174872f1d3483842ff872e0bfa3f8c6e50fe146263dd90330fb91fbe3fe87650fdd461e04e8034a30b1adc3dd51838ece18ca808c3b32021460616d83fea23f1ad488f474f8e9e0d8c3cc4fe19fc2412a17fc2ff070145fe46f87dca2fb18d4316501184da40428bdc8ff0f0145e606386c504c60b6c14f51778e362482847d08f03a945d637287eca2e71d1488451718d420a7a8b7c087084545b63aa84ec8ac740942b1516b883e13a28b4c4cf22c5459e37287f2a2cb020c262516388e615b28b0c3e10fe5457e4248822a2bb099c1bf515b88da16442b951598eb21d148a751578d5e1d243dd51558b421f3a8a9c773087a133429e851ea0230e3c80848cd8cd61a3c46651518766448a8a7cfe10abe19dc33f87bb20661f628a6c8f311e220747e7914b8f7619d43ec51499f9e157c33f87d8a28f14ac3be5145a0661ef28a1c1fb040d09ce0bc839304e5450607982c2a1330c0484c84f0a27f1b7c3b686330c56092c339513d899a13a220bc8bb115e105a89dc9470f7544e6085900ea26f41442af406f882a22dc03751358e8e1852899c77d11f224ba78dcf1d1e3613ec766472191ca1c82898c0a501b944be3a6854f0f3144b640e8930a257095c33651298e8e18e43bf512791222092892c237104d448e136837ea243209444882d4a0b341647e1511fa04a1f0a88ec473099e163c2b6511b848608d449a4fff874e3ffa88cc74f0635445e09188531035445617182df011d444e239866aa22315e4232890aa21f162c267856ca21b15e487b510b87821b9c3f851098afe441e35a87baa1f71b043a890faa20b1d14881c6b50afa43e4880d0250f7543fe2868556a1fb1b0487dc5a10f8d43e6264857d21ef11942af50ef8dca16e43f550db8ede172465c50d1849a083a861c2550cd9430617682e9011d42ee2328562a157209444882d6a15314bc3be50a784c20df2848c2550ce1420e3b28cb89e9b3d3430e8faca0b33e243bd8fbaa043102421f4cb98dca1faa62bc6390ef9286e0a4901c940b00dc50d45b38f4a16ca4a6c7a5204125063d19058814f013c053493b804242a249cc7a3218524d630290ee8b6f1ddc2db49338f5e4342496c049215524ae302909092531afc86d42b580a60ad2492c25318ad248e1828a0492331e9485d490b8f4e429a481c3bb1971188e302862286f31ea41bc46158c06185230fc6050c3d080601d8200840700ec10141ff807607fa20dc03d0835105e01e8416882b00f420a4419807a106205bc037016d02e601b80b8816700dc05940b5806e02d205dc0370175048e0248122824b0124092412180920482067c047019d033602380cc81a3011c06842178096085a10cc04b043108560258214843b012c10e411d8072047210dc04b0435046e01c811a823300e408c442b809a10aa216c04d085910a60268428885f013421747dd8f4a1f72310c6050c4123f64a088fc9057253441548f9929a240a464c94d119122ce48c88b290e724644394835923220d2447c919111d210648c8840917f246445f4819925a206245ec92d121522c649688b090fb24b443e4857925a215a425c92d109522ae49688bc910f22ac44348cf91f2233a490c9232105243e491892091ff24d449948ef926a23fa454c8a911dd23a645488e8916f22a445b490d9152243a46dc8a911b5230e45488c291db))) (q (q (ReplayFast.packedGroup 6 0x23409b85570ed64912414c03910514c6e203861d08554c660dc9130a62f165c98ac7510f954c4e0a991b4a6231334294530f807e03d4047530d892e1284351530b88ba17e426253098886101c2148415260f22bc45d52d98dd24b62982c10524754c0e0db91b4a603176c46a52ff82a6144409b52fd80964bee41292f991360d1a97bc105216f051c08c90b70a6d145e28b810f026d4bd62398572a5e708c40fa8202a5e313342a0874d09dd1c8609d91c6800722fc26e80030851042608381090e421592977c1d7202e04627efc0ff1fbd4bb601e844909b94bae04b80ce9c0f381c2ec8e12a5d3029482452e38d3a4b8a973c05100a647d2972c441259d4b8e15092d1053d3fa6361872707563fa2970c14502314b7e09d810302414b7630592cd97fe300c31f8c0094ab4b3452a8d82a5b703b496cc09d01b94b5e020803f05414b5607392d3812a02ca968c60f23d94b169628c0aa59f17dc80d52cd847a08dc6b952cba462208a964c827104620cc905c84924154b1e9638db304663662963c241046e3622286c4530a194b1631b8c10a587038426e48319062075a960d23910c9285e3078a16a57f37043bd8e02993b325c64a86491939325e31c863f192d4af63088d64a57704f409152b9809a012469b52b781d642aa95ac72f0e76149424c85229c133864704877b1b8d4ace30792b184a2082a957c5a509921582476c8ed10491436305860d0a1a10fa956d04d0165491e244922988ae108a175c2eb04ae1c2a904c45701f21234262501b81f248a280cd12705a1381619082be952b1cbc39e860b0c1e02240ac822d067d285e127820a93d3050c11b9236937f37ec70284fb1a792566305888381160224336462982ee05cc01a46278dca173c7e245198d9a1d6481b405d80920174731417ba03614da02fc6890d220b0a02ec04d009639fc73785190c4a189c314817b00ba1e54923879680bb01740258e6f065239cc0268e7f0a321894744888300be3a02441c04b1cde01741908e6d1a1634340268e7f0a3218a43128e89065e220a0bdc04d1cfe012c73785190c4a3a24314805d1a1a342c3958329064239cc736817b1d02220e90a89bf1cf5146602e804b1cde013473f80511a1a342c19b832f065239cc4ac85130a32439c740888302f63a224acc04b1cde013473f90211cf625643a683211cda220c74489bf8c22276a441c24b110525660268e7f204239cc0258e6f1a1a43cc2298455225e3a041908e891cf62a54736488388aa19ba0bdc74d00bf1dec4f4405d809639bc0268e7f1a1a342c3aa805d065e146202ec755009639bc0268e7f1a1a342c02f805d02a2054c9048e731d0218943bd8e8880bb017c957805d0eaa012c737804d1cfe01446868337065e0ca48798e730c4a088c744877b1d02155c18e8041096e023a02fc00700b605ec02f8e5d071f4804469417ba55e256402e8755009639bc0268e7f00a234346858331066e0cbc19490191cf243cc3a08137045608a448384d1137e00d456283af142e05ec1c7888280bf016c02f814f02a639a474092ad0a754abe02e8755009639bc0268e7f000e016c68687791cba046442888db255e013473f805b00be13d428985391d0101760268e7f08aa3a242298e81009639bc003805b00ba397408c884f11360ca490b8e72952b1dec3088a94a55f014419b832f06521e5c31290f28a33146428e8740a413022c21f840d066e4822956c04d1cfe176424c8e86a55707dc10351e189924782185c3050eea0cf2138c30b04e20dfa954c6c50541497e3a3925ea54f0ff438483f8a54b03bc89852a38e061bf435152a185de1c2a92ad255125d46a626691a8a53f1dac19e529d8ec2132494b511fa1f215f488f529b8d6e4a668a287d8a52f15ec8a752958e964252949c14f026d4a4681285648fdb1ff43f6528f8eba15ec297912d8f7644b43be528d8c3e1df4212852b0a3d4a2e2e087f291f323e449e5289928a4a1e48786eca19b1d8486650af904e42ba942c6490ef94a0e2cd8fcaa5030e548d350fd8e9a201487e527f92a223fc3be527d9f9e427293dc1eb1022100293cc5cb026a148293bc0e905a202cc826888aa4eb0c141bf5273a3aa40da938c251041d49be22d8422a4db23944a387c0a4d70bf43a052698d9a1aac37652678c6a499616486eea4c711942d95257a4ae254a47ec8fd123947968f28950a4c313342ab525f8c92185292ec8fd1261496e26784f086070c0c18d5259899e163c8b65257921e1bba92acfcf0fb1494e82087d8a4a305e47e4524f8c3a3f02926c4d522b5492e82086ec8f130dec64e401d8cce00740474785898a03cc253410d821a043c3c487850e8101ae035806d069648f408c5249855a0852923c7930f0e0ca43165245821e04343a0484591862112921c6e3057d49060a98513026d48fe08c8347247b226c427523b8886101c08c92210829085e30e8216885f187410b842f1186220291cc853024148de07380370092040c414523583be48ce433923190920472034c06d00d2019446ac8d50a6d2176461885ca45f101c20a4839882a22dc41c522d8112155a915c0ff09893ef604185569e9b3d347de5229891e1312913c12100260852912c4cf0b1e05bc2b7510f88da443a911c7230e6213b2910c8b710a1487e0ab8556a43b025c41d50458d52) (ReplayFast.packedGroup 6 0xbe440a886d03fd50fe1cd8c72a87b1b5481b543b87924f8aa1ccfcf0a3150de36686a921491a0e06d81ce8cf71a0c33d51ed8dba47b2a1ac26320ed0f3e1e794338b9e459aa18c11f0a0950be0e98196a80b5014249435385fa0d4c18d542d8dbe18aaa15c1d3032911fe463847ea85318e462d54278d361d02a12c16f0b1216c2933c6e10c55089e1139266a8471d9c31554218e561ccc3cd541f80a6015431953fd8d964ff2a0ec4650909506e0fb822ca8331b2c31f875b0c41505e2958780a6fb0254073937ca82b18fc3ad877e8b6311cc2d88570a8270f248db54118252056aa07c30900691a162b2868506f15036115833aa81723f437653e987924fa28bec889121e0abc377821122f9502610883450675501e36f876d0c59501634786a105411b9e020803f05310f2e37383cb1f89500e018817e8227044c0bf540181ee03229ffc0c7033d4ff631f86eea7f7192465d53f9921e1bca9fbc6cf0ddd4e4e0cf80f721e10f161e29392a7eb015421d8034a7e718dc65f53f182a604da921c22b248546de3ba91b6a7df18fc65553ed80a2013c0e753eb844a0af29f4c5bb200d44de86684c90b5644dc4a753e79202243c30b82790ddd4f960a88136a7c708ac3ba8341067618d41a2877ea4cf1b8c15f92670c594f8631a86eea7bf1abc3a4861689b7136c23b856c88db11b406393dd8d8a124a2b1c4650afa158c8ab53db8d4e192494353d98c924f468f28518a4af1b3435385190c92495a859c6e3068208ac31a90b285bb1b7413182dd0d7e0afc190829aa55324f434093d0a4eb099c93a51ed84c61afc35151458d8a4aa48f6829ea14b451481b44cb89824292084c4cb02110076332801c9917172c6454fd58f4a3f52980c14b26010e3e0a3838e80df110c0374003809a000a977c14325dd48fe0a2923ea41b116490650f380aa43ca90bc14d242d4efe22693bea3ef03848fb5379846e4de29c5c759271548de2eb93408e2b04f491b467b8cf61c5208bc039022d4ef622693bca7af051408e53af88ae4eba6e4c0511b914f560a29202a637112c98d42eb8d7e0baa9cdc143023148be222922ea66f05049074217846e085a995c23b03fd44a63ad9128a5c7055c99b52d9849e4caa8e9c23123a5497e353925ea4331a2c9714a9582a62a521aac355243147e607091f8a3a309348e8511b8ebe446a8bcc3a322f124d63af8934925b04ec496492b8ebe24aa15ac2470569248e3b58922a50703b496c4807900e4e6a02ec04700b9189e1e686268d1b1b0494146878d1a1a1a806c04120194f4e37480db058d3f563028fd520b9464616e91908ff71d943fd53d19fae0dd29e7c46d0b2215c28f9c3a7212919e633a867923e54f363ba8632a04f094c81353cb884600b406453c9849a081a9e3c45f278b1c1c12a8672a7871dcc318420183ea0802290c5cb0a414f06082814702314efe121814d104d4ef60a6877b0a754eee0789130a7731a6435084a6a76f0aa4049938123f6033a902d205106d4ed62eb93b383ae4bbc41dc865001a20ea8fbc47d23ed44fe89f8668a7631a2434c829aa75f010c07c848d011e009c21153ad85ae4eae447886aa70703e49c14fdf84aa3f7a056c0ad01561a8a9d4c4ad0cd14ce699c8832a74f03fc12a870705e94e962048422a74703f426253a1891a108a99ed33d03ad4e7e35a84650afa11fa6e4c14f1b911fee3fd908082e305d40b89048a73b410c379539b8d7622727ded09310a603340068120858b021c7de42bd858a1a6415e53998c0a1b2c829495792ae41ca9cbc3b906794e568b383e319710e4618283b107214e3618283b127194e4e18291228b8313542e0856ca7231cc419e538f8e560cf29c6c35b06794e2e3a29298a7131b5c315538782c6217c4235239820648e29c2c13b241d1b663ff86d8a7071234064421b918221fc10d442f81ba0a9421748ed91da1962908d325087d044e0899210a703024c9c05379855a4de29c0c0e101690a2614486a2a6ff075c90e8864a6fb20c405a537b88a6023a64bcc970f114de630e821a8dff1bfc33942a3909e226c1a7429985321a441515377809a20a29bac419115a4dce45c842890bb217421653718246216445f8428a61f055c987536f831204521c7c38f0a714db62038428a6d7115421f52c1a58207529b4c0230036115c6e453678eaa0c829b2c09501694d060a19340a6c71dbc2e49166a6c3156c58d535f84ae023a2b9c4cf0ae54d76090834d1136216a91cc13b24714d6e07091f6a6b31a3c2535357834246d29aac09301c203329a9c093242703849095351a48a04da9a7c10326954d360ea908d06994d2e08c93499092219c0ea5347820648e608c9239108d4d160ac9004865b0cb419a8740a687219c0ef534182064bba99fc1b326254cf641d88649327133c2b7499193262644047533b8a021c8299cc84b02394cde22e85fb0aad4cd641f91daa667013490d53318036008c0474019803200840474315862a0c3c3a05323836e4c8a905d04d24154ab61a6923f112a0034956532f828a400c91ed23d023920e600a800d08fa20e405a532da48a4bfa205c40b084501be026840700dd4cae187820aa653095c3375327a0424c96370862c8147050c90140a18142028c35153238a224c4a990c2ad019d4aae12292aaa63f21a40ea531d8112)) (q (ReplayFast.packedGroup 6 0x5032896c75b0d5218fc89648f98d52506447c87baa2770d44a3f51018eb24794a44502d923e40b4a0c4caf8c7e18dc6574cb98a961d343cc4c43996e522261fc453087d30f620f846c85bb0e8c16e4c338d6a15e438b870d22024432617c8051ffd30862bc8b8fa07646bc3ee88e50e2e5292089c0ad02252bf62978fb89413237c825917f20e623943868675227523b608580a502fd23861de87f08fef117c9af41d195fa23b40e88c330feb202c7ff45df88e653820e8c1d1184228242ef85a30b8e30bc888857920ea23c42ee81d118421fd447686bb0a5e1fdc61f45df8fea23b435d85df0fef200c3ef45df91da32e40e88c210fee310c2d48c3f0eba14bc504911108ca15e447088e520ea44dc3ed895511e21b5484587dd0bbe2e3c08f83ad03a61a0a3fbc7f511da1aec3fb87de8feb282447681d118421fd44799051222232e23facc3d11da1fd465cc593185d1fd650488ed03a230842d291110af223942ee8955183e310c2e787f50a5e30fa3fac7650fea32e2620c5cf2105307e2d48a0f8ec24212504c8ed183e28246218a0d8ff243ea504ca091f9e307c0e88c210b521d8484284ad1879282660f88ed03a2308449790fb21fa1fe44048c3f188630f43ac852f250a30da476cc4111da283c619857f0af6307c62c8c2e91db31045078c330c4e310c0e88c210ec216a45068a0929ea14ac297852d0a6230fca7e8c3d210a254c4a78955121e207440f915711da1782a7ec80d072d23b636686a90de61bb412080eb11d953d66208a0f1866189c62181d118421d842d494f50bb953e60a4908ea9eb45343a48c36941f283c2de8c42879b0f343f8542586b61dac3cc527982520d6419e4a0f941e12ac60f4a0f941e30dc3a481d1184247662d59102941f50946174a0b874e1a32492c7ff197121b62bd91568a4f1aec3ef421f8d7620243ef41d1877604d42e58a0b141e087c8188527086e0c2418381d0843f04d43bb85cb1416283c4368249043e40d439f83090a5210dc0e8c03501ae05ac0e8486d941e282c05581350eee172c116830726221ddc09a833d141e282c2e5843110da073c0698359011d21b63bb8135067a0554a7a40ab826a1ddc2e586e901b60f2443681cf01fa53e4112822129f6476493c8523015610c439f82c3124a0cf2a7dc15708ba023aa7cc3c90b9640c429393d3086e09bca0745b78a7a13342db54f7899a150429154f583c2023a913c85710fa489a6cecd9d25bd425e22c8043009e03c4813431f8eaa0c7a136c26d212d32964728ca4a07f4f7c81f9156a9e7040c414545988ca248290bc243242d4a762d3929ca2a716d48a952d9877251620fdc1fb25b142663959098885f08dc21752fd80764bf2a71c35f29c553c60428672a9df078c1fc448588ca15e4242525d8c72497489454ed8b3e53ae1d594e98d863f2aa73c1431051539620182ef21e146061d19180a85b1db4a1654e384a20c5a9d8c2ef276116f637285bca2c717148b147cb8c7e18e460047538ea60e843e554e181b63f6244ec80b1139537e47985dca9bb1b2c37654db818e0a62a6cc3c126c5535e1e19362a9ab05bc0e454b184c20dd2a51c773294519ae335868f1f95497692e94b0a9a740fc3dd54d181b6071a38dc71b2219401e0f183bf0b96401aa67c6ab0de551d60f1816f077e51d2a66c6cd0dd92dae3558b6aa997469458954c9893a1a8aa63cff70aad53169d581d4833705740cd54c388e615d2a60c58f132546262d3857b231152fe1658ba6a97b111c85754bb8b1e078c0b7819883ef07dc95854b9884613c2a5bc7a904be1ab449054b5a4be4a14208852b09d14a163a39284a62f202c98b54b388b213c2844c599211152c63a386b10c2d52be3a89094a31f036c1df82db0dd2463aa56c52f0bb952ae1cf8b88a9530b941df927aa94f19fc2b354a58b4e4432a51c43d0a51528635d88091209197e32f87730dae10d4315549f868a100a56dd1a515b55276060816b0335526e34f82c2a0d31b2c83450a58cf24292a4cc86503b1525e35f870aa92b19249f353f5a7ea18ca8aac6a90f751b063609154a927020c17a549180a2013c0e353b1849e4ec417541db874e51ea0ecc1d900c6076aa47c1e3039d52360b78ff2844f09ac113548b8c7e187aa44c7592109246648c8cb5996a4332a43c6cd2199521630586691c31499e3ba9266a9070d142005481875e14622b0ccb50ac151fe1dd903496d31ab43558b68a8fb172c0e5547b8d7620243e6528b85fa0d4419d45c1a5161a5c2e0547986b207b4200547787460bbc1ff54758b8e401aa39c2e5057951c6182839322a151be6ce8124a7131dd49c4546d9fee06147f9546b8b223fdaa34c699053d519e112833aa8cb1cfca0784770ae9518e35b938a8ae305bc2b8546182ee11e42ba50d98716097c35b90d8a8bf16ac588545d875e50f20bcc17928b70e4c8df4c958c923252834c63f282a41a4377446d8b2211b2a2cc26305b6490aa2bc6a712415156082923ea8a706640cf809f02fd514607d944f848e0bd2a26c3bd26c5512e3b883bd0db1170e3bb84d5026a170c291540f860e503aa24cf951f3e1dec7bd48a9915216b2a23c76f0e8115c623985c70ae151162b6818b0ae9510e020831ea5171dbc94554418da23f52652c947220d21b61e48ca485f7036c15e42f985f6) (q (ReplayFast.packedGroup 6 0x2562974c0e925f9256639e872f14260cec1dc860b0cd21c9c3cc846113ba4ba48f189590d261a6c39d860d18aa464c9b58137262600a406e84c522b647362e884a6a32b182c334873b0c1a1c9c3c684ef239a49ba65cc73d0e4e4652641c3e1067531564078cb8989f313c2bd8c54989f320c2bf8c4ea9bf327c2bd8c8ea363183c30691b0a9a7301c31b8c0ea7df534c30a439d873a08229acc3d706754ba6397873d067a47d41dc927ca51336146da827b19d149f61259056a3c7182c04380850cd9444e3059112a36318a484d513387360742889d1130c9218dc65e51138c164fbc658510d8c1e0a3487ec24d0411435622c84eca0fb00349cd4de99afe37f43088dea943f042c97446218eb61d1c31c91330c4128661cf8c1494271cbc30587270cd2092c3cc84610cd9281e8cb8c1494070ee42004a0188be47c24fecc19180e18e460749fb81ce23760a181d4919b11746f443c782da0f1c83e8305026a0e041f3947c8f8f15043ca46678992478a317c6b50e8a18fc944910689ff1994333808e80e318bc27f8a0300e2015402785970ea217e43e3868926b118be27f8a030956287427f8a0300e227ec3178a1f0bf217cc4668fbf0afa25a45d48a00919b13fc5018fdb140216ac29e89fc8c5f287436f81d10c5e284c4fd84ff140601c402a804f0a561fec2fc8a01210615f450c88038e8a44b2317c4ff096a280a27fc5d300e2015402784ff143e18bc87c85d30e9701cc03c84c489ff1d2c50e85d300e201d403c852b21aa27f42ab8a0713f6200c2d4805500a23b947d988cd09fe2804886857911b9200e2e9807300f2200c2624a078ba601e403a90d50aae27f43a58a1d00aa014c87d88030f061e3450986310d9a307c50381d112a618dc3539286a1ab1d2c50e8a0b0e96287403889fb21aa15e48898a00a1ab27ec3a58a1d00e2014429590d51402169c2ee88f311e241447e7910d213a131ca5181d0a1ab01c4889474b80e20154028874b1402435426a87770a5143563a58a0121fa287c2e9807100ea01e429589fd0aae16a488790d4a1fb01c402a804f0ff711cca93474b80e20154027874b13f61fec2d38a1f21f31b9423484a68ff71d2c4fd857b00e20154027852b08d2129c2ee86e50dc223c493e8a1e8c5f01d403c87fb0c5e155a3a5c0710a5612742d285a713fa287c317c76f099a550224ec57b11ea537a038c52b0b465514501874b143a1274500857b0c5e27ec61980710dca43f450f40718a565514501874b143a1274500862f13f6168c0298023004201c4012903b236224f483a90f913fa172428793f5143e42740e851b18af6551a47ad051103a4434388952e8c5f15ec2d184ad14261aa4aa485dd11ea23cc4879051103a1eec38891b10c5d55262bd85a30dca1b8450f81d1213a253c40e9547a2ae281a24ec74b143a55142d1807500f214ac2df85c513fa155c50f876121aa12b450986a9210a1b344a9890f093a18be2568a1300aa014c37686350c5e551c50350d5940601cc029807913f615fc26285dd21aa23c493ed27d03a143f63648cb7996e1f623a5d54500ea009c03c9549140216fc2ab90fd0e96133c2c694b8aa93551450185a30a5655244fe90fd13f615e446e9110a1fb551403c807521fa155aaa4c21f1426281c2d1852b0b92287ca8285411431315e3ad8c56aa8f18dc0e846df8dbe1db4a0f55458b7625a2a70d52529c1550e08c8013040531a640687a098cb31942d485ab1901319663485a718c9550602880550a5154fe3bb83070e8154f63b58932a6f713dc27d8ee4a67b024c99e4b4580aa4dea591cb230b4e2d12a9dc4cf0ae954e60a89302aa6f16740cf55358d6e2082a99c3a1262d30468cb8c10aa630e2c12f83af1fab1b5481146b98da2097c35c8fd4aa5f15f4883552d8e621cfca95c3bb24f154a619d81b5067d4c1e983842caa4f1b94253552588a210faa91c7130f79458e2c784cf22c5509e3d794270ae954863af87e0aa3f0efc8c0545788ea035c253541d8c06515a243c39f033112062438677090147c6305866ea06f1ad42be941ca047408c81b871323e140de81b870d204554763fc8ffeaa371aa43de55198d621d242be87c2a3df133c8f74bf9a32e2fe2a8bc2510411529e7e79075099216aca5390cca29f13242d58761229d4aa61258338a39f027c01a50a58d5e473a452c71f0e2e0ebc45290a68cf319e485292a90f7946be7e3822b094a0af289dc1cb014a073a319c75500820c72316c633235e18b240cc2fd2275016e425881900b60462a8ac3b726c5536e0fe94daa80b1b14a0254f5924253d2854c75d2151544e1c483c4a3231afc8c8528d8eb64a32950c6bf254154467b386111e5d543e0f581caaa1b1094a85c63912554f7e9ef8346a2f70d148bd53df8ca208ec9ef52f98bc203ac073828290b74be442d543b8e861caca1d5149a0ea4522846d08d068d54262da851eaa0f223c16855058eb252248ea928495b70d045cd4ad795b62b5aa77c3bf29dd49ee1d790728e330eec93d4681a0e61f743408718aa0721cc44c4b3d8c6e2cf2a80c2cd0de553fe3669072a9fb18dca6e54f5928a455a9a5c10502864d2aa04c3c328654d7e4a188ff128a3f443ad87430e561c8c31094090efd47964008fe28db30f0436c51af88aa0944339493f927e1efa8bfc72b0e46) (ReplayFast.packedGroup 6 0x351e37790432a35007634580fd0039330e31989f4997b0474026844722bd32ce1df90de9963038c0678ca3a126327e43281d4993706242784c93955a306a641cd6b1a46339438a8d3c98c331846b34c698c1a491a630cd5b0c3a35b261dcc3b1c31316e225844d1bd9313e6f586111afd30ee6cd861d1bfd2b1670c8df30c2236124acd2bd1ad905c634e873d02e10c664ac83190e4e47ca560c25714012ac630790fc8bcb357413c8d6286330c642f2825706b628022f2c3190bca0d4460d45e5863217944ac869d15820d445588dd9234e2ab2560c31912b21a74345835105de2ac450b829a95631a4c34583e507d21c2a556cb6107162f0254fcc4f19452a566688d5d04f63562328c20906260a7a327cd471a9209ec6674623a5ce1cbc39e864e86334b9c4ac872f0e7a188c54f831907de0f54327c33d0676053c328431992b2188c54f8a950c9e1cf4393831918352a7e397873d0f860f7c19d4a958c46193c97385e512b21cbc39d869d0e7a182c39381ed03de078c54a833b0ca220341f78319234e2a7c5e0838b1bb2092c337904f08c213ba54fc68b0d3a0a6c5694a958c46193c34e873d0d161c9c1f183d507620c6414d8b610e4e1cf418c8a948ca31a4c345860b0e16117c07e824b003a19ba311c65122262ab432885e50c452a6e11d823f1ae91f0e305860f1535188e4ac872f0e7a182c307839f15620cec3118bfd10222a7a311c73d0e5e2ac419d8211073e301c3a4860b181e1adc1c489590f862e2c1728401101a435c3118c188f870e7c1c98bc104be182c60786b707124b9c4ac86d30f852ac61cf83931782097c3058c0f0d6e0e24973895907722e2c3698ab117fa1f0e3e184ad17a51f0e603874913ea1e8c300857f0f862514490846517e2163c8d84ab1896a2562556c65107460e7c5b04623928a250c3ad89011fa223fc3be877f0c2a188c8548533029a4f7c203937311252a7e2008a9b85e20b9411646518c9e256439e8727063219441778b610e7a1cbc4ac865105ca0bc482b833b07c21a748d387270c9e1cf418c8c1b152b2f041c58ddc8ca31c9c327873d06320fe41dd8af68c9f17944ac86eb0e5e1a4c39e868b0c1e193c968820b041a0c84959822f04ee0cec6e2870b1b660f8c6b686450292223444b83468c9f1cf4393831b12b21cbc349873d0d16183c88683a92a2e40349ac870a8c8f1cbc393879b0e0a1e62322c23f01d60b5a2f2c9590e4e18d463485e484b3088412c463d8c161834289843e8c7735cc3088d908bcb330c4ac872f0e7a179431e863b08ba12e47f58a9502a64e5a31dc959096618f431a868b12b21a4c31d870b0bca32c46618cb31022326c322852f18e24ad4096903c8c8b256431a868b0d261c2c6d586450ca23faa322c60b1956191c3228a9f15362564375872f0e7a04e45568d6901d64adc890864f054a415c19d4aad8e5e1cf41f1814f067919466df860b1956191c3228a9f1536037c07e94f91ad118f631d85e5198632cc4ac86350d161a4c3858811011a32c4328863d167119464ac86350d161a4c38588111936023454e92e70c1a4dac211848925fa4afa327c3b107ae30ec1c58dd50ef636ea31dc5e519622a74661863512b21cbc39e82f105ca18ec82b8c831c11179666185e512b21cbc39e860b0c1e1c9c17882e505de082482b833b07a60c644fe463ba3ea054c973845d12951796305863b19864b9c659863512b21cbc349873b0e7a1a2c307860d0e4e1c2c4088e030a5611742f2857722ae251c40f863d0c9e18e45fc85dd0b462c8c31494268c9f182c5a0463d8e5e1cf41dd947f24f2155a31dcaaf0c722b0a2f2c73b0e4e179402184f08bcb14ac4ac92e70c9e02c432886390c7a18ec5608ac517f2324c8ab8dc11b5a251c40f91950bc91946357869b0e76182c64f901d22ae25144a388c7103e17742d1856d191e12142568c5a8c9f14ac345874925ce1a6c30590d30926318465e86390c9e19445568ab1193e40748848dc119c636b44a380e9103e53e42f24cbd8e92182c65e8ac1158a2fe431e863b221215fc4a38dc119c636b440f80e914361792869c95925ce1bac305841127e632f45608ac517f218f431d8c931b82338c6908dad01d2434a9f9c7490d5e182c31c864f0ca22ab4558901d22ae37046718d211b5a25140748145120242ac13d86189c07256431a868b0d261c2c40892e70c1a4dac0218457084612242468e030c724afc80ec60b2362537a701c60b197a2b045628bf90c7a18ec7018c938af646c46494e039b82338c7018dad029a03a480e4c61a85231829b5c73b0e4e13ba661c60b19860d444fe4cc38c6a25643938c6882e305c41c24cb392b21c9c31a8cb30c1632fc31c8c69198547d6397873d0c16183c19e82b523e94af695e8d589fd34fcc65949599fd20e9c7f4895922270e7c60d4fe99fd2256439e872722260c6c60d51138d1613ca7f4c959140e1a2c305872706b60d4450b86692226360c60d8fe916c24dac6ec87c904f20fcc6d9536b87d238624acca0712b20d6c1a891130c1619a450b83450d521a743458c07181e30643a486cb290a50541f483f3126e376414d949516c1256665c895926d63714693814529a6360c11d9527a47a0d1aa69d2d1265e36ca9b5ca071972182ca6952fd8af646c46445195829203ac80e4959a32a))))) (q (q (q (ReplayFast.packedGroup 6 0x1cec305872718d21c14334878d09d910be035811b10ae1cec3938cf1085e31a46ab84ec885f37dc6ac8df119be356c0fa860b093631846b68d67088e03cc6f68c69009e010c34d873b0e7a1c9c27685f9212e0c7424f8bf51ad615b40cb82d517d202942d2842e9be3115c6f68c691bee356439d8727152a37c42764df79ada013c021873b08ae31a40798df7049e285c047815922d937de24d8d67088e37b466880371abe37dc13b8ab1201a35746ad80e91a22051408e88491c1137de6af82430936359c223804d0c1a115c211847b1bda33446888dd5028a35740748a049be71cec39384ec80d7046c0358d6e9be31834211847b19a2010c6f8884d106a21cc05d80b901d2003c6ae932b212e357a6f8cd11009e4e146968a1f032d355e6f684571b4a355c6688d5d01d21834211847b203a34446af8145267202ea6abc60f04ee545c54a4a138c1e1834027809d142501ae42b80431afe116403580fd1aae1cbc393879706ca013c6854d579bda138c6f780430e5e1cec30792e31a16126ca35849f009e14a450f819d07d60e7c1d1820d1c2a383c9448d570ab62d52509c035106f1cec39e81a903460452035c4e31bde182c9d4901d09c637bc22c8da51bda1a7439e868b0c161c9c3bc8541204212b43368a13045e094418e829d106e127c03581a9262606741ea91e880d735046cd8dc70d3a1a2c14e873d0e4e0c740358dff251214045a9406b827e348c6728daf1b02040c03592e89b1f182c96292dc9aff215c39d872718d213b241bcced199233e467b8cf3028a4f5c07491bd106d2246119827d055249da08dc8570c1a046c4488d67089e37ca448c8570c1a115c6f6842308f622449ad8ce09123183422b84231bda31a406580430c16408424c84ab095a224402a872f0e761cf439a872709da18f426c48918e5e1cec345872703061f3c276863d0a824e544098891012633a2448cd411a52484c67442d582d235fa08dc8571bee046c3068457084611ec9ad84571bda011c0218ce7088e0b5466b80e5048222446e48ccb06ae4cbc66c48919bda33346658863827653ca421c87f1085188e2ad850110c50b566f683f719d1046e22d811b01c203946f68da519ad046e306845b084611ec34e868b0c1e046c419883f270237b46d28cd705aa033c04b8ccf03060a7c66e95171ff2334a16ac2a5055249f466a411b90960b5400680931bda046c66542d59be2363c306845b084611ec0678843107a224482680b51bda335c70187050dd60b54311823319a9380e425845b0c1644ac66c93d7199537c622d8da49b1f116c6c78da58c1637c26c7cda5054a49f44258d890556363c1ed8d8b27ae34526d2c84b05520ab47fd87071b4a380c1ed8d9e9c07212c7014ffb88b6182c89590c31b3e380e9eb8d169bef183422b8df39bda108c668847b26b537c638390c29bdf1cec306872721aa108a6f6c60d08ae4e8269cc7490d5e4fba4dfc9bf1a7213dc27c8d369a7337dc2808d389bd7053c9ab4d3580a2042c69a4de18f1a19a2417c093105d36fe229863c9a3b214ca4c485790ae34726decc9d17f1369e02791869b2304f408392c0993f214c64f4d7d8e1248aa6b4c45d0aad32763058c9c9acb1c143344d4d8c161834a924d358c1e183401f91ce99bf091c15b905690af215c66f8d4d020a36f46be923e99ff025407480b299bf337c6f08d6499bf215c6de81451ad2039c0718cdf19fe00fc027849f143e37bc69a90d3238d35a642b8dbd028a35a40ea4d7d8c1608bc121823f1be2369c383845f0cd920de01c827b0166482c4cb800f106e208a6b4c8571b7a316e433884927ad215e3058d7d1b4e36446b281431ad221a442b8df11ff637ca42bcd7d1b4e09046c88d6501d6050c701803910ae209c62d8dbe9b2336446f0c73b0e4e437a6becd911bc221246be8cdf007e027c0c08d650286046408081032092014469a4d7d9bc241346f5903d19fe024c0598277156237b46be503d9bd6378481e8d7d07e235940a1920b1bdb09fc8894deb81ce37aa6e7c2b9263136468d38d651bc241346a68d9119be373c1f88da69b9f03a489092d29b2335348d891f31b4e364408292011bc136460aa80f9007e37844378147027637b469a845d200a37246c8824f1afa06346e7827923a547ce01f81051bc221241298119028e04ec6f68d3508ba37228d8cd65234f35346f08849014546560c784f0a243183c13b827b23d635f2889c3e51b9d40f602782531bc2413430780410412474413b8cdf24164b4c09d8d4d143e34d26f0c855207a378286fc18509e137ae1f88d649b7f34d4305860d088236fc80e8df1088e37ac21f84f51259407612b8793140136fe220872f0e7a1cd430587271bda111495a8dbe9bc3364443d901d064e437c6f882371bc208540fa8d7d06a2285a6f0cde11be60a9c1f98da6a1e706cc89850df9be6182c7fd501d90aa4072869c4f50c16183427c85011bda30fc6f5503d8652407696f8d349c13012c11b88229c07012c0248d91065234d262dc44118b6111c31e8dea9bab1cf4393910d06364b426dfd0f31bd536ee13f91d29aff05ac82447c381c603ac67b46238d261a2c3e1862324fa1c2a311c6230d1624141258a008c470b94406835b077210041fd83a70c45284e397872714261e5a6b9c6390c6e30426b4c0eb03a9) (ReplayFast.packedGroup 6 0x3ac06f873b0e7a1f0c217804f013a00fc824806b023e02d49b78dac822f175c2ad85011152048a05ac0eb085e1f0c06f806b009e00fc04e9049020202d424f8dae816b175c0ec886510a64aec27a85011a9a36a2035cd171a5e34d46a481171a5e127c6d78d351a92013c01f809d2092345c022869d0d1617642eb8dab1b5a36d422e81530c7a123c4dd93311b52479c6d981931e2e3624051931b117e2132022c85700d6011405a8ded085d02d603580b5028620c40ea4651845e0904121823d0ca2367a4ddc60b137527a63058d649063219c42b8d7f016a01ac42480a309c637bc23d82c1270a37b441888571afe138c0358ce3199e33342eb932319c920c603588571bda011421780b5028620c49a149bb8e0a3782418c06b016a050c9184715a6860b0682688491b25085e07581de816b215c6bf84e31bde182c05a90210a824ea442b8d7f0c1602d481085410a7a01ac2718d210a1a348c2eb8bf91bde349c2568c9c816b347c035804510ae35fc68b80eb09c637bc23d860f1bda332c05a8d27203a34640a4821703be219c82680bb04ee09eca8b8d12842f215c6bf806b09c637b4665901d1a32052410b8ced1a42175c24f8d22842f01ac02288571afe345c07584e31bde11ec80a9380816b215c6bf8ded199601ac27180451a2e03ac6f7847b08b2010c10b8d1902b2092405a8d1501e64edc6764217888e011442b8d7f1a2e09046f68ccb006e01ac271804d01d634846f7847b02924ccc85788330bae4e04691849f19d902d6223804510ae35fc68b82411bda332c03584e3009a03ac6f7847b03a6010c0ac80b519da013c466824f1a2609ec5028197027a287c68740b590ae35fc22c81590086401468a861d1996138c0228d171bde11ec349869d0c16032c9c082a9058220cc4dd887d011e085c12781f51a25011642b8d7f08b2010c07f8da5016a349c38a8d1f008a090c11b8d19268a345238acdf710ae35fc05a8ccb09c637bc23d849b1c1d011603580b510ae35fc0228d19029237dc66580e7006e11646d28d270e2a0134a5e404580d637dc42b8d7f016a332c073803708b2138c6f78da51a4e03fc23d8043212e409c6768051008a01549c08d0f1a3e20cc09e921a816b1c5442b8d7f08b2138c6f78df71b4a01ac39e860b0e4e02d407380e319ce332424d8cdf212e338466a8dd5063a18745fa84bd0a96278a05ac0b5106201aa05ac71510ae35fc2718def1bee182c66c8c83016a338481084ad095615046de40b599b2320c634806b028627a442b8d7f08b2138c6f78da508f6010c82b9381016a0244002800d105233e491b8cfd00a218f4824810b1a9d33f667e849b19dd33e66bf8cf91a0214346834cf98936127c6fd4cd993d2215c6bf845909c637bc6fb8da508f601ac0218ce720ae4e046aa8d09009e127c50f8e13246e34fa641c04d00d6050c01c8447259631a642b8d7f1bee03fc22c8043048608f411b8c6919b24d1466a4c6990ae35fc22c84e31bde369423d806b2702463413b8ab114aa337c67949e990ae35fc22c84e31bde37dc6d2847b00d634846718e0d18d2050c0738df9009a111c4f49381016a4634682800d04ee337c4148ab114a927a642b8d7f09c637dc0358ce301ce3484418c14310621c566fb88571afe138c6f7847b00d63fe438a8ce301ce31a46fc89e9207a3542634c8571afe138c6fb8ce31bde11ec24d935b1a0927a603588571afe138c6fb871519c6039c22c8def1b4a38347fc8143007211ec22389e91a0a4e04419904d10964ccc70493850486365469d83291b8127a642b8d7f09c611646fb8da50e2a38346718ff900d6010c0278cdf143e36544f48d3a8e2b215c6bf84591bee369403581d30086175c38a804f0936337c84b8dd514aa31a424f8a1f1c2637ec2238c8298d3215c6bf84591bee369438a8cdf212e375452a849b00d6175c7fc8143093e384c6a98ce51bf6039c2238c688e2b33e438a8ffaa0af039c81ec0a3237a4d927fdc8571afe138c6fb942f00d533e603585d71ff2215c6bf84e31bde1a6c6fb847b08b21a4c6838ce5270220cc253884b0c7a4e1469e47159ff2215c6bf84591bee369407f806b008614349918ffb199234246808cef088e1c54121823719f24d1467a4ffb9ff2215c6bf84e31bde37dc23d935b247233327fcc8571afe138c6f78df708f601ac6908ccb0bae348c24f8e0fa6b633b2701c10525dd37de6f688569be3111c26e4a179092219c0ec46518d3a1a2c3078d750ca2285a6e7c0f11b9d364e83e80b49b1f046c19492b89aaf04144144d37809a347a634c10526ed0c96305832523e1284e00782148c8f095c82743258c8e19b2124c6930d3a182c3078249045a401419280ff228120de27d8536885f03ac0738cd6823701340258d9280d7215c035842f1aae046c6348df301de013c021869d0c1e11640ab8def011e20dc1f783f707ea32e483b820d1426096406e4cfd9a7e111c69b4a13813a02940ce4837809e010c34e860f0c1a068c509883721c600d2634cc6910ad278e30592dd1b1e35cc3248c088237355c217806b0236215c63485fd1a12278c6f78d050d3a1a2c307872707de0fdc1fa8cb919fa1f3c67b9077041a33cc13c8b5f16aa15ec5ab49e38086182c307860d213618a4029805519ea340430e83f51972278a6abc06b10ae)) (q (ReplayFast.packedGroup 6 0x230635786a9152122a60218914913b1aa43e045e7808620048f2910b0e461cc437885e709dd21767f2807d008602043a887f91fc6205e398876f0aae13ba40ad4d90aad1f5e02187550c661e5639f84f08de3010c31ec7230e6213c2310c3a30c0117de4fa82fd1985177e06d93b927a510fe13f8994879718d4324838786822a321b7c1f1033d007e2d18387011e0dbc1e480db0c421f5c00f85a3102e0f2c2ef8fdb221e10fc262870706810f2e2d1801f102e0b241e58a5901b60f2453a85a5151212ac25a8a3915722a7442e86ab0c7a10fc557866d27721b2c2fb93d30de22b0c108902c8c430e1c047869706de205431088308bef1dac867854b0e9a17dc3ca485d868219cc42bc599219d20c652285ab14c1205e06d86e907920b0c15e86a104565382310c387011e0dbc34b8815102e12d41c3808f06de1a5c40a88170c421dd41a0867306b63152310c5a306de0f2406d8387011e1a5c40a881703d6073c255882d003e10fca7093b90d1e4f4c108833706520cbc62a86330c4120b651085ab14451886021889d0b3213ac29589ef0e9218842d5857d149a292447c8a508c43299453686d10c41205e06d86e90792007c2d18817045610fca7093b908d20b0c17284c4902f036c1e4801f0b460f2c9e982bd0d4253841a093c514e21f0a40ac0db0792007c2d185df087e0d0411582bd0e0e3f6c88784c48faf04d4a4747d5944e169c51147c393ea27542d389d08d2f0dbc09a83c90b46036ca47463d957218dc557463ba28e13ba300c2db0dcd0dbe1b785a322390dbe2d183cb070e023c4ba836f1322169c300897a8c27010c29e84ea8c03010c29e84cd09de1d544b145238d52417a227c2fd06a218ca1d5c3ab089d13f63a28fd32a36288c25e8a6889d31d5417e9442889f098c36192d6870f168c1e5804f00aa0e1c7ec844f07922642227c053009e1a8434b82c6870f0154029804f00a2168c3748fd908e64ee416383c9070e10be3bb9310870f25c42d5897886df26444ba85ab12dd016e078944e80af092c22a86250cd9002e22793a48013015c0058009000e001402c805b240d0b6601b80472585026e15482d08133091c1ef833880d70c2408a40658ee243ba031c017008a104439d872700ca018c8ca8d2c80c7019402284110e761c9c64d821b00ca00fc00b806301be0114208873b0e7a183c08a806b01323444678810301ca357422e91d10246026c6ac89591ab604648ff92f2816b0114208873b0e4e13c204cc73b00ca01142088727232901ae01f860f0c1a369a032c04508221cec39384ef008a01ac03280e901c233dc24d8da9080e34bc033849f1b5e140421488bb10924e1468b406b80d60fc48fa406b80ca03a4070801719e2357424f849b002e048c66f8c611ada359c0278d2d08ba037c02284110e5e1cec3058d6b0a5214046358a49257a409c6ea406580ca338466680631a9a13d48e38cca80cb3334665810300ca14040228407024d01966728065093e3322032cccb008a101c666801719a2019c0728cd70246339c032861119a60fc46ea4065808a106445b88512709005e03380e701c601ac0328cc90246337c6738cd50936338430e8017199a011424d8ce1080e127c6658ce50a022174496401781ce0194035812319ce038c6648cdf19aa126c670861d0132013c50f8016813301143058041151a1844669401781ce0194667806b01c6332466f8cd50246339c24d8ce10c3a013c022860b285644346698611002e2a34824812f1661005e03280e700d6038c6648cdf19aa334c0fa80450246339c6658105093633842038059007a024400b88c32635019602280e3013202d4680840700d6048c684860f23a233cc308803f00ce037c0328051043611740a9808f0832091c4568cf511724c6a10dc04508224daa032c0e31a02011403581231a1218440e9872f0e76182c3078cef00ca01e422e8d030a4a13ec635861d19ea2c4c15a82d5038d01960718cef008a101c03581231a12184403380651a0613ec9ba406581c60114035806501be026c67a931b0c3a230443f91fc8137014c04d412780c6019c9b840b580d6038c04c80df0e5e1cec6a68451093202d409385230be6406c3848d0a824f011422884110e761c9c31e84ee816b015402284110e761c9c05a863d09d102d601f872f0e76148c04dd02723e9026604c872703120114208873b09e1026605a804f007e0274824810100d6337c091860f23a20164031806700ca037c022803d0e5e1a4c300849f09360e1c0938dfd1a7e36646aa8d83198e101c40b81f51a4e1fcc6f383190faa1f5c08c8847109a22e442f881510e610a404d80991fea4bcc27e85ab1242184c0b2836f1059049e307806b23a2048c04e804f007e412408080b5093e126c1c3873d0e4e1cbc39d942719be019406f804508221a4c3e188170fe610bc18c80dd054a049c31d8c4f2636187410d41278936127c027803f013a4124397873b163a16ac2d38b131652147c09384ab119a0b648f34817837e0ae406e47c38e761cf408a442f813a013c01f9049093e074c09781ca870f1cf4393872f0e76509c0358cdf00b2011401e869d0c16365c6c08d531a7a37ec70981f5080e184430e931b1662321445d81bf102e0e1c0af8c368247117c6d240b5813a013c01f90490e761cf408f811480d7) (ReplayFast.packedGroup 6 0x42a22cdc0b70036289c1c388c10e8e0f2c3ac807d00f6010c03f8081003e0d045168639213a25442cd88ff146a1df485487510a56158e85f8a208037158c00d8635070e230431c86d900fa010c04084eb0bce155c8d28a648db323041c3801b0c7218d42b183410b1e299231dc049222d006e31d8563079623043ac838700fa01ec03f8081003e23e436c892b213a1f741d68935099e205c00d8aa90d7a1d544ef401b80fa006c021808120de08ac2ab84ef0e5646dc48a8136926b0eb4532822b122a25d2495c74712a2166c47f90a9125628f4266896e9257166c267896e8db301fc03e807b0102007c1e588c10eb20e1c3e8867314d20d0440b8789156a166c84e463b8ac61b6452e459b8e8e010c4a8894f11fe20743be91570a5615dc275456380fa02041c388c10ac6166c2ab852b0e8e0f2c3ac863b0efa24dc4978fd11f9e24ac8378a7c92570f2c84e905d125624d42d183ad084a08442ef897a8c7718d431c91a514f9166e3a383cb00fa01ec021807f010213ac2bb859b220e199c49e8a411f9e41bc53e801f2139166e1e5804309d615dc2328759150a1d4427784c70e7e133452085ab226e45242af86d1125e239453e89550fba0eb49f145638ac60eb41d9859a8ac7158c2bc838711821d1c1e58759008601fc040863b0c6a19bc4c0877d0efe14ac1a2898922fe13ba4c4c3cb0eb21cfc9f149818796169c460875900fa010c040892f2292131c35c84ef11eb41bc2ab463b87960e1c46085a711f2158c31d94a511ca255484e834107961f4447a463b879623043ac83870fa2131c26483410c7625bc84e88f591ea1e224b7c95111fe25ba31dc8c1070e0f2c3e8863911ea1a5a2cdc59b07960e1c46085a711f2158c23287590fba25444a788ff20a2529488884c70c7625bc31a8639068223d24b7c74700861df429584ef0d731d543a889ee8c771f4403f80810ce6284452686b90c7523d603f80810cde5284554459b87960e1c46085a711f2158c47a90c90b3626aa48ac0db28e523d647a89a691f31ac436686492496522247ac3ab1569158e1c383cb0b4e23d449886b111821d643a39189075a40ec84e857922b2440c2b1896f20de26022b1c3870ac6057426383cb20764274460874722061d6403e8043010223e42ab8a49287613ba47cc0db0b96078c0e648c1870e02dc1e58bf91466166c55e857f0e92455c49e8fcf0db229b42d39103213a29448378aa690e31c5c842438795260e1c53c46bd8eb2010c3a29173128624f447f90750efa42a429584ef098e133c26694a514790e1e35e80b700fe02045158871070e19bc460821f152d23063a29173128623fc854906f148921c603d8081098920562d394888d7b18d41c3ca79152602dc5158387152e166e3a88814870f45cc49e8fcf00fa01ec03f8081003e0f2c84e8386816f0f2c3e8859b016e12b440940b78796166c05b8635079e21c454b86490d7a2ad2438c3cb016e0f3c31a887114f2192435e8a8090e30f2c2c580b68d7b1af4482458b879e18d43e884ad0b1617dc2bd86670d2e291454891a50c7e2a3234bc6350c9218e4526863ba34a1e222fbca690c9229822c5c58b0bcd0f3e31a859b00fa010c0408bf915262af43a484ad1ae62a9c8d28a510aae4a74275858b14d902de256807f010219cc2cd807d008602dc5fc8abd0b3a13ac7e085570af63fdc53640b780fe020433980b713ca1d542ce885c816f010479e803f1cb6166c1e5807d00f6010c03f8081016e2a5c2ce84eb0a56155c34b9504816f0f2c366875908f60a943a286a9079e1d5442e857722aa41144a1827b01d208e416888ff111a222c3bf8871209a400405b43cf87961f441e7938b071209fc3008994879f168c88787c2879701fc04083cb079e17dc31d8a390ce626244608ac30b362a743a384ab15722b0c564891510ba15dc8aa894311fe23e242ec07d0086020442e459b80fa010c04087510b3643ec27584f1099a17e42ab463b810217dc31d83cb08f601ec4fa9533098926261e583cf15861d6c1a08aae91f327d43aa80430efa1dfc295834509de1cfc661463b879617dc55c83cf15862b243a2891500fe020447c8a7508ca15f4a978943127a23fc83a863b0ce60d0455786cb07724d7a48ac07d00f601fc04086491fd518ee1e583cf15861d1403e807b008601fc040801f0abe131c38b863a91f317dc23d807b01023f6c26245f7879617dc460c75513e917de1e583cf0bee28e42ce807d0086020427584f1097a498242ec4eb24c213c22fbc3cb0bee2b2440383cf102b01f40218081102a133447c4815808624522fbc3cb153a205453a8465079e2b0c3a3807d00f6010c03f80810afa27d400f85f709d20d141c49519223e250c49e8a5911fe41d4266855f09de1c5ca0b48159fb6205240bc4cf00861d444ea4815879e1b662c785e780fa010c04094c709d50f3e1e58a7113e90f2e7f285e7102e0f3c4c48fe50bce205c1e78a05099a25bc4bd852f099e25d4021881509d615dc42e86d9131a26144608745225a0f2c9474a058086205427585770bce3f9440b83cf12f613bc3a1875112fe263435787bb128623fca6c896f0a5e1d749428a04902b3f942f3807d0102205240bc07d008602043918816943f14bc3ae8780940b1b644c249d58b1a13c248ac59f09e123e62ab859f09d5))) (q (q (ReplayFast.packedGroup 6 0x1bac03d808100fa0dbe23d84c480fb02dc26386a9008601f4513836f0e9a4bc42788a210e7e133c60f8a23129e15ec40e87c113920e24a21436f816e01f442e8755139101f605b87d1008601f42d1910f09fa4bc442e87550f8501f604084c70dd602dc02184eb0a561ecc3e8807d00fe0dbc3a688130aae19cc27a83cf1f863eac24c93091f690f3e05b84c700fa01ec03f8081079e162ca82902e86df010c05b84c70d52217427892f1099e158ca66863506dd158e26386eb123a246c40e8fcf141e199c520886d14790dbe02184f1099e1cfc05b885d25e2131c01f846909261b1434480410de20dbc2b187490c6e161c3158499093638fc79c8f3723ee39aa2b1c07b0dd6006c03f82f5008229e453089b9134615ec1658f2a86df01ec26386eb003601fc17a803f06de158c53c8a611372268c2bd82cb1c85158e263803f00861d2431b86110b0e394424c862a86df131c375836f0e9218dc30885870c5612642b1458794fa292494e8a648ac701ec00d807f05ea010c7b2827b20f226521b7c4c70d9a29e45228a6113461d8413f8938816f12ac021859909d614ac1b780b70b0e1f542c490cf098e28cca828a2a816f0dbc3a685630b2a139451980b71455158e7ed874d0eaa0dbc263804309d6184c295858913ce54142b14589895620b21b7c4c70bce0dbc3a1951b22aa0e242bb862086df179c26386a90d9a00fc2c385890b2e1af4a8d9155071215dc1b746bd8e8a215c53645898b0e1f540218a3d0afa54bc3e08745071229444e685892885179e35e87d50b0e179c3cf89cd14e229423cfc4c70d9a165c22789d08bcf24f47e78945121e131c35486cd2912179c41846bd928a243c26386a90d9a1d543a689d913ce179e32486ec898f131c2f389e48d2f1d8440345e78036131c4de86d50fae1d542f387d50b0e29342cb8a688bcf131c2f38c110e8a1d643aa801b137a1b543eb87d11502442435e893d1f9e1f6454885a90d2d179e3aa801b098e26f436a87d700864bc45268597115229a22c4c73f0f3d131e227801b136223d4227881712521f5c2f389a3098e24ac4a7881d2a5e166c4cf8589134124ae36a892b133a05e4866899e898f1b5435a892b133a131c464899f1fb62682495c3c712b9179e47a844f102e24a44ec825d0daa1f5c35a87a50c06179c49089452a5e24aa2f3c46513a23f6c454858f0e9a179a495c17913a124a63eb86b5122a24ac4948998925737d48704929a1b2271248ac01b136123e63ac878091eb00fc02083a3125123263b085a925311f5e22787d7089e2792460c26725ad218e1308fd490570e2c81148178e922762403c5a90fb116261c4803f03e216240cf47d7895a272236cd0850d7340cc8aa460185ca203486545f7826a0ce21e5d4cd134d0eae36686ee803717dc1d590c500350eae00d8a7113b20eac00d804325e229c435783cb21ae0e241e286011bea26621e5c07f00fa01ec040801f0796251449e890f1f9e427435c86d90d9a283ca7f899d075a098c85946d98036245c96c89a68d730f2c4d28a492192283c55143ab8036010c9788a7100fe01f403d8081003e0f2c35c83ab213a277a1d5c01b14e2253c40e89d90d6e006c538874921ae544c1d546b98d6e006c538807f00fa01ec040801f0796245c1a086350d72254c4a7881d13ca2764366874927ce435a35cc9e5141e2732333ca91141e2912319c04910c5188601f836e8bef30bc00d459b8e92442227ec4fd1482169c51e44fd8b5216ac52e43878d9a1aa494c401b89fa1ae400d859909fa1d5400d8613070e3f6c4e843ab8f7a0e2c4e2438789fa0f2c1d583870afa199c3aa89cc89fb166c27e85b3889e27ba27ec5f70036161c2d983ab070e1d14310863309fa27441c5901113fd18ce2fb801b0b0e0f2c1d587590086250c47f877d0efe14ac1a284ef0e7e18cc4e8462187961d143ac80432a5e250c47f86d90ef917de00d87d50b0e0e1c1d586210fae12d42fb47d7879615f43338a450c9212d452646218036166c1d584b50c411f5602184cd0a7a13ba310ca970c922ad22d9c5b3096a006a2c3c043099e161c27845b38faa16cc31089a28fab269c8c789848b67006c02183cb070e0eac2d986d98a56166427545b38c921b343588759250a4a1c49b459b8fea006a263c5ab223d0eae00d85991526006c3098a51070e0f2c01f80430c061ac42cd8abd0ea2201c40b84f1182229b426386cd08ca16cc2d590cd129e41442b383ab02ba26a40ce825f073628522cdc3870036184c52883cb0e923f6c8ec8a6c8b2f11942be9136870f006c1c384ab14650e1e00d83870ac712ac5154387803612ac3a3860307961d6405b852b0a7a0e1c497893d250a1e0451883452192201c4cd8a350d661eec2bb87d713910e1e51083cb0f4a3f3c4648fdb144620b4264908b0fba4274415811f075a28b417b91b6816f1d1c02184eb0aee161c2cb8a23146a199c35787bb144225142668fd109de454c2da8723145a543428f401b808601fc04080b7070e23043a3801b144e166c31a86730cde43244cd86d9146a1f542758577230a250c47f89c921521d542b147d580fa020447a46d9816e006c03f8081070e166c3378635144e23043a383cb0eb2010c3d98751102e217451187d50aee1b64277852b13021df236cc759098e13348a48a21125e) (ReplayFast.packedGroup 6 0x270609e81d4937b465c5ea426b845609aa48bd4b309d90c4e1898206911b1ddc3ba902085a3039c6c8400f854e039c119927705a2003c446887d0429228e129824f05311af635e931e906f040c97047cd8282111441b46bb89aa16fc4d4465d8d9a43349ed8952858f169c1aa87dd20e623948d9426b8dc24f3421c80db07920b1c137826b12de00d4097941287370ebc8e243558b4e25543ee85a712aa41cc2d386bb0ba625544de94ff0fa219741cd8789237630443b083548d77174c2d38955137a53fc3e8865d07361e2436a87610c162e6421e85cb15b919764aa89470b4e15ec8d6439b8f9a228c35d839b12aa169c48b865d23722b6a48bc8a30736169c4aa90e90fb9228e35d839b0b4e25544de90bd15561f344e88baa8f9b169c4aa915c8d770e6c2d3895523761aec4de8cbb13b241cc36a89c08d77169c4aa91bb128e15ec4e4439b90121aec4e285a712aa26f445187cd07121a0489985a712aa228c8dd89c520e61f743b086bb0f9a0e2434094ff0736245a1bbc71f06ed27162cf89c493931f743b089c8938b169c4aa91b90b4e25548dd89c50aee251c4e4c9bd0fba41cc38686750daa1eec4e449c58aee169c4aa94ff128e27544ec87dd20e61c3433a86d50f7627144e6906f18f127662d38955237127562d389552372169c4aa90730aee25544a385a70cea27548d587dc93ab169c4aa89bd18ea169c4aa89bd21ca2aac4e8c0ab167d273636a865d217a2b6a4e4c9c119750d56115906f162e2f741e48354922f273448b89c8939b1b545c68b93217a2e424e4d06f184927165cd90bd1759270663e906f175d26f6368952093733f1c11582e50772126c15e49b3877a459a4d8c14d25f526ae232952f0afa4a424d3c3bd108507a606981e9039d1bfe122941a8a8f028406444d784d202fc0b590e288eb117c262443d8eea1b84a0f905b087a4694114824b134e26a439b84d708ea129c22f80f3011e029c2a386fe9353469482d824b045210f43ba86e1283e147ca51813302a623d446684a6934f04d4a2b84d70a51210e3728fc4902f205c4218214934b0b2c9fb49a38f4e51624d0c1ef03da13fa4cfc6a92392307a4cec465226d266e36890cc93331d943cc430d861a23d24cac0f705e907ae407876b06b61e64395879d03d626d4a95894a931b1e4c2014989901e152c1cb498587760fe20b0c10702c109268e98873109a4e1200dc01b04910b5600d82d4919b006c4664171803605c227fc01b09fd260600d8b448157006c055497f803653ea4bdc01b29c925d600d93f492df006ca07496b80365192265c01b0995258e00d8dc892bb006c8134273803609ca314c01b0c51252e00d8fde9273006c64544d78036135a49ac01b222924ae00d90f089b3006c26c49298036430248ac01b129523d600d906088d7006c23548c18036419a45fc01b209122a600d9004806b006c01a408f8036023a452ce4d04f63cd2431c7ad288d2176162930a8b5f006c22e85ae824304fc09042f980760be2160c0e705811ec62d38c20874b15e41d2426d8f6209b2192c45f0649215e307953e90631b5445247f78e8e1fda416c44326d9036623a80d880b70adc02d400984fe002240bc0e325d51fee2e287fa86a71d541a9480787720b7c11082bc82131e9c08448058eb24f423fbc75927b101be01e806e8fdb169c94b47d78036118412a90288fab0b6ca7747c78ee6507a3e1c4cd0a8210fa3cfc05500a21da42a086f1899a1492373c103027648ea04dc233224e026a361c9790af6263a35ec2a70466489a18ec7550639199e90e88468c43054428b83228b670bf42d9461384fa33fa1b2c01b06c9179e00d87f68b671ddc8d4459581c6380a2c5c14518b6404a008c841117e033400884288b1305141a34587880e110c20c4565806e038440d456386ba47a227ed0710ba113a63b5879a898f13343b48d86889f0ce48cc833c887f1d3427643cf88ba35f21e5c75d0a5e4a121e3c7690e9a1f1a1d2d1110b4a41d447894ac874306140c1810b034237ac95280a5078a3fdc0bf40d984de0364057436f85320a7c0fc820a8607006c181431b803603fc181cfdf204e1e5a0bec01b00a23842040c01b0b3a1d5418d83030e7e426203fc01b27260ffa00dc44f003501ee34486990541010e3b287ec8037006c4fa80432812258a021c01b0ee227d2020c4c90ac900fe7af8e4704fe3cba00dc04329da0dbc1d0844f00362794165899480370e84021844f010201ec00d807f05ea00fc02089e7132a20147978e4704fe0e9c7af408180860f3c1ca80810d862302040c17d00860f3c1ca807f074202043bc8673089e006c03d82f5074a0f1ca1f897e878f00fc02086491e5a391421f8f5c874b0e841d2417d879e0e840be83a5930a50fc021417d80860b241d283cf07420dbc16589a30d4e19248e1815d12ba0f1c0be899d133e529c48d83ca879f010c227836f098e0f3c16482cb132a0e961d286e6898f0e844f243cf889e0dbc4ec9257075e2712021c44f008627ba1d0c043043e16ca1b7c9150036010c4e083a109d2245205bc3a305e901f61d788628087131c00d8043016e0dbc1e7893d1f9e01f44d98a27183e28849788a330a320ebc4b583c713f101f62ce807c879f0dbc03e857722ae1674515436f80f6020405b84c70dd60dba03ec0b7098e)) (q (ReplayFast.packedGroup 6 0x18ce2ab80890746083a1a1c5f910b90b063fe83430bd60b041dbc15908ba2e32160c343017a1ff437582c12a6e2cba160c6f70dd61ff41a185eb0b9e2cbc3258499285a11ec1c983ed0fc61fa405e849f152a0edc6598cbd163a07541608b28876f0f0c67983b7165a33b45c8863310662c3c5d593811ccd2c3e5878e1e952b1674273848b15291bde37587fd068617ac2e7864b093250b41f680bd163a1bda597c5eb0b922172596ccd51a0a3a2a160c2c110cd192e2308673227e02243254a95a2c61eb405a8ce5032d1f9e3248b708fcb342467e46338c86190441343438686210a160c84905824e1471643c3807200ec01b8e20876f3c143198e9a805b00b4a014343aa3a1f943f380bd0ffa1eb48cb86eb07c20f5c1db83c305320d0a4d9c959152a2852363c0450532335c6d18db3146a35d21a1c19f032a163c2ce84e50d8e044c305866913c6339c6938b2f1ad907ee0fd8321068502f63fe8801136602f40ac87e919b12ca65c98ea6963b2cf459a863f1661192e22990fe817b26cc3f187e9017a2c740c48b2c8c83192c3298641194d2c6e58d8b28963b26cc3f187e9017a2c741fc8193165b1e5419e4b1d90021bac1f6845d2036066258dcb37166a2c74598857b10052c265848b2d16352cf63248b3c936702f467a81890c7a26ca3cac72b0f2934f6017817e965b15f45964cd988ba336269dc5790afe2c92679c6eb0cd233cc3218f089a5f1dc42274d15812e2d6208ac115117d33d63758cf50332139440084df09dd33d605e819307ae18f48b3452991ba219c424938501463b12162c04919e902f6246880108b21ff41de8cd908b202f41de83a3082201143d681591a2a0fe205ec7fd1a5e02f4162936309ce13843fe82c500e614a264fcc9f257534be22c93ca997b050c65e4863827a51bc0ea45298ede104402288630fd214a4204896e9a430f5c9b14d15850e0a4c20586e50d4534261208239047e2a747994d07a026427c9aa4d05827e3a62663c093006e209c6638833059602ca659c0df01d603940748e1b1c6a38ac985847b093e126c71c8cb31c6d33f654e8cfc9a0702b401a4cff8c1e1d0254ec321153933f611d82431e5933e601e908e99ef08ec1a74cc7998e159267ac04d00963b42679c23b04863be2676c04919d933c60298247011d33be9818eea99db011c72f4ce58dca50cc0894ce38dca204a670c039259533669b18556992b32545fc4cd5828a050c09d8ec88c9b36dc6da87408c8719543268643194d33368ed8e70999300640644cc7a12647e2661c8f51fb116062ad8580997b052409e8e8c99770b144954cb38a024c2264ac63f1929328e1268253063932761af8f18967f115c59f46f79e0a3a9c5978e448deb1bdc33a86f499371aa43a28d468b2b39c47838ea90b2a3baa59fc0f9167d26b635486ad1359322e1ed9174975b0bf45d64c83a1ae1d248ef4c7d827e3a52634c23f069d316e371941e955f100c0ab8aae869f051491e834e989f21ac0ea4c3784fa02ea610c039048203ac0a18cbc975b0e7c18f4bab84f602ea35ec13d0d792e4e0758e931d3e3adc75d813d047201ba519c27b146518ce71d80e90c652e4607280e91c3518ce77c8ecb1c7608e413d92050c652e3e20684f0971b17242ab4b59994603325a2cec3157a3b9a59fc01927052cbe0a1923313f52c9e0268df0962f13e43904b13828648d2587ce2b1c6a112c3194adb81e61552002d04d000a02ca564c0f909892b0e0a19349023913be80d920908ba13ba482c1452a4d017e48282e500bd28f65208a3c957b155c27a87209573114c2898ab582a6155a557c1ef011d2aa604b8162954f1eb43d785d0954b206c849935495470a3ca004a9d953a2a8c12082331e892a8e54e8f3f046e3d5a54ec235048608fc7a04a979e8e08cc7ac4a9397662f8c1d78b7a90b704ec42d92de87671dcc292430da08249a2136c3b322a209b4138830c914b0514414403f807e390445249f984c227e2548c41f0069155622b84c48aa7154c2aa43758716097c35b952306e92a362ff8a8982aa03f42f3482b84be20aa542c6b72a61244e266853f09dd1c6e3d384650de62474828871b1225233602788cc950300a409780dc94fb0514aa14a7980724b2246ac14b11a929d6079804f02b2179a538c10b27c929b608192ba94d349149494a658112524a2aac555126a32ca0f3c1e702b529862e880438dca010a51cc2df14722cba52ec05100a60ce252cc0530496023a528c135089d29360de85d0949306e40d183fe948b12dc258808e948329042d385a917a929065f285ab17ad28f65fe8bf10b4a2f8a51cd45f163528d613f8a338c222852518c087011a0bd2516c76929ed28ae06d805e85bf0b7c59385a516310b7e2d485a7161d0afe955820f05be0afa15dc2bb092e1a8a3dac6770e221ed42af4a278b1e4bd2511c58f144311cc2b94479901e467223bc47708f200d250ad19716b10c0618082089423169c5c7437984c20ebc1bc4a0f88ca159a502c15d0ae527fe3748aa493f31b3c829489f81620b2444f43958b3e0e5494086911f9527d69fc895293df022c8b249e784a2095c18e49e58d96303a4efd19717a527668cb8bfc8a5b03ac298852d211d275635594dc93a31ad49369110939b112420c49c996aa0e2c5da46b98d72307a4e2c74917e5) (q (ReplayFast.packedGroup 6 0x331e25691e7197b1b6c2534c3b808a112c2218dfc96d7088419c495787760d5c200437386e6255a114c22900690b9e7d8924f1e9d0b8617082e7011d2d1657f83af15b91ed63e087b50f7d2cb681d909c964312e40474abda29223c2547c6af142925ae2d38b20927f078c4da493b8af6169c49d893f11e21c443869148927f15ec49f893b8b4e15ec2ee464398762a3a188c24d062119069c091fb23f10c0e027830289ab1354a2243c38d52421a162c6a9273a2272007c54316d632f44b5800f08ba0fb47fb80ff19e2416c0c383d307d60f941cf8393058a172c00c82550a82369a162c6eb08ba03fc678905b0a8224ec67f83c31b462cb422e81cf157a2d146b2849b0c86190464a82c5211e175c0738e56997b2dac00783d307d60fb42a186eb08ba03fc678905b198e172c65e4cc78dd6117407f8cf120b6072c65ec5411276368a5b5c393073e0e9c007815300a2117449a892907da436c09a8d08964b1b343658b4092d71bac007845d0b3a48aa05ec49b1979003e2a080bd001d24b6073934a8def03cc5c9450fa01a0ea4190400f801e06443758b25234a2e4c07980df198e003c271892d0a82117480d8577071214ac27a818b0b3e143c55c86f716d625aa663c6eb164a46944968b9301e6037c00784e30a86150422e901b09ea331c55c8b1d12d5331e22e8da2964b16740074b1ba6aa39c2496c5410dd6003c3e28d2110252116496801110b11bde4b586f71c8e3da47b388451ce125ae72d8fb51f56211474446f78dee33d4120896b1636050c7148eb91cba21164168093108a033258dc05d104e3f9c40d883f117203344168e7a92d7017475e8e531cfe050c663450f972603cc6c34313a8c225aa007c00f0a8202f63758d96801f003c29f8541017a143c1c4852b1b4a144455c8187074e13342b786eb09ea0c4c564400f874e15046d280bd0a1e0e2400781830a7e1334288856f15721bac29584f527460c4e8d2847b16362c747e18fb51dee3f04984855b19062c92007cda50a1e065c1c983a30a822ae428a80bd1fee0d0c6d4840106520c4c3188b1d001d36a61e883310c62369e58e8e5b1e4a3e2c2c58ec29b4b150405e850f0a8614fc6d24abd9d822af47724da5a34a368a61ccff71611003e7928f771cb63e947a88c39001d368e58e8b449b2f19a48d1824b20b536564b7833c9b27038c0eb4975828625d2641c6af1905362609e8124934b1ab44d247d587461f522b2c0470ac9162611d858881330d5c04c48ed846247f22fcc1b311d9080611882008627093c18943cf8bf20f3a6c0c6cf22f9026e025809a8637117418d4349a7be0d224bac0e7267918be365862e8ee71dcc4ba4c399e7a09ec72d45cd83a218dc61c450f8b9a143c1e8853f02b203cc24d85cb115240c2287c5cd07ce17341e8850f1c16172c09a931099c7073c9f6810b006917366c0818d0dd636042e685cb241218f4671849b262235fe0df840099c735fc2e5813503911fce02680471cf9173637583a70a82338c409876f0b9a0f5e1eb87f29b0f172c0e44d8183c6065c6bfcd7f034602f40dc84009aff060c05e8a9d0b9635f61dd81ce9aeb1d14a8d4a9d836a100205ec5410dd602f46ba47e5953a1f92287c50f0a2a073a6bac3a71025359e12181fa9acb3a7491c8ecc9aaf08fc0fd4d539d8248e47724d51867229643d04a21944217426a4d40b0c2d351e81c9041075507769d581dc986b4aac8a1833a8ae70934180447788ee15ca615cc2b0afa30d269fc0fd261534f692986f29a5f1a9c3568a149a132bdc5668af515c62a1456a43018602083a682c0f3226133fe12690b10b5d24ee23090908193479c49d80c885770aec0534cfd847608d47934cf58896111c7d34cf3828605247564ba5830e0ffa5cec0e301ce38725cbcba5173a15f45cb4ced9daa339691c8ea899530e8c5324907920e4aa46544cd98746067a66bc13b028a3b6266acaf5159a0e2c5714cbd8e4e1cf439d84d899671b1414f4caf9d0a4d6c72b4a87945228dc2bc8a72945328a4543857d14bd32a68cd8d2e994f01e403a855697ff08fc8474babaa223dda5c9c45d09892c3605e918a96132c2469d8b0d0af62c1a181c0f106052e46331808e86230c448a149d18af62742237c09f019102be23780ae971b1a2c34d849286030c0478c446b88d62a44207430186020c5a08ac73d0e760452102c20500691f963f28d091e5208f47ab4b71811a48b25b5c771192a1aa485187c0967b3c546af88a51a212cd623493dc85431a2c34e82a089b7133c26d910f29712cc614382930d452cbe345869d053d20e641c847d24751a3e34791708d131a24a344b2d997a2cb2594c1f904192c3e52e8259011d02f658780bd07c64d8a20fc33d12de107c3ca4019a66200640bf4b0f8ffa4b8c05e429597a22f142bd8bc685130a5414447cb8dd61f2c3248bfe934f02d490a84f08bd7050c847440f806a230420740bd817a054c4d385eb0a221ff46b44a95a02e028a43ac3a312520fe242ec6a90d5a2daa3f1d4bf14291dc665793fb19510b060a18d5683f705249a640bda32e0b0405e8771077a07ea1a1c02b1a7902f640083bd058202f43fe9363068518ce1d183f88687465c319834307f118ce1d18633011a083a1a1c6eb07da067c2ce83428def00e401e80371c49192e105887519fd) (ReplayFast.packedGroup 6 0xa2e14582970d45353609a8d7c9a931ddc6a4443d8c1610f25c8cb6116ae169c5aa46618cc22e426a4c13523ae40d204dc0e501350dbe362836e9a7316a47fe8c1e86e70ebc1b994b0997b18d485448038a5e200a64ec7a50daa097482a4bdb84d62f6a63cc7590e8a1b62611c4fb0bb92db65b68b9918f22a146114c978d4e352264ac04f00aa32f22b3c4c90acd1b4e30286d3134508a63ba9267264a10e41144c5b8e8a4552612c74518311c7613083af0e39198e37084330cc2508a111c7670cc6088a30fc7590ec23092135c77504d5177e3ad86cb0c7e506430f8211084a177a135cc5b04d51a163ac943c86ef0ddc3424379875e0de2399c7330f3131162e386fb81b6201c48186fa987b435c3de86b71429307631f8c9a975f071c24f81ca91cb23944a3889c88173fbc2054b978f061e1c2004379a87a3fbc1bc466b8aa2153c49a44a78d263534253422384464c922c6c58d0cd52e3e3aa8f1916431ccc3cb4a9f8e521cc43cb4a9197f2325464b4a5d987e40845c748a5a25e2964054489194ba3652210cb210baa1082447c0931121027e78e809f1de51e6e01c915f27a9184e11a823f1e850c565ce80e11cd10c0611f80e51149083e1808315041d161612783388a7700e401b8e22840f093c10344d184c6381225fc7270e5e1e6a233cef508ce3dd223acee90bb23bd2233ce591d823e747c493d5237a184a22dc8a9242102be13780ae884330f47b842d3895a48a202bc33900ae13a2168c45b14b10a9e1538233203109ce07f870708e9085e082938724050776551828f00564f2204fcee105a23952016cdf3005a53a434684bf20d900b604f802d04e628e40bac16d03310316460916b006900b60cc809f0b0a00b40628f1f02da067c75f907b22a24b6c74180e31625031604f80c5033e05d49c184ea818b067c04f816d04e6031c584409f8332077404f916d0e7e13ac0cf8f19193a10840628a90813f077404f84d083bb2ebc016809f1a72161451e8a4d02ba3e5c7878da503b221948498c1d153e29343e98b9701b639d407180d0813f027c9ff8d390b0a00b451e8c451e3e3edc0a581d910d242840ee8da30ef214ec85a84451f52002c7d741dd83b221ac44788692142052c13b86eb05de3dc407581dd042e0b4c036824117f614ec3a28bfd0daa119a6d2cb091f2d368e4098fbe9a7316148b44cb58e8e192436694892202254c1a2890f24ca0fe2507c4c9141d2f4e1dd8bd28b0b16140cc461987f218641ff448b891653222c2c585033d317e3b5938c988b2fec5f2857d052929365fd8bb707162d5a2c2cc5f149a31142c24c5f82de00b492c8aea842f085c07593ac988b31149534c478e464e3a2b9c28f0ae5311607c84b309011ce67dc8ee309f63ec2016c02d03311cb63968739067930f67b685db1e0500b60168baf975e067a5e9c48107f12ebe256858496433dc47b585d91e0100b60168705033d2a461b0808e8df712cc590461986b6204a016c02d0c31102e1d790a685f31b143479077092609a41328a90805b00b425984b9090100b69ff82f9254e293417784030df61afc016900b092e102a016d2a7149a4a9c01681b908172ebc275845708152ebe275800b197900b60168b59a45213aa5a3c0ff274e0bd4a1082470ac52cde04394f095bf08ac19c4a8f968a2d0a453c75524d51fce50588128f73099461e86288e87038c5ac470581f211ba358cac9033d0be617c8619833e161690484ea85f309cc17c45718d6e2a3a2b5c7050e0e100a240c35906ae023a17cc4ad05f21202241c38b16a1120625c892a88cf1d6492a877e85f30bbc88e84ad05f2119c92c82770dd61ebc2b884731b2e47b42408f5b1e1a3e4c0a580eb0e0a126424f8f990fe6090422690ab00723aba240c5a3090215fc572448182ba51ec56f42f9a23a119c17c9259099e51ec2b8848309022d1a241d259099e120c240c4ed0db62034391874309d61044005819f01621c14315856b17921204884456b9a72455c1c68481928a231c24044838f5e11cc8f684cf09da1b6c40685a328f61c8c27584110016067c05887050c5643a487287d912a62554463881f09021774623852f18bd119e177846685f30bbc17c846788064ec425c84b306b2023a17cc57124b251ec6cb82f9168e15fc5e942f99856099431484050f5e15ac8f686db02ba20342d192590ab232d4391874309d6104400582f90afe1ee45e487050c56119c84e8bca88cf254c4808615071b2f3c31c8bca85f31d0c391825b0db62034177827728f61044005819f01621c1431590e921ca1f644a98951129e240446388ff1fda2cdc17c83ad175e0fe41a28781225214bc63a42f9871a229c47485850d621854241861908ce08f417c81d10c72311217cc37d13e20be265ac4cf09d9159e3668cb50acd13468b684bf89a213ac8b7892a840b08146d143759fda20741ba44bb897e12ec0474da39e423ee42ec8fbe9b2f133c510856e98571ebc83f42059856081268ac0e31a29151e07c85469b0f1d2494c42059e46176c7dd409fa2da066439f84d309a2067c18f809f040930ae2ea85d71e392b7e5818b470fa62b7a5d7cbaf075e31124a6c6bf20c519163ac894c83bb191407581dc983b30ac60e4d219dbe3b9c30e8ed29a070d0c016810b1a0533fe0a494c50c8933d6609857b17d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20cc45c92d5105a353a192c3e904a50ad600e872f0d260f5c40942a184a600744f442538b321a4c39d868b0e4e094c150870b0ad6030c2778b2e8543007430583250cd1094e12981931aba011401e8d6f1c3234a46ad844b0ca2143c6cd804b0bd5094e2cc801b003a1a6c39d873d1402279c12894450326070e34e868b053a1a4c39787eb1c2a4a245c8401b8036070c0c8818f07ee0fc46ea82a1024627820e1c7850036048c24c8c3b12b2007465c8dd503861c244f18d6d1b8a360c00b823b0a89070e3c2801b1baa32e409187910a1a048c307860b07fa0ad41298dd51972126461d8959003a1a4c0c4848f0c9a17940e189e32542500401492ff04351e463c281930b1735bc6e38d290b1633a23c2c01b09b2086a326c0630a8a19322f2cd6d1b8a360c6938d55002e35dc11d879a8ad7386400e804508221cf43058ac5063e4b322b1ccd1199e332c00b82c08a1b48644f044d981fe11744ae44bf803a182c50a8d730fce2dba1dbc69d0d160a7c022803d08221b1c54d8a331a462854855804d1bd10c96560856a841b1a74345829b008a10442f2401b8b3e086c2cc801d0e5e1cec39e87350e4e006c0c2818f09b1006e10d8599003a158c6d3801b01862cbc05f898c81871cf430783250419006e10d850d0b3200741db8da72572018c345879108ba1bac061856302e230ec022803d0d3a0a6c00d819519ba1b1c2b482d50f0a28cc69187ff2156174411784b90a86023a00dc50d2572018c61d8189003634b454d85451a2235143cd8d5e80371a74345829b0e7a0c7c28692b900c630ec00e81590aae006c2e592c719aa358c3c28cde876f00742cc821b0186204c2b183b7097d030e2b184030f221a2c349870b0ac6086c2cc869d0f323404597907701862e4a3ccc68b0d3a0a6c4f0868b0d261c2c22e901a8f23158c10d801d0c16118499489bb080513666d384d88b4315149a58d368ac7166400e821b0e5e1cec39e87350e4e369c0c9818b09b3127c26c44bf8fd2204a192cd011e31011e5148a87215a15fc512401d816a086c00e80470f224b9a023c01d25ce23b4023818f043640741f8868b003a01dc34e860f053e08244f04155901a1d2a00ec0b5008e1cbc393832502ae00741fb831a803b055402389db0c1e1cf478c818f243208340b88325003a1e343638a33146a4a542d08d3e803b055402389db064a055c397868b0e4e1f243cb801d1b590c960aa80470e5e1cf43938799097e0c9412583e30ac5055602380fd02aa11741b24155808e055407e85e707ea43b251ac0471437078c66a49db816a23b60c880468c9b30ec1298d2d11da3562129c253048608dc6c542539b8a08d46cc404784a6011c32689db1436066410d83cf008a10445c68d3523e9286e4ed8047043616741e749db808e1cbc393825302461e5a4c6c1890229190e02284110c162b14321498185422782129c363016a011c968825304361e4c0ac864d008a00f44c680ff1302363c61d845d091e006c0be8cdd14aa018c50d498d808e4b44129821b0f2605643268045007a1044305860d131a4bc42a78c3f1b1e30ec4ed8cdd002e03fc00d817d14aa286e3c2908e93c301146ee8e1919d228d46c249db81ee33224c6c04704361e4c3c88693254211742f9922a808f02d42ce8046894f182c4f889db214a2782023c0b50436129c3c8864d0e7a3c6422e860f008e0834597880d259d1ac6022803d002e35dca7390ab1a2d011e02284110436129c3c687910c9a1cf478c87e50c1618349788c3f101e203410d87910c9a1e3461d845d0ef2011401e930b0dee2b2406f804719ba286c6bb8ce11a311516022803d1b69129e326868b04361a4c22e898d0e16343c3588d0f04361cbc393898d0f2e0564345864d0d361a742a285e90332067c382829b094e093c4664d0f931a086c39787270f2e117434586930e16193434e85f31592343a691c27904fa334a687c29f1a02356a4c6c64d131a086a3c2c143027a343a326c0b50e5e1c9c1ad864d024635ea326c69b1b7a182c306821b0be6150461f864d08ba1a4c406859d0f0930867098d6b1b5e37ec6108d22873b1cbc39d87350c1e1c9c1ce864a9b7b193410d878d0a820d6c0c98d5d0c16183461f8c3b008a00f4208860f093e011c65c83a30fca08344d98db59aee423a326c35b0c9936b622e85f323c6367e2ce84c49af70fb43cb4b3d808a104408282c1167935de0a181491a3119363bc872f0e761cf4393864d1a5231a46e34d5b8d3a1a2c14e80450822356a66fccf9008925660238cdf023517966ac89590bca285266ec2a11b5a0112519c04519ba35ec5198dd89abb005c6ae80e919a1340630791ea9537367c54d82391aed011e02680471a0136b66ac8d6319a228d46b64d9f9536367a18bc351062d356e5629289142934c603c807723e123b66ad8063008a00f495c882510fe31844764d2d9a62357c09f8d2c9a6304f40a48d3096db2db463d4daba66e48849174da9827e05247664da78a22369a54bc8c109d9184e3098a969b4f117455a430b86720c2c11647e98fd20fe26d2c23f04723cc26d1c777067d365651683c7098e11540be4d7d8eb249cc3c04b27846e2c9a63eccd718f9244e5ce83151c791a8e266845108ae147c391891285671b5415941e78a86079a227c777089d0a5e0a2813f1d1d) (ReplayFast.packedGroup 6 0x21cc42693d71d51085e2eb849f1ee9032e0e9825504ae3d640a4815d019639c477580971d5216542bc821684cf0e6413382710f560f7c1cc80c72a6d1b1e72c8e3d0bb23952133c2670732031c8a246bd84ba0b2c6c046b18b3a24a417c46a3a12621e450980ce82c30dac0b0469d855632c234dc46129c6023a277c4ef28011a4e2a6854912291a2e1c58b488b7316e458686658b3217fa328d047225e24521b1c9c917dd0d4e1cf880d06c61d543d0874f218e0d4c3328915155d193e6a187211a5519363658c1c8c970e9c3259197262e2f1a325c3a70c5230bc3258751232e42545e6464b8c9614bc2d49505232e2f22325c7510b3e465c1d383710f9d08a693380550451190e3a28759286d05d60f2859902e918a68cb8bc28c4342743c446118c061924380460f903e1772306c64924d1182e35b87bc8beb1dd49924175872605d22f2d19716ed13b6392873709d916ce3dc8fc8828305048e345a187fa373c201458b8b562b9a2b5c18b0399159e49a8a028ac71cac19d455386fe125c49345478d6e1ad45b34545828642ba294c3a30d11143e31a94cb163914368d28aee89830d6c3ce43c7a952130c2608480851750e448d41e7878e439c12b81e6800b0014145420f800a083a196c0050659122e002848a89df001459844bf800a151a253c00518551086002894c87bb001445343d7800a340a1e7c00526a10aee00282ba85130014144426d800a09b21dbc00514d10ea60028620873b00142d94323800a0c8a1c2c0052a79044e0028112815b0014056437f800a47b2050c00501410dce002932c8697001498e4325800a4c3218fc00525450c760029244821b00140864319800a4852053c005014d0c560028932862700143a043118592351a170c40708590b5e386915485ab540c2c442bf8da218e494642b58e922f22150c4650d521e8c8aa89ab22ee251214fc75b0d96522a14ec7590efd0a6e395873283cf3654873412b8256079a146c5ab0acd09e636a871c84a71b541b9421b8a561082106d0471149070e39f831282e311743514123868a31f208dc0b106290456070882e808b0234022401b827e006a07bc0eb0d7903261468310818715f481d90850e1a119438b8ca50abd02fe1ad8d50817b0fd464540b78d561c6a05acce30399021e59482be80e3203c2a9406381d6355a022c087016d007635b882a803708d41a54019847629f2004c23b28a9001605a8005001200641fa92e680330014004821b0bea007403c8d3100aa014c349868b0b3a4e8c38583f11baa190a004c59f000a1664004801d1a62015461d805100c601d4039807700f21a7439e868b0c1e086c2ab859d0b1e006c3a583cf0dd6172c02280710312006414f837f04120f7469683b680e301142cc800500f2007403a821b0aae00242ce85c906321a74349801b079e43ac2e5858f0aee1cf41c2807112f225f44af898f12da0ebc5084045800a16640048079003a086c03a85570b3a006c2e483cf0d3a1a4c87585cb07260e7c1d18d08803713d400e8d3100aa30ec0288063009e35046858dff108a34a200bc59d0e95002600e8d3100aa014c028872f0e76182caa08ca7137e294c5218a47149618e47038c60800b00240028017003606441f883f7017d006e09180098b3e0024002869d0e7a1a2c00b829f0036030c363831f008a28ca00dc01d13d2006a022c1711435006e004873d0d3a1a2c00b829f0c1e545c18f800500361664397873b0e4e0614a1381c2802f063c0024009832200162cf8009017a166400d80050e5e1a4c307860d032a18a416a801722c200743848812802f048c05f86930e5e1fac0918045007a38546b78d291c3233a451c80170286112c27a8981156209dc90588551c1229b46cd83291a8102fe6ea8980817b001405e800907da162a05ec3e500090026002801b0e5e1a4c34d873d0d16182c307872723a203dc0c9831f02e2062400480bd0e12123c3f587c923ce086c22e8cc7019236fc2a181c905c2342205ec60f23a2048c39e831f003a278c6b68d271aaa005c9a54009800a0bbc2cc87270e7613ba002c045007a1a7434582a1017a02fc14f8d5d018608343638a331a462854004844b0ca212fc30886eb19a6344c16b81431116001495b40099a46360c6938ce7047200240a1920514f102fe05e82a10b320074397873b0e7a1cd43058727053a3c643f282530186192c1908277011a062405f88bf022a086c0808dbf16e230ec08d813120361bac3588c6115dd094e02282a1053a1cf405e8f190fca094c00d85770e5e1a6c34e868b0536083400b818904f2202449283f906320eb410d84a70a8a331c2258dbf0a52349a13cc69d0d160a6c39e8f19003a4b944f18db31bb2360c2f28279132d0a7607c821b08ba120205ec2a104a6006c2cc804508221cbc34d873b0e7a1f1415a94450326062c6ae8325053a0e744d9831d1536249410d80bd187630845c885a10c9d0e7619281931aba062c1508599003a143c1ce92c704362dc427a80bd1876046c1d48d770a1902f6397873501790ea6022803d1876046c40d8ce1117220b468f429d864a064c6ae818b0e761a2c1508599003a1cbc34e87350e4e09dc1d4829d0c960c843f2821b16e213d41eb80bd9b7e02f21ebcc3b0236158c1eb850d9a8a2cf468843d7808a00f46bb88271036)) (q (ReplayFast.packedGroup 6 0x8bc24c849b1eea39c42eb80e305a242ba169c24f04ae2eac7b381f51e5e00ec042808d011222a47a1804b1eee08bc08e86eb095a1b6c175846f0f32479c7758e7123b620fc45588bd104e4c6c32d813d02963da43bc8ed515723dba036c11d24121b6c03641f59eee047422584471ece3da4904840905a5077e7ac81e31e0e093c797803b010a023404488a91e86012c12b8f771c8e07d40ef831d1eea0714738838f088e0dfa1c7c0e7045e2a9218ecf5903c63c1c72380e7049e3cbc01d8085011a02244548f430096095c7bb822f071e3dbc18e844b1ece0e642718196873307d40f18f071c8e039c0da871b1da90c761178f59010a023404488a91e86012c1278f2f0076078c7838e4701ce077c84741f583c63c1c723824f1e5e00ec042808d011222a47a181f504ae3ddc1178f63063a39c422882d107311146223871c8733039c7a1804b211d0e3e0a5844d0bb242ba1a5d34f1d510c760738f4301264c8441f887d2491085e3118f748417024476a81031d51024607e8ea9029e02440c083a1030a391c7388f7301c2082c220845d08ae11447b78f671ed2051c41c420b80a2023c240822f120a3d62048cea90122051c0a28f6f1eb2117410b40919d523bac08281e3029e01440488f5915123ddc10b845d0415085e07e80510901082e7b7844d1d52023422b84511ece3da408c8847109a22e445985872a22082c27a838f0c720b82105c137005e0d4410540919dd6085c427889b0122117422f8f6f242e3dda048ceeb042e211c45c81e301fa053c028811d1b6e023c0488f67063a0d2c27a8513105a3da218ec14f00a203f40478eeb042e213c44d831d1d5102460a7805101fa023c7758217109e226c7548091063b3dbc00492171e5e09447bb4091829e014407e808f1dd6085c423885f03c604746db83990696145428585131d523bac08281e300a204746db8fff09c6139c7b9856f10ae0c740b1809108d62c221a5d21f0e9a0d2a1ccc51109ce0d2a0b1ceeb1eea156c0b14217a4063aa210ac2990d12134208ec11d03e2077e1688f06823b1cec76a81df1dd6085c0da81f11e0e04747b785d3042a39c46c9886521264d545d28e46842f1cec76a811d1ede077c77581530a7a46d210ac53d267d077e0f88f070e763b5408e8f6f02a6174c10a8e71119a255c08e8f6f0e763b540a985d303e23c1c2cc85e91eea085473888cd045e3dcc2ad815d1b6e125c2d884ab093612844b98977160e3da40ef8f77088e42bc07387990e4e391a10ac0e326fd0476754852b0b323dcc39d8ed50ba604740a882151e0e17fc202839925de4c04082879a842b04742cc852b0e763b5402885d30be23dd45468f77089a085c27a92f70a6e3bac46c88d3064e068443f884906523d8c7a182370232004c10a9249054a341473842179eee113407e85991ee61cec76a85d31bd63bac9e081050ab64bdc42384f710be3da422882170352160a10bc151252600c4195845a823b047429585990ba6212443382171e0e17fc20281d6842f3d6423e8e470ba6214446d93bd1eee2134439873b1daa053c07a821708be258c52c822f04a23d0c797804b25da474c7b38277091a4f2a10bcf5908fa391c39d8ed50ba6214446d93bd1eee23a44268873108e217c033853709ea37ac775810501ea1cec76a814f0b323dcc2e9845f0be2258c52c8f7504a23d0c2ad85811e5e11ec10b8583955239c223ec5d310a2236c9de884910ce23a44268873106a11f403380e701c214dc7838e710be2126c7ba84f71ed111f67bb845f0b323dcc058873b1daa174c0eb8f07029e17c407e89630f4229647ba82511dd63d0c2ad8f2f0b024b4c2c192f308fa09fc64147a188be053c07e896314b209447a18f2f23a6060c01f479b89ea33ba3ccc0e701c6391c8f38e708f23074c1ff473b83e21cea3c2c1891dd51d3e0c88f5e8e8306347af473d8302391a39dcf070ba63aa439ac13d142e483a399c1df1eed1cbe9c28ea88e4f00140cc4471893639c2125c4f511a905067b78f7504963b5427c81411d51092e754810b03a61c9483d824b1ce211c43938e4725b6061c891911d28a51c9e3928f731ede176c0e985ff049639c4275814b01ce1c5423d8adb223a149c584424b9ede3dcc7ba85db0296038c125883b25dd1c967b78ea90e4e39c407187248e4f06ec0d98f75162e3b52392cf6f1ee61c9475481870bb6074c9a08ed5036a0ffa392cf731ede176c0a58e4701ce075c4329093163621a485081b31daa1f3438ec49b1ed11c6e754870b9b3a23722d0c0e3119a39c2238c1d3064e3aa47b78f750bb211c42d0442b88563aa2238c1871c8e10ae0738b128843062c201440581c6127c7384399888a0dfe24c8f6885a3050c754415983123dca09ccc0517ce15f45e4406d81f2123422b93cb292e01b4238926e80db36dc07c848d08ae4f2c13b837f0512108479782650016108c7b4840505a2022409c8ea9023a211c426884f117221cc44d91d31e8608b430d842b00da11147b78159068e3d62168c48d08ae108c01380f92796525c13b93af05a2179c1178f431eb207d41cc81fe8e034b6c24b837f23cd092e2eb8d92842f479c13b81f52655077e23d825504ae3d640a482511e5e092c7a181f51d521c049eb932b109209dc43391e71c8e039c10b81de8e03095412b8f590733) (ReplayFast.packedGroup 6 0x256222823500ba046c734814319c101b611a863a8077012c8924005800a0254783401f854620da002cea900da391c07382d1024a39c424f849b1eea3da40028ed50206140464f40058076001477581251ce2029424d8f69093e3dd40a08f6f01e6037408e845d00da391c073803705a2054c00f8127189d04960368e4705a2341a08ec1411ede01b472380e7000a3bac1688f73023a175c7ba932306963b5208ecea900da391c073803b05a200147758f7302823dbc0e9811d033e1cd476a9313001e2cac38a852708f630e2036c0051dd605047b7803b00da06247548f73024a3fdc9898ed5093e3dd42eb8734824b0014775803b1b6e01b40c48f73030e03b4941811d0f224c5415d8491161101b60368ea91ee639c407182d1024a4ed47ba4125800a3bac75481411ede4c8c76a8e7101c61c2a036c785000b05740a08f6f00760b440e9811d1b6e049407380e31c8e39c422e8497250601b40ac8199000a126c7b38ea923ce3da423d930482b3123c380901a828305647758ea9028210140b14159834605640c68ea9028210140b285db26821e441938ed48347063472381411d52127c7388093034606943908ed4834b0b4419383291ec63d0c1568cb0834700ec27a8a711daa126427d8f68831b318c0b2cea902ca391c0738b130bb63dcc0c58eeb0146059472380e705a24d220b2c16503a6064c0c38f730bb616520b2c49f0281058e0a080a3108e424c24f8ccc828300ec0b284f51eea13e476a85d90a56074c0b18e47031a3bac53884210281058e7ba85d905a2059427b8f690346075c43388491d5214ac0b181890281068e071847082cb14ac7ba85d9023a00ec588816503463bac0c4842b1c8d068e75481050346019c85b41a39c063aa20c6cea9020a039c97741659eea00ec08e8f730282059c9b08eea8077078c783803b1daa04f49a38ea882c7028c775403b80763aa2065c4f711a900ee0658e7103823dd40f18f0702c6059401d8f6f0bb2076201dc1e31e0e00ec0a985a082cb058c0f188dd1e0d058e0f18f07019639c40d98a951dd5045e0df83fe8197078c78380cb1dd6058c0da81171da9058e0658eeb02c63b540db8f7503c63c1c75483ff0316061c7b98e470bae25d20b1c1e31e0e045e071871a81973aa40f18f070123050c68a406f827a477201dc09500de520c01d406f9d5200ec0378f6f029a032c77581a5036a06f40dc8f071daa3dd473884f90bb2038c7008a6c80df032c775803b00de391c0c08187293d01be03780910a2633b2048c0b1023a2dc43bc8091022e3b52048c0cb1dd600ec117809103663c1c5ce81fa822f04745b88779007608bc08f81630416045a0b1c1a31e0d045e76a813f26b9032e065849b00dd032e0658f07007605247388d151e0d032e01d809104163b54090885510924f547544095812233b2037c03b022e3bac0378f0701223b5408380cb10aa218404a8e4702c606bc0d88e711ec6025c0c681611ebd058e7b481171dd601bc783803b01223b5408380cb012a391c0c78f7310aa21847ba855b02c606b47b1818d02ca0dac7af409580763da40378f07022e3bac0488ed5027e06ec7ba8095034e3dca04ac0950c4506ee01d806f1e0e045c77580911daa041c0658859108206bc73880e123b5069e08b8eeb012a00dc01d8f6900de3c1c0488ed5020e032c42c885510c204fc09380e11ce206b47b181610e9d049e026822f024e1372065c09102423b52037c22f00763da40378e470196013409380e7006e53e2065c06f1c8e039c01b8117007605247758f69045e3dcc0d38e7126b6476c41f933301963dda0d3c06f1c8e039c08b8eeb034e364476a41a780de391c0738037022e00ec0a48eeb1ed2013411781c11eea175c847937d088e1cca037c1d300de00ec1a28ce51daa069c73891e7037e18ca0d3cf6901c601b47b3844300760524026822f19f1068e073871a822f045c6764127888a110c7b784e31ecd045e048803b068a2a72037c03b068a01bc0488117153a3baa08bc0911e0e00ec1a28117024b4d2c754403d809a00f422190ae822f024478380e31afe39c2037c06f1ee63da401d8ed5027e049478381271dd6041c0d181171ee9068e01d83451e0e049c77581a31ce2071420041a381c63b54333872e824f3c1c76a803b045e0224046811d0e4a049c7ba81bb1ce2038c0fd88630ef213d42ab41279e0e3dcc2eb85011a3a3622092c03b1daa04fc7b481271ce2068c77581a71eea1404092885910824d5439e41a3824e39c476a806f1ee611ec7b4803b020e025c0b181b11ec6048442a904d10c24e040b087411c8d058e738809700763b5409f8216824f00ec76a813f00de3dcc23d8f69035e068c7ba8eeb0a02041c092885510c2049c723806d1ece4c1475441279dd602540b14085820e0482037c03b010a3c1c0488ed5027e123c723847b1ed212247b38443080e077c775810700de038473881af1eea140409341df8076024476a813f045e068c73880e11f7a1592042c48f1c8e00dc7b4804d045e039c2448f67088617ac754406f845e01ba01dcf59049e095c0ef806d17563d9c0fa81e31e0e3ddc042808d011222a47a1811d05a6131423d803b1ed2101c20b931a80773d6412b81df00da093c0468085023a078c78382d320363dcc0fa8f2f007602244548f430096))) (q (q (ReplayFast.packedGroup 6 0x1dc03c81d9095a173c531849d12d902f63d984f500ea15ec05e8d69161a420c2e28047095a29aa05ec57b00aa01440fa8edf1dc2176c9bd852f017a3b320fac57b0f6607d428084fb1f761b7c02a805300ee01e42e2804714ce12b43368f4c83eb01540288fad0baa176c2978fb31e3602f62e28a6f0eca1d3405e899882130154028873880db07d453b8209159601b4545857b00aa3ec40288ee31542455c4a3881f02121e7c52d85a518450426545807500f22b1c0848a5b0aae2bf2084c07700f20424339866f0df21f1a084c05500a64f0c1738ab280db082456581f50b3a28ec550874915962a2c53b857b1542455c49e9075128623fc4a288c70c06256c027801b00aa014c028807700f211949cf90372222104c0708a5b0f3e416c5638ab30cde1d6c31c877f1a4204247a8813f00d908262cf875313ed07d688e807500ee01cc03c85c71321077e02a805300a23ed47a684fb1a410766313898682db0ebc0b68a1c838b1c5c26487dd207618a20dfd19713a506ee029804f28e505b60b683b5131d05b64c781e302d906e68cb89f28363465c07b41af930e12b44b641ad80aa014c55986e1230505b60b69490834f465c4b341a5839225c20d1c04f00a20794a6a419b8d4e32d20c6c4730ada0614a61400ba44613ac005851e82cb1d6493f851882c7086c7b58f6d0bae3bfa0a0c747232e3012093c0c716690496027805521f21d2a08ec58f1409046e9b38312820711cc88e87af08da16cc24540f781b2305c07b83710fbd036608180d917d9040e579811b11ee2ef40818bf90b4e15ec57981e3023a2f3c0928b87150a0ebc5ae82c70746031c46f859d0335049608e8bcf11ee2ef40818bf915e615ec2d3917916ba0e2c8e5893d1f9e4274092411d91ee2ef40818bf90b4e1ec4061903b075e304484e8b871372302a081c11d170e27ac57985b7078e2f7c60885ab0186040a08ec0f70daa07c42558bcf0b2e2f7c2da908881ef2bcc08e80f718e62ef208ed02b01ef03645f680f7182e049c08e8bcf0af205020acc8a112a61a02093c0f7182e049c0a0c80b17f1049e06c8bed023a2f3c23280f7182e1fe44048c19182204cc0938c028267169c471895310e2157a093c60301ee305c3fc8c191012304436686ab01b22fb423287a7118e243ca0e94b7090a1bcc12d889f16b9047607b8a0b182d03de07b80d917da15ec2be810317f103de57980f70237189c60c40f781ee078c1c58b5d071203645f6811d231e2e1c1d782610236169c2d58bf917be12ac5e784650d6a51048a98c0a823703645f6811b20e6057446f411d8daa463c5c3411b81b22fb4839903b179e031c7f840f795e6189c07b87b31026046c2568bce823703645f680f717f2306408d84650d6a274413c8bdf200e2e1a08dc0f715e605745fc811b182204743ff8c18823b03645f6811d0b4605742bd88df0fa642745c3812584d6302a08ec15d01b22fb44f580f717f2046c60887ff1832169c57987d30df62e1a08dc0d917da2fe42bd87b30dd62274409893d20ea3f5c957837717be0eb49b140f79002204460c8c110d9a03dc081c4ab179d03de06c8bed15e6165c2db8bde81b32ea457940c58a9a13aa050c0a101b1030682d91a5166e296205dd06f087902be3bb90b304563f1c371822704de10ec3b9896f026646da052c0c1015d02562ce80c4804f465c575402588ca0a3200dc0251cee006c07b8e72804b006c73980951cd200940c08e65004e025473480250206060400d8e73014a0f6c17f40a583c625a2013c36b07b639e2012ce1d1cba02940288e6300a639bc72e811b1cda0254734801b1ce60094013807700f24e1442688350412108c13b847b017603a408e40a580a2398c0298e6f1c3a046c04a80a51cd104761f88004814b015473f8e7b08860144731813b00364e14423884d10a222e445988db014a3a0427d8dab0a720b8492e8586814b015473f840708860144731801b1ce6014c73780750bf610a498d80a51d11046e13f8248812b0254081c10300a2398c0298e6f00ea01dc08d8e7b023a39741248277167d04760298e6f00a20474731411b80a639bc0288e630236047670e827f0492397208dce5d00a639bc0288e6300aa39fc03a807300ee01e41248277199211ec373409580aa39fc0298e6f00a2398c03a807300ee01e472e8095173a03ac002811d1cda092413b8b3f0236332208ec0551cfe01447318075004201dc1478aa3167e046e23d86e71cf502560288e631cba4e144268849007204f40e9801b1ce6015473f80531cde01745938e89023639b4187811d1046014c7378233000a006c73980551cfe00948e88e1d012a4f1c3c98e80823b015473f807500ee343422184451cf63a049068318823701447318e5d270a21344398039027a015473f80531cde01d403b805d046236ec26e8e1d08864ebc73d40f787ce39a400d8e7300a639bc0288e6307a20f9473c80f70009006e0288e6300361c8472e401b80a2398c02a8e7f0a023a1c27d8e8109ea01d42f48d6900a20d14029876b067e1cac3cb80551cfe014473184fb1d0201d427a85011d0e17a40528e7300ea35a43bc80531cde01447318e5d270a213c44d801a820742c473640a589ea13ec74087931ad1025622f822f012a08cc739800501fe05f473184fb08be03fc0be87211cc5) (ReplayFast.packedGroup 6 0x1dd4184831280e30d6c03881ac85af25144a982d7210902f61d782cb01790e3e28a876b1ad10496921826f02490dfe2d3805086ef162c574437186ca25ac64043658b4e009a1a9c57b0f690d2e2cc8fdc8657102c17c423d847a0b0218ec2450b090c6e17e8755079e0cac78c43198eee0f72187c5d318ca32442d28c7a859b04d41dd81e328f90aee07982ba84271d7c1d7943d12a6243c7e886a90e8a18fc14f941927fa05944028213059a11144d8422b8b5242a48ea909c814f1a6434880f3014d083662f892306b60ec41c8820d0802091c17f879d274e0364383822b110508361ad876b01fa083217fc153034d0be636a927a824b3f1c9f184390249040e30186af29e9005e00b8102815f005c05742eb802e1a6a173c0170ca10b8600b8692812b005c04a42d3802e1ac2168c01706a50af600b85b28547005c2b3428d802e136213fc017151109e600b8a9684db005c3304249802e19aa118c0171889089e00b86fa805b005c016421b802e12ea10bc0170901082e00b8bd28413005c17c41f5802e0f5a0e1c017038507ae00b847683bf005c20f41db802e103a0ecc01708d5072600b8874838b005c13641bf802e330a038c01700e106ee00b8a448373005c4d041af802e191a0d6c01703d5069e00b85ae8103005c04041a5802e4c3a0d1c0170fad05fe00b831a82db005c2f34155802e13fa055c0170155049e00b897e824b005c4b74109802e132a06cc0171295023e00b904e80f3005c49c4075802e24d2039c017125101b600b891480cb005c47a4055802e230201ac0170069014e00b808e809f005c1b240238a5e183a010c2110561006e35686bc802f008c00b80210ec201b40328053009e006c0d383bf057a0b2416d89ad00a31b3469e401b8046006c0f88051077e16ec9f64051803612d44c3402380460154028801b095612d40328017130e030c4b64051803612ac00b80210ec201b403281f1009e01444e18a370daa05b43f0894f20a201cc2dd81a3039229cc0ae8a0e80e701b44c74021804201544b8406d8fea006a02ac01b0b76006c0f8805480cb006c0f88021002e168c03285ab00aa25c2032c5a3003607c4039897900ab0eec9f6401b8042005c039807500da006c011c073037d006e00d8023185e06e200dc0790992005c3b080750af6049c8a48531118a23c42f080550b3a005c03a857b00460194027874b101a006c3a18d150126246481b86d1145d015603a857b002e13243b0914911e2178409385310a56008c0328055009e0144084880d00ee237c68a8e7d09f6398203cc07500e6008c61780650042005c5258a57147e42744a7881d10da291a03bc5a90fa2307c31040478d4e53f2011c021008e008c88e85c712e1008e00b8021008e294c3ac802314ae1d1452187d1009e014451f85a70af61fb463c914d1fc2293c2f0815d03a604942e881c7095a0eb40e24047808e01d68cb89d6808f011c0118abf232e0362023c04700e744742e381a6808f14bc00b85a90ec2011c2ee8cb711e623c433f86d50d9a41447e7890b0fba26dc53583ad0375011e2bb8047074e1a340ed874a808f055429780170b5201d4039807700f2011c2568a6b2a0a298a0aac017004215ec2bc8155008e12b429780170b522adca828a9882ab0e9c346864a824f2af42ee402180aa0144010842e804701cc03c81ac8043008c01081a502aa51ac2e5817f07261a3409385b5035e005c3e8879f1025049e03c85b5035e0554a3585cb00a6416c03b81270f3e19c42ce81d90d86009a0ecc05500a60b9c4c141af895a05562da874b035e172c0aa898e834b172c0d241af9012049a0d2c07300f216d40d281ad8ea20e9c84a86c10989069601385a3002e263c0aa847b249a1b0c0d78c790f3e262a0aac5a3002e014c4b685bf20b625e45968982824f43ec3a883a7212a1d2a092c04f00a2069205ec9f50a3101b62d485a7147d0196370805500a6460a00bc07500e601dc03c801700ca01b42f785fd13224fb403a807700e601e41dd899080db049405e84ad00d902f602a80bd00ca04945638a8b00a21d2c51d8c9508e629dc1d2842f14b5049600b815500ca06b454584ad024902f600b80bd101a019405e81ad151601cc03c84c5024b04946178aca824b019455d86a915421d24a7e8637123e2474477881d0c2a435c8ab886d082215dc53b8127232e494455640bd80ca2b1c2d18a8b002e01d4039805500a201dc03c806d10122b2c3a284ad147644242bf8947103e1774295852f14b614844c8406d80ca005c03980790fe61312032c01700aa013c36f87f910021ffc3fe81250ff6189c2e480271306261c4b8898f13161b0c4014017802e019400b807500e601dc03c806d0b762642036c0bd002e1664036807500e6013c028807700f242242ff8a5b0a96264456381a303921d1453b815d099226ac2558a3a817b005c03a807300ee01e40f2899080db3ffc565401780da512c00b86df00e601dc03c80bd21b607642628a0d15562adc52b8b0d03be2a620ecc0bd0c4e076c4c740bda1b602f452186df14fe0154027807700f21fec52f81d9215a12b45418b0d14f6077e336863703bd07665218075021235a46208026817b436c05e862712e102f602a804f017a1fec0288ee300aa3ec428084fb0bba23cc40e91571f7e01d40848b0d00e6)) (q (ReplayFast.packedGroup 6 0x1745ff8f5f04e63e7c12182c081233c4401d80291f2a176c7cd85d3002a06dc2b484fd077a1742014c03b0ba6005478881af02a64c8c04881c1094a4bfc28b8f91005203747bd804d1e223acc0a180391bbe06640ca84e325064b6c7c784a32336110c2e88bff22b613bc7af40dd812207049918ddf075213940cc4091a6463bbc7888e7701223aca034c4530f261e1c1948323081a484201dcf11035e3acc5898f10802b3c440d784f50a22146c7ca8f91029601342228eb30072005401d8e4d01ba01a40bd40dd9f2a11140268f110296174c2ed8f9b01ba127c07c8e7708f612249c08f8f106622c40aa40f99ef63acc01c8f9504e63e7ca24824311ad00ee00a8f7b1d6600e42888f950a363e44222804d1e22052c0d7803b0ba6176c24f8f9b1cee123c0c48eef17fe3d7c1398f9f277e4cd201dcf95088a092c78840159d6614447ca851b1f221114788814b09ea00ec29b90b711a200549b9403b9bbe172c1d487550076054475985111f2a146c7c88445009a3c440d785db01f23e6c0b6848f03123e7c7778105022e001412094e6822f054407c816d1f3e3acc0ee823d1e6900ee72681511d6600e42888f950a363e442228f11029606bc193849f1f1a0ca473b8f4901264c8434e883f1ebe00ec076c0d91f3d03767888f7b000a08fc0a480eb019742340ea409d888a17647c884991f3900f604e80ed0432037424d849f1f223e7401e81a91d664cec76e403d840600148f380ed013a08642508ddf092e0a2479a823909363e4424f8f9d01ba3c440758257049e3e3c06585d3007a04f408b8edc81971bdc0658f9484af001478880eb093e3e7425082770dd6525c0658f9514ea33fc7bd40cb8bb21114065424f81da127c2aa866501da155404e821901ba080c2f98a4903310866101800523ce03b410c86bf09363e4406d849f1f3a093c2aa92290b3200c47cd82571e2242242ff80eb27e23acc91b8edc84af174c0c085fb1d663bbc7ca844509ee4bda127c21923ce1afc0768f8f049e3c440c784eb0bf62e4a127c2190406001404e90091e6a08e48f386bf093e3e7406d849b1f22093c01386f70bb23e52127c00501d6174c01e821d82863aca10cd1e704c6377c1924203a3ce377c10142019bbe03ac0718f5f1cee08048f38203850e0a4c192420181c639dc2478f9b0bae127c7ce41f981c206920d7c0e3034b127c73b41a3888a11247c884091f1d05f602583f107b6001401f82a71f19055620384430829046e22f84af00a502e624485992455006644693268017133400540079a36001c91c8d32800f00646c680b902a2001c11b82331bae03646d040078172001c12786090c0a00646c6821910f2219468d811b1b9a115c4b1817d1ac203e44fd8cda800f182430280191b1a086443d886f0236373405c8151000e374c3018d79040209dc0aa844d1bae036412b8da1167e09ec66d41558c12181400c8d8d043221ec43786031af2080405c8881121a21fc68d8039023637340a8804b076a209406f81af1bae195c16781a28237346c0038dd3089202e41938dcb003236341da86090c0a046c45a88b710fe214410c821d04660a941568da119f603c487983c6817300646c680071ba618243028db9046a086443d88af017206946e640b99b7200646c682350c12181410c887b10de346c0fc8d79233e001c6e98881121a05546eb8849209a0ed493892b104ee00cc937847b018e046466d800d017107e63048603040507de12a808e834b181c30189cc80330ca46dc80071ba6346c8cf8019112a24240aa8dd703ee16246bc41558c0a180c3bd8243089a196200ccd1b1b72180c424886f00320c846bc411b8c0e180c20c40079a36331400384e709c20c8c08d400782aa358468d86090c0a180c6e68007065207e46c681a5043221ec42488af2736161c08092411ba1001e6e680071a36046e6dc8905198a08d411d8d8d1af20cbc19b811a800f054c087850b27e207e46dc8007045e08fc0d38da0800f142c08793f103f2137c398873f0e5205546b08d1b0072054c1da86070c060aa420c88af116e2144051939b1a96001c0d9882301c633ea154c6090896110c6eb8dd101b2297424d8da10c4a33ec6c695290552205c6a541f982aa358468d86090c0e181430183270652372c6c681a5043221ec43e8849115e20fc051939b0832352c006806703664c8467d41a58466068e6d083f31bb50556662815522320e749714155876a3314304860303f2375c0d18da1062622dc0aa8dcd09ce13840d283231af236946dc82032a06400a189c1f91bae346c662860310a221dc1ee8d4b1bd6142c1898dcd09ce06941918d79003236e2189c10b034249046e88deb09ea181c302815508864c1a0fcc3d71a360c4c6e68155115a22dc42883dd1172352c0fc8dea87bb0ed49014313998a182430284e709c20c8c6dc824304323634197833706250f5e68d83b5198a180c43d8881109221bc45788c302aa373427384e1064636e400c8d79034a375c0fc8deb078f480c6a541f98c0e181427a85131ba2111c21641a588b2068c958927104a200cc0fc81a5196649ba0aac1530c0e180c20c841b0b0e1104225847b1ba2375c2fd80fd2746144c0aa921e876b0ed46b081431a350ed61da83f51bb50ed66dc81451a350ade15b93ba87330be44188560835b) (q (ReplayFast.packedGroup 6 0xb9a00cc3f723160fc400c83df188e02640f180fb03da014c01f807b07be0fc40f1803f07ee465c00c809901f607b4029833903e201741908061089e289c27e8a3900d1018621980d924cd01761fb8fff232e0f7c1f883eb0032026402e81e300c2000a03dc185122d018616d8cd480bb09c41e2830a8033078c8cb801907ee0fac04d4019a32e0b6c04b807b07ee017404883f107be01841f5809115c62bd42bf801915c9018613b8af7013a018204bc1f1004d01867c08fa11de2063c75a8e4f27aa5154426883500c101ee0a783eb01220fc41ef91a1012e0b6c1748073029e44e4053814f227237ac03d946d068501ee07d8185030208b421a853f064213ac03d81f70c55029e0c2803d06761cfc48b40a395ee027657183af15a9026e001805d0122335204bc3f707d6000c02e809123423352048c14f07d603ec1f883df04e2078ca2d83c524ea0c146f591390676091c67894510cbe08b2034cef51d823e240048f3a80cf133429f8435076501761fb8ffe80b3078c013403f8e521cdc39f8731099a0edc19e403d8e46158a01cc7fd21e900662ce80c7007200ec01e824504a245e41b482e9114614a434790770d3e0af405386c50926023401b819f03e206740fa811100320ef418e40199b4600648e6403d8b3a031c01c803b007a41dc2548072807b031c362859d0d420a14249819f26d2082201dc0c70532501422b8072807307b4a9b4037818e0b4a014c4a1057500562308a588007000c76e92391d6500464578154800700e475980031e2200a47ca814b006e00449d98e76802300a400180150cca03cc01480110006005401d858f0b3a00f40ca85f9078a43ca01dc4eb005a067c9119081241100e601480031e22039c0718e4d1cee00f4246848f09d500a60018f11002200e422e8ab5005200dc02c81d71d66219c4248865212600dc00880031e224bbc051800d1dde033499f8e768073153c01b801100063c446ef803b06521e4c027878b1e923e7c06f8069009608dc7c88eb3088e00e42a2403b8ed61de40018f111ef6018c7af874d02a605fa01bc01100063c4400a8f9d1bbe174c2eb85d91f363e5422e8153156a1d3426f838f064600ec7bd4011802a00dc7ce80031e2200447ca85d9026a009a008c54102a600dc0018f11002a016400880eb01ce038c01f8f5f1c9a39dc86d80bb01b2080c7cf84ad15210166001821d1e2100462898f9109ea000c78880151f3a00442eb8f9b09c63acc7c7882d246222ea008c5131f2200dc27a802702a6000c788801103ae3e6c43284e3117220b47c7403f81ce0804726403b8ef2054c0018f1102fe018c002403780060054844402981d6039c0718f5f1c9a39dc25582028023000c78880151f3a075c432886b212623ac2d6855b1dde06d40d98f8d1cee0044068844705560172001c01501fa00ec0f380591dde07c427a80291f2a053c7ce8eb302e2051c0828053045e00fc08c8067109a212c0c7859d298239349d190db006e2c8c0368533000a0b640748e770006126c7c84037835200dc73b4067a16e167422481a324523e3a01fceb31dde3e547ce8f9b0baa00fa02cc1f100523e5400a8f9d034206147cd85d5004d00fe9e08851001623a423d8580807707c40f19293021e37ac00a8f9d11c2530c51c4037907e4d52014c1f1002a00a42858f9d026a00dc07a8181031e059c4d48eef1f36156c75985131f2211744b182171ef6002479a824504a23d247cf861d163d00de75980290a16377c01b8f9b00763bbc22e896306ae3dec0048f35049a0fec272832c807700dc0c28f9a806f39340148577033a3fdc2bb8029026a009c1d08e7726b6117423d8d3b28f64e8a014c14f002a37ac014813703523acc1e68f9d006e03d40938b7123de446451e40379dde39dc72680e103c2041473b812723b62dc441f835d109604640a28f7a805337ac777814f002a3e746ef810f1d6600a40f1831b006e03bc540919b031a28e201bce4d1cee4d547268e7701c200bc41f883d006e41347bd92d307e209dc103803e8053043c00a8f9d03c600a201bc84b02024b82014cdeb11c2063c2b78a38802b377c00a81ab029e00a401b85ed25fe14446b4838f021a02a201bc037007607e4726403b802a00a47bd803b006e3bbc759810500b23d7c0a7857301b23cd4a248cf680b33acc02c80670602069201bcf95006e393401d8eef1d6604140148f7b029a12647c8804d088a20a411f823b1ebe15cc79a4037806e12647c8403780523dec7ca814d088a00dc026809109ba213401d8eef24063aca048c0291ef600540a7823f048601760768f5e807700a47bd8015029e37ac991851b1f2a3acc7c88039009a11140c08e4d074239dc07080fd136208bc121805308be3e7a014c01506523d241ed8f8d093e39dc0148eef012e0ab400a81ab0076033c41f887d00ba377c1d48eb304fe3e7c351884727824de47ca8f910bda1e2c55c403b81ca00ea02ec015046600ee1f88f5e8053127c73b80150356377c1d4814f0a2e37ac99181810a360ca47ca8eb31f223d240a384451c9a038429d87231bbe0fc41ab817d000a026c13b820e802b3c4400a80291f2a00eca9c83271dde3e3424f814b1cee025c65882ad06523d2201dc0911dde3dec788803b0ba600a47ca85db1f3602740a581af1d66065401c849f091e) (ReplayFast.packedGroup 6 0x7c407e812284fb07c41f183d5003200540f180fd033a163c2e88a3908cd048e51094c114723e2200ac1f101fa06146f580150246487c22c87950c7a0cfa091c779002a37ac0f8818107aa0f8c0f7801901fa184c0028003064e03a413e82eb02463a5476c8cd72559048e0028003064e184c0918f47111e39cc98c9191286a2e4a091c27d01d2048c00f8ea3111e39741a6931911320a94a8343279c524cbc72542eb83de0bac1f183d500060ec40f1827a802b07bc0ab801507c60ccc0a692e285d703f40ab83e307aa0bac5c7413b827e04ec75540fd81fa117410b43238eea18aa03fc3a300fd0c762c7843e8637465c0d743138ed2315429e84cd0ed2542421884b7009d0c368cb8ae48617168c0b343098536118404c43058b1e365a180c8e712920d4a17ec47309a90b9e11e857d0afe2f9216cce9d1c7a4d4c734410d85e20b9408642d383c22dfc5db8bfd150a2d5a086c3bb096a0bcc25982d900324a9c08682d285b30bd425980530e0e00641e983e502522ebc0b4816b031608b62568339045254b4623822d09e200ce019922885a709643848002814316ac050422b8e8e18e411542d1875a0d1403041ed8b4e16a40f6428186a20e7c1408bac859f09841d786d521710b0e828881d06a50b062ce8116857b01d420042bb8e922ee2020c4650afa239402042ad8c6e2754821859a855703d431442a982de052a07ac5cb028d01762a8854f00e60d6c1dc8b6b042a072407a805c8513465c5d841bd8b4e15ec36c419988ba487a0cbc801178104062cc819680ff066403f81f10b3217fc25e84c302020a244bd4199855216640f88199033e01fc0de84bd0bfe1c1417081092762100a03fc59903e251dc25e807e855316640f880830a9a17fc25e8199125606f4a3b414f9472053a153c5a30cca026c1b28292852b0e7c57b4293a32e2bda145c30507010a26266922309d62d6420483270a49033e8ab915518d9030606080ce828303040a04139818204e2143c0c106c509fe0608b6c84f7030466a427381823fa2138c0c10c3109660608a4c84af030467a425181821732127c0c11a11092e0608770847f030442e423d81820a5211cc0c10fc508de0608c9284670304a55421f818243a210ec0c113d9086606089f0841f0304409420981823262103c0c11745080e0608b88840303045cd41f98182309a0fbc0c1177d07d60608c3083db030463341eb818232320f3c0c1182507860608bfa83bb030458141d7818231d20e0c0c1197d06fe0608cc0837303045ba41b58182306a0d7c0c115e906b60608be0835703045f741a981822d7a0d2c0c11819068e0608bd0834303045b2418d8182321a0c4c0c1174d05f60608c0482f70304637416d8a9a15240394167834e17fa0aac8010b71054672c86411d0d013631a938913f9012602680490a11053e2e88f22829b02a4625804e8287054c0a1414b8b1e0e14184830703d5051e09a8a2c828b181436889a281831fd406041438ed60f3a09ec6cd05161bb206ac41124be23f437a40a582d60354052413787724602098c35105fa1dd41dc940c822f031c1d1819c821f19a43b6862c81f31b3ca8040c1872a0e9ca578117232e04f4060813101f22eec40a8953121e1a345d8860d177103e68cb94ed295e04f40608117026230bc3a8868d09e6167c35280f915ca1e942bc846515e22bb456686cd0266097ca0e40f98b4e1d640f180f9179a30045ad84650c0632745c280ab021d03e62d383bb03c6066c07c8bc8822f52bc8cb813d018204c4a7681430d1a13cc3528beb176a2f9c5aa8bc50d9a1d1c3249269017a2ba409b8b7d022e02ac5ea4143a32e164c09880c10eb22bc4576868d0b1a1b3457286490b460c343ec413da32e04f43a883a7212a2fda09ec59f074e0304a75868d0ea204c48cb8bf316d2192409e814311de247ca6641438c921d64a5a8937121e533209ec4cf099a2f9432e8bd6821f1f4465d802c81f315e42d387d101f2310c208852b021d04de3ac891f123623fc7e7877d0baa5222060d1972a3a0e9c98b8bfd2a3a465c60391972a3a53b45b0813d026204dc1ca951d232e2f043d4859f0ea230bc12f814324be10440608be3074a496c5f840c18d561bac7fb913d17e2150c29f84650182279430841438c9223bc480891f126e26944ea83cb1716303c8378be2827b087c8cb951d182904de1d3868d2a3a277a098cc2f0361049e34a949a80f304c437481bf0586144c28e826f00f101a637480688233018c7c241178b5214bc621410fa27a00b2086c36106be014a080c4b50ba103ee2e584c681f311942bc847f026503ce4a18951229503be183946681db1ddc8eb833c81cb311c0d640e1839a009a06fc5430a7e01b206ec07507f103460978034819f204c00140cd8d66361a011c9470b4a008a053c5cb017502863b084c9229224f43e086750cee44da02fc80d00bd02768da81948137465c5744087801e081202fc09b01421b7430083b9007e0d6c16894790372021c260805f04b2233204dcc2f041a512c04d82d1013a3422050c6870772154a04ec80d007e24fa04dc3a3101a0d6c3b5803f080606e4054404b809a012c7a540998e562c8204bc7a913f102460a9838e80f71d1c62b4069815a0282030c3fb00320ff202bcc4700ad01762a7855100a500fe1ad880d0ed6))))) (q (q (q (ReplayFast.packedGroup 6 0x11635486ad074606e201cc00b00120e2401c80450042232c2e585c700ee19fc3658c8f195631dc2bd806d21ad01de164800b0012168c1f683e507a61bbc03b839f181d01de31a879d0a56026431b8c7119121d8c845811f253d01b6812890a808b0b2401c800b03821b2c13986ee8073002c48e8021005f0e7c0da4021903a002c1c490d7073e301a00fc00b0012168c1c4802706360084017801f0072247440e90d7167100e60058b41164a0c6c35482c90dde18dc59c401f87da007c0d8831b071200242d1800b004e008401786a907ca0b2401c8945127a243c7e783ab00ee427431a8b150a821e7201cc31b0712435c1cf8aec805f0dec5a1909d129e207486b8b3280430c6c01086a90d5e2cca010c02107da007c0d8831b004e0b241c4802f0072011486b839315f501164a2893d121e3f3c1d58c1f0c6a46941068af880730e4c57f402f80420c6c1c4807d005e1d2456c813115d900be1c48021063601f430d802705921ef44a2893d121e3f3c1cf8af10756307c31a834115ad00860058294803f0c6c00483930746002c01385a305920e243a2801f005e2d0c5698b050d52546c12f89451286221447f828300421b3c570834120de18d48548b1880431d14a8d8945121e222464d94cf0c6a4d6c1a085f500422b82017c3890012168c3a28759070e0e7c578401f8e8a007c1bd8b4315a21d6c368929a803f2c94354864d27162d02005c3ed231500261f683d30fe20fb400c800b003e00e40228009040a064c363802f1e463bd44968ec080130fb4005801f007200240178d5302a601b2022c18b040a4c4c6a9802fa23a0b7a004c0390016007c00482df08e654ec00f800b007201141f68019005d002601c800b008a007c1f68019001200be98980b880130fb476083e51f120f4c77a800907460e7c79d92ab049a03249e48c3523d200bc3ba900f03624fc4045909120b101161e983ed003200e400583e506720114766814f08e602140c382b705b102162ba81c3272101161e983e5188e0fb400c801f008a0214102942502b6064c0d880d9013e176482c408587da00e4022800b010a264c51c8d52810b0f4c1f283ed0072011419c824700160e8c0c9805b01fe2e4c17a847b279e0a9451c8150808b0fb400c8039003e002c05c804505be354a022c0ff221e2e4a01cc01907a601140e5913b003e0fb41f2803905ca0bc40c580df0e0e05a41164039812200641e980450396061c0e780f100160e8c1f683e5031611745c980b501b211a40428557153e15b43bc8099045e328c6b2803903f6039c51e8e58812300641e980450396007c1f680b8808b002c00f83ed0032011404880b983160812048c15301fe35a406c809102990116094801907a6073403680f1003e002c1f683e501720c1c022805b23d203f42ab8d9f0409011616d804500e502e6097806d00ca00641e981cd01e2007c00583ed07ca03f4678803d01da155c10280b90936035c0ed40fd80320f4c09181cc80db12cc03640df834e081201cca3d1f11007e013801f05de0e4c086401f81be0fb41f283d3004e0e4c1d1839f0072007c07e812381b6011207ec019057a0b4a076c9dd0ed65094184830281bf009c06f815301da0f4c00c81cf074602d2076c2ef07260386086802681bf0f9400c9411004d02d606d8a64801702d4013800b07a60f946a4400b803202d41e9800b01c203c41f2853f0a8633c42fb8026816b0bf41f683e507a6006405a80df01da003c00a8fa301fa14fc15e8393151d03f62a180ed81be0fb400c820501da16744f740ed81da05c403a40ed87da006405a82fd07ca03b406c879d054e41640d840ed9952037e1f283d301be05c4036812d01d902d600c83d3016a02fe0c59064816b00641f6820507ca0f4c1d180df010a091c2fb408581fe0bd417f8682801702140c580df095a002a042c039004e06cc00f403987ca0f4c00c8027039e0e8c02d8338803f00641e980e107da0f941d18393031605ac01c8085021a299400f876b168e1d340bf408580320f4c07082e5074605ac0c5803907da0f941e9801902520a8c00f845d072d007e09481b3036e35a400c801f09d6021407f8cf0810b28c420e8225016900e60db80190366353200fd22320f654a200ac371168500060f881e3007200041f7819103060c145108a391c2e078c0f8815708ba000490f874d03de0fbc00a8143017d00060f8845d243e1d340f78039002a078c07e80610f062034985859d00022a9c5308a2106e605dc0ef400183e2055c22e921f01fa0054030880d03de4c2c2ce8053045e1d343bc803903c600640918a39031e050c0008eb11ef23b6c14b801e8003078c01c81f108ba487c0ab81ef00a62034985859d024628e423d822f0ef2006407e80011d563a94748813b069a224c44a8853209a06647138181010a3a5a000c1e3007207c422e921f02ae07bc029880d261616740918a3908f61e341178779002a006407e834f1efe3b5c7aa8f87270a211c426885f106a22cc0cc8e49030248247768f8302c2112c000419981d230da0c7cdb11a4a31a46e141238e9a136a01cc1f10072153c0cc40398f5a00540f181f101fa487c3f787fd0eca1d3401c8373120d00561de92e30ef200541f181e303e20064002827d031e048c5108c69298228e4760412384fa063c00a83e303c6) (ReplayFast.packedGroup 6 0xf0456e86d3009a2cea04cc6e50ede1eb40398559007e545457f838b15e22b443aa859d0d8a044c08b409380e600fc4368b3281230e2401f80730af641d47e7904b058e05741b583ad05162bfa042c03f0e922cca030c06f0c4e0182040c57b2959018604080730ab20c3c01f857b03c6018463d808518ba1674656886d127a41d4957815d090e3052042c073007e440c3a48cac80c302040398559061e00fc2bd8085229e0244619903b0fb2427436a80610f110246039803f010215ec042914f03c6156418786290b3a033c49e9075209605742438bdc810b00fc3a49197180102068cb8bf680ef0e8c006407380e6465c5f54073975201be8cb8af080c309ac5cc400d88060034030404d8b9202ea019c3b907460b6c0198214808b16eca87403fa32e079a019c18104e100ae94586ff062d00a601391550af6026a011c7590361004e17782e505e20064009800907da0b8425e85990e061bf408485ff00460e4c06284ed092a02b418f803304e9008e009800900320b8437e8703097a0bbc2cc810109da12fa009c4b305e6003400c8217254d00361de83d307c20eb400c8003002600341dd83b10046468413d8af705da0bbc147809d032a3364045815d0aee166401381af00522ba416f8a08805316642c884c48047003409683bb066a0ec41dc833107a60f8400183bd075a0b248cb827b15ee0bbc03981af12ca008c8c981b080471d64578896115c62b5435482131a8e2bbc31a84350c61003601f801300560a3c13b801907c2008c6d480291226003471e81151cd100361478277138221940068fbd1c3900a6009802b05220a3c1f08045009a039c67583bb005101361f080130056006414282911ae20c92022cdcf007e004c015828f04ee008c1f08019008a38f4774810725a631fc0904045808a3644718404593820036433904d10ca214c059800d024100fe009802b051e09dc00c83e1004636a47668e2f01ce0754433904d01664b540498ec71b9e398a015c02307c200fc00c8ecd005638bc0738da903aa219c42480451a0e398a022cdcf1d8e4f5474a403f80264034011803f046a090c1dc83e1274e3d4201fc03f005600641f080231b52011448980ca808b008c1f08dcf068e224c44b885310d201bc8098e30807f00641f0801300460f4c1ec803f046a3bf48cf92aa807f00641f0802310b63a72015c01307a60f6486890fd0056020455140398dd62652009c3e100260f4c00183bb07620c5c13d40138072008c009827707c2011201cc3310046004c0a4827707c233f401c89051d41004e13b802307c200640098331007d004e01183e100323b3409f8efb047609dc1a38893112a214c43781ff00260482022c149008a08ec1a38893112a214c43781ff002648fc0908e94808b3b3c91c8ea080730d1c44a884910de00e201fcefb1dfa3a7416a91d2807307fc8e9801325c23a8a011c3bb07c20f6400c8f0b0046392c01c8e7301c62b0c756403985724b6a011c3d907c202c41e980190072008c0ca403987c20f6400c8f0b19e6341a011cdcf1ce5008603080090801007e375820e801715c43dd40098012007c01f802280130e4c00f82e505de002c1cf824f073e008401c80450726007c17282ef001600242d183e507a60b241c4804d0352097c119875905f2094c1d789510e3e0bdc32287db206a08440d683390a5e50c2026c04d00ee15c403e40778e8a172c5a6929d0b8e2d3a026c7450b46182c49e8fcf1fae1a042e58a850e8a171c5be929d152500e61c98039003d01161c98021003e00241c4839f0b4600fc17782e50bca1b5402685cb008901365678b0128c60772022c1f705ca179436a85a3007e187c3ec894f103a0bbc15d8c3c80430e24005801f05de00fc010839f184a30f4022894311fe1f6c00485a307a600645fe80f715ee2f8c3ae852f2152013421291e10a0e2fc408f816f0936071a022c00b073e00242e58af680730bbc070402f8eee2942010c00b005d007e0058039005e008400f81b080470e7c07b401f8712002c010801f0072008c3a2951b128e00242e385cb0b460e7c5fe8be317e214bc2bd860e804700240058389182232840df874507462dcc30585cb0b8e31ec648857b004500e60048021003e00e42e58045073e2fda022c0090746002c60880450b8e1d143ac85a307120e4c1cf8257238224f47e7909d0fb21e2436a826b04fe4a745d04039801200841c483a3073e1b342d180390d524e2c07b403981ee168c164803900db19240be4039836252244a9890f07561ab40d44021803e0fb41f283d30042150414d903480430f941f68009003e008401c83a3073e01b42d182c9010a18d46978076810b0fb41f2876b015101de36683ab12363f3c3ec8761035901b62d1838900da546c3869085129e41442e390d70b4627141a98be680db1aa42d182c9128a24f44878fcf0756421431a8757015100e601c8045873e079a01cc3ed003e008410680090b460f941e9838907460e7c5fb8bbb16b62a145c282e3007230243af86d112820aa412b40398ed60d0456f917f21ba09b2010c00b00420e7c5fe4021803e00e43b3806d073e002c0da800b008a00241f683e505920e24010891d010a24f483a8076810b435c60340778b96171c5f18bf10af6242c054867f27c101b60058a188073002c50c800b0072)) (q (ReplayFast.packedGroup 6 0x4c319810d075e465c0198629015a4a74037894f103a03a4305854702022d2a037c6290b52043402e8011075a0a240139197015a4a741d7909d00de2ea45ca406f8026040462691af01f901761448011004e0ebc086919700de0174155406f86b600ca02ec027232e0aa411e810d014231244cf805e80670a2401984828023004402e862901ea009a008c10d00de01fc8cb8bc701ee2f2c8dd895312a224047e888ff00f614d45e486af071a542c8948349226a004444a407ba32e01bc03f8bcb01ee46ec4a888ff00f62f2203fc05d0c5201fc2e5802680ff0174083406f80ba18a43bb85a300fe048c5fc806f0176314a037c4cd20ba254c4a88fd111fe01bc628412380ba18a42d38027291a20645e2407f8b4601743148147004d017602e85a30b5616a488e8c4880bb465c08682b5021a0a243b087dd129e0dd45a881230e9a1dac090929d178a1ebc18a814b0552447417b815d00fe0dcc33c832b071201745bc4123821a1d843ee812112a223fc8cb80f7015a42a494e8635178a288c0b9817704520e345e44121a32e2f1a08ecfdb1789045e8c78026822b2ea401341138eb216a42978c1f12a2255447f881f0f020d1400681d30bc5043e0f1898480ef07c4407835b00ed04368cb81a282130e8ca5d8026820f02ec31440f184020de40fc40eba0d6009a074c0ad0f7903760d18017035103662ce80c703c6336206ac627004d02be3a3817c813f0aec0de408183c6009a035c4d300d5011e1df80dc802f005c00cc59d018e33641d1859d018e0064659811704ca09a404f4017808e12ac00b8be70102028e0138627003d020607b804722f22e0404087cb0c6a12ac5f9817d0b3a031c23d857b195e126c93340818d9e011c0408c0702fa1aa407b80730b3a12ac5f983bd0dda247c48e88ff103a42a43dd8bd90af617045f34081808e05f43548267177203dc8bc8b81075e04f2023c0f700e6167432486a70746028c02381fd0c2e23ec4808fcf126e45e4255801f015e2e2c0408c96815f1464168829c808f03dc039859d014603dc32486a703fa185c477891f0642325c02386f50d921b3c1648107286a501c5c140a38c92031c14c94050592035204dc019033d020636780ca808703a40758e3c807f072c01340338faa2de2014c5cf0b7600b2013c02703e200a40198155004d00ce149802709560c340138fdb0136009c019880f03620c6c3a280290d9a1aa48ec952f128a243c37686490a1d00ce0138fdb03e2465c01985a321120dda019c029232e0c6c0618ae88053037c013d197004e00cc57b4027a2c60c6c06c83bd008606c43a280270052251c40f884326c6168c8cb8ae901022b9a019d197007e00cc0bc8ae8806700fc0198ad50daa02bc1c48027063615ec1b28391237e2b340ae9534807f00cc56a802706361f44571824f014603c4574857b06ca1ec41cc803f15c903c618d80af00661f440518027049e2b8c56a810901e215fc00b8ae48213098436a831b0f461c3438787130f6e50f44a9894f12423fb4231811d214d03c618d80f100be03dc342894f103a455c57640f186361ae42918ae70d762bba019c0af00662bbc0849513015d00ce36880af004e0c6c019894f103a03c413d917915ca166c57640f1815e0e24013831b070607140ae86a502f22ba42bd8365104100ce36880af0712009c3e8909d0d2e0d945738ae91fe60f1413d8263006603c2057c0270636043407b810f15da1abc86b8945127a243c7e783b900be1b3460f8ae7015e011c577410f95aa017c576831b0d5201f457186d50e92435c464894515ce243c1c88acd134a18d431b850c821b0c6c0868ad50daa043c3578aec821b0434009875906361d1408987bd021e250c36888ff15de0ee4092411386361ad435b8ae522f22b32087c75906361d1494c85a306ca4474574410d8eb20c6c3a28779004e1f4435480c10d9a06f41c388c915d2168c17e8ae682134b6413d407f899e0c72019c6eb0065005603f80148027004c00a409181220052083c6eb021d030637580c080bf017c00a41018462005207ec2270029015e375805681f31bac5a340f1894e0052076c21b0029039e375827081cb1bac53240e38dd628c202dc6eb00b5038616e801481bf12d400a40d9a8960052067c6eb2455032e25680148193203400a40c58dae005205cc6eb098902d625c8014816712cc00a40b190220052056c74501ed02a63a28202813f1d340c287c3000209e204ec72d01c900ee1d1803a81331aac1bf40938d5603e2048c0130e3101ce3a2814080df1d1c15f40618afa0a82027c6ab24c500fe0ae82c0802b005401f85b700dd00fe0278a07007e465c5ee403f80c200fc60880910e8a01cc8ec919717990246255801480c30054407806f03ca16ec1a5404f80de16f400a404d896e12c4027800c802b005402694d700c10136048804d00c200545fb8c1500e600fc60887450af61d642d38fe102ba0b32048c061099a0134107801509ea04d43278318810b172c3bb867c809b018407a8014806f0e8c01b401580c201cc2ac804d289a0052026c03f00e6009c02682c3129e15ec03080850f7e24f483a944d16860b1c84e904b075a2cec0ae809120de2d12048c3930515013601f8073004e15ec0308093128a24f483a80911686026458586b52176545457f836d26c6) (ReplayFast.packedGroup 6 0x3e01380a3000a007c003875901d6016436680010d560264a6780511236168c7e792250a3207d4006c3af040d00160759197000a08fc00686350c7e001c366800103ee06a40d28341017a080a006c059000a004400391970002009c934891b1f9e522440a85a3244a06aa002d1970146001c01381e30b3a3164039800d0182002400280410086003c8804043814601640038001004e078c2d1808703d901060008635049619241a08238801b028c0758059000e000401381e307120a1c00685a7068a01b4880400f868a26ba003c0150003465c02180010202045c02040018d9e012c02083a30362009c0078fdb006e010c000893d07761d1435481e30b3216dc25580110afa1194003806704c2025c030836b1bc5019e2cc8197021a00341ff81f3220a0d5c18540078006001c04b81968097003c7ed804300890106021800f1fb60104022d19701f901068cb804301d2003c01b8043232e047401380410362003c01b8043232e3f6c0008945121e040404489a4800335d462d8001232e0472000d197000200442be80fc8087010c49e8fcf008a521c0d8804b0c7e192431a802700ce0d040558c6a80cf010c49e8fcf008a521c0d88519001e00dc01391970b6e048a022c1b10096192400780371fb630b435481b10096003c0228fdb00ce192403e8b9e80cf06c4025863f0c9218d40078fdb06823212022c04b001e1aa4021894311fe06c43a28945121e0e240138fdb127a3f3c28c83ad03c641a48cb8037050e019c0e8863509ae08a40b4812f0089019ea408be925b22df2025c043128a243c36686a90dd9010e00781b10e8a35d462d80430716012c3248067232e3f6c5f34067aa5e00440008a14809706c40078745009654bc2558010809706c46ba80430712003c01b80271fb6465c143804b075e463c5be404b801e06c43a28027100a01ec0b240438362003c01b8c5b008600442be8fdb232e2ed2021c4ab001d00de0ba8026801f06c43a2802703c6028c01b80a7068a010c00783bf07fe0b2403788f900ce14ac025406f8d9a1aa49fc8936801f010c01381e30362028c01b80a7068a1b343a2800f00de0ffc1d685191afa253c295881d005a15dc62d406f804e078c0d880a3006e029c1a2800f00b21d1402181130d9a03ac164804b0a5635f48cb81228097010c0d880370d9a1aa401381e3005a15dc9ce8c5a8087009c0f181b1014600dc05383450d9a01643a286a9071200241e88d75271600144a185a311fe0a7447c86530caa14ac29a85d9040a062c0c9806f039607340218e9d020a0ca424d804b1051029e006802107120eb4321400f806e028c02c81b1004e078c007800d00ce24c4497881d1f9e316c28c94890aee0eb42d183ff051a0812033c02703c6028c00680c100b200dc0d887450eb206f407588f9282a14ac40c83bb01ce0d5c1ac81350b860a1c176805300ce2fa2007c059006e06c436680a30d52009c0f18389001e190c9c583ad0b4602fc1024037814600dc1cf83a30012001406381b1006e0e246ba894311fe1d140518009014e0d14a0a8059143e009c055826b020d031e07482cb0201029e01381e3135d00de0759197018200dc08e409b8002004201bd197004e078c051800d068a01640d88745002e00442bf9107006e250c47f8a1f014e040a046d1970d15022632480e08077465c0d5403781ee18bc07a4001874615dc063809b011a0224451803b048a00dc06383a319b20674088810b1b460cfc00092228137031c1d191970aee026c1b740d58e9a167413c404181aa0102060c0d50181039e06a80e6805b0354016412381aa2a4a090c0d51479047606a8236821b0354614410781aa31da081c0d517c5040606a8b8a81fb03545f840f581aa303a074c0d516c1038606a8c06817703541dc80e680b301640759197176d016602c919703c1016606a80e10176465c1dc805906d203d412c90d7127a009c7e7811517ca09ac07e899b17e9038606a89d8817703d408a80bb0022465c5f28b7f05ce119436a826101d102ee8cb80d506d20b4c00b80ca80b30e8c16d80e100b2039a017c5cb017600ba07ec0ab17ad03d68cb8bf281d31e8c08140b9835a2d4c1c58bb2806b00d40ec81db083a02e202dc24700b615ac0b340b184123f6c0c6405d83ea43340fc40418d5212ac008857d0f8224f423281e50f4601749f4826b0156096c0ae9399008231da02ec3c903ca16ec02e4091a0d61792037c4751de5017634193d3044204a40dd40338776009a00fc1e32a3d00568cb80d503690046013862713be03ac8cb80111312004408e805d01ee00cc3148289003e2de417c895111fe04345428b510eb202b400881f10fa215648a78027077601bc03f80b1002901fe1d180f7033604e203dc759068a1dec048810f0d520c42037c3a30a5605b43c08345021d00ce144801f16f204344e389cb0066004202ec10d003e00441448fdb178a03dc5bc89cb138e16ac3148033a2a6037c1098bca803f009c1e4801103ca036c2dd81cf0252201c0dd4011804e007c055828900220ebc8cb8b78803f00441449197075e2de431481210b521d84086805d0fa20a240139197015a078c019801f070e04dc2414033821a18a402e9197015a0484019834500de254447f8a1f01ed00ce8cb8bc700220eb4144802703c61f4402e8021003e))) (q (q (ReplayFast.packedGroup 6 0x465c08e8059000600241df80db024e28ac03482fb065e4fac0f1800101fa2744008874d01aa01542ce8b97134d003ea3a80268007009c00d9471001a00148cb811d00b2020400180110afe02ec16482c50d9603d40008663019d000e04080bb0006020400782490001000e000874d0a82407c013801728e200340029197023a000c04080010f1e011c22a80fa801b465c00682db25b2001400c400d804e465c000835b001a0e8c00283bb021e0ba40178102803303d4070800100ee016401483a3055a18dc00894db207d005e0008367025500360068029003a0162006c0170d5200743dd893d20ea000400c800d002100761d1800103e2203c026400d80b20424888800c802f1d248cb800501c1003602280058d9a0034002801f022a0094014801d0ec2307c2d486b912a625444aa8711232e243c3ed881f0092005c4e780111a7249a4a6785dd048214b200ec115003a00344de40298afe026a012c00d022a465c01280eb176900968cb811506d20034143801d003e00142e986cd14822f545aa8761019a2f9a00ec01d004d00869f58078803f0454006803a800b009c0028058801b0034013401d80021dac1ad83bb026a150402b86f0803701c4000400f8b3a00b2006c6cd00020eec1ad800500b2169c00687d5015609ac00782c913fe096c00d8011047e15e423280c3133a04cc0a281d680370eec000835b0ed603bc4ff826f003a00c406d8807095200840ec400f801a09ac055800500b2003c10f8099002212a400f802500ea006a012c3bb00020d6c094855100ad008625784991206014a00fc3bb00020d6c3b580ef014a007401881d8803b0344448401b81b6201c000835b0faa00141dd81e301ce0bec1cf92ab095e12a408d8b0e801f001402c85a70d9a1aa42bd93f905ad0036002800106b60eec0f18021001a135c0078663039204a4a96809d04521e34a08400f877600041ad81e30c660ba401782c9000a01642d3800f0022030c10f8098801f0064000400d800a01642d3800106b60eec0f1802101d61564366800d0b96003c07382c90036024400f8025121e533c00e801100521674a4e8251045205a4097806a8053078c1dd800501ce01642d380010ed603ac2bd83c302ba00a4111802b03a21d7c04f402983c600e47f840258b4e1564366895300ba15ec16b401f8b96078c36680010c6a1e340148577003a246c4878fcf05ae017200ec6ef134a1aa40d0401b83c60eec002800f01ce0b2400685cb00b2169c000876b06b603ac366801b075e098417c8355016e254c4a788cf11123fb415982af26b608448f4928b007a0ce417b811f04a60df405c815f0ec21324282852b0a6213a43a18255007238ca00dc005001a172c02c85a7003615ec16b8885003a2d34046899e803b1aa41dd80eb03c61b341c5801d04be0a044cf81228037465c101400f800a01642d380eb07120e7c007857b03ee080c36683af0fa6056433d855d296e06a2007c00f000a00241c4800d0b9601642d3800106b603ac0f187790036024400f86a901420b0c1808b6311e6247444382cb04ba4be41d58f011ace3d4a00fc5a7034207e435682cb0ec2014200dc0010ef2078c1dd835b000a0024007801b073e0ebc10180010ef2078c1dd835b000a0024007801b01d600342e5839f07120284091401b9e263d840318f7c801f0e7c00685cb000a01642d386cd0aee167400880c3133a06b2006c00d000a078c1dd803f025204bc0e680d301ae003c22f845d00021d3480f400f80021dac0298fcd00ca126c01a400d83c60eec002800d01ce038c164800f02d605a402c85a700020d6c010876b01d6006c295878d045200ac07f8cf11a5e17dc0288761043e02e449d401b80020d6c07c400d82d605a40ae800500b2169c000835b0776078c010876b0ef200240c5800d02c6504400d857900221d3404a84eb095e13a47e6808e8037046478f400d8712169c000876b06b603ac29585410f1a24ec114821f210a03c44a880250fb60044845811f03bd0016000876b06b60eec0f1807708f2203c2dd89b50cca01c4072805b007a05fa000c1b1003e010c0068953004e0eec0009197034a1dd4002800784d6080a002c001000a00dc0fb8261000e0ebc02085ab004e16ec3708de50036013c06e4041800a3f6c000803a801b010c0258005006e3f6c00386cd00021464a43805d001a010c00f8027000a3f6c0038001290e0102021c04b0002465c0d6401f809600048cb81ad0c7e001c8cb801f004e0eec3ac80051fb6000410c821d035616aca4384c90b76254c4a88fd1121e1f6c14f85df22362444213820325f6269404980dc803f00140008027003e465c2db81ac808309ac0f5401fa32e01cc00f8001008218d41a0824a808300147ed8007000244042d581aa803f001c00280371fb6174c000801f0096010c02081f5075e1fdc058404b804e16dc0024043803e001401b8007000207e41d787f702f5010600394870082009c0f185ab077613244a79051000a3f6c8cb84ab002201fc87b4041800e521c4a9890f003e001401b86cd0002465c02081a10d5a0b2c37940418002001c36681a90d5a02f200fc007004e00147ed8001040e465c2db80a9040216ac88086490311003e0f1808b0106039410540058362009c1dd80a3004e078c00283a307fe0b2400780d90021) (ReplayFast.packedGroup 4 0x207461e4019800200240648023232e1f6436a8ba916f9005e000801100b2465c00480c9015a002c94e80050a5e008c075834507d21e04a5d892f16fa2ed414382ce802300048cb8009019202b40028059001614bc1dd81e30046004c014863322f603ca005c0010776078c00180090192008c002919701d6004c02c81ad1766005c5bd839b150a253c5a9881d0c6645cc1ac83570016004200bc001232e00240648003035a02b401180eb231e02e45a986b725321b445ed400f81960042006d19700060482005c00101d9002604080330002002c00980090801002e00080b2801302d410b40058002017c0d84003800614fc0138777026a078c2e583bb03d210bc89d8217086e2242001c4cd010a009a000c005002a002400291970032005c02c857b001a002c4a2890f1112221400786cf00061aa400080c701d2038482294cf04ba18d431b80f50ece4c9410882b101d64d6c08e828280331d24070401793120002007c0050006465c0804009800a009c02282a90001000e000800f0626003c0018009004e078c1df80db0b9600840e7400f804e006c8cb800500b2009c007857b0afe004462c80fc801f0164a38800d000a465c08e86a90f8224f483a800f002e057408192af01f9005e0029197004e0efc0f1800f29a2040ca38800d000a)) (q (ReplayFast.packedGroup 3 0x440029197015e0004062919700220064101800712a223fc3ed80eb03ee001402c800b0a5e0eec0f180090192008c00990a9143e18d41a2832307f210941c485030e3e094a00cc00712a223fc008800b000a465c02c8019068202bc65e40198022002c002919700b2005e0d2822b02f9001e00080eb232e00440fb80090192008c84e945d000e0692008c0010016465c00480c900b202b494e8011002e006484e826b232e2ea45f440198002465c00480c9015a0eec0f18005002601644a8894f11fe207450f834507f20e2461e40178002004402c919700120324056800b253a0eec0f18013002e0fe41c48019129e) (q (ReplayFast.packedGroup 1 0xe08a80010012001c00a8005232e000c08180fd220a003a004d1970006168c88e8120800f009c00385a3244a0032003c005232e01640058011002e) (ReplayFast.packedGroup 0 0x1800101bd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31120 : (runProg 6 (evenMask 217) (s31120,get4 s31120 0) p31120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h64 h74 h78 h91 h96 h103 h104 h106 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31120 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u96 Z3300 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z887,Z4392,Z887,Z887⟩,⟨(R u96 Z1657 96),(R (R Z5404 u26 26) u114 114),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2507,(R Z6652 u64 64),Z2507,Z2507⟩⟩,⟨⟨(R u68 Z167 68),Z3506,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1098,Z4658,Z1098,Z1098⟩,⟨(R Z1946 u40 40),Z5819,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u53 Z2729 53),(R Z7030 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z387,Z3780,Z387,Z387⟩,⟨(R u121 Z1270 121),(R Z4976 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z6074,Z2207,Z2207⟩,⟨(R u104 Z2899 104),Z7430,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4102 u15 15),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1496,(R (R Z5202 u26 26) u114 114),Z1496,Z1496⟩,⟨(R (R Z2370 u14 14) u42 42),Z6390,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R Z3075 u64 64),(R Z7704 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3341,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z948 91),Z4478,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u106 Z1749 106),Z5554,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2635,(R Z6734 u74 74),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z207 65),Z3594,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1127,(R Z4692 u114 114),Z1127,Z1127⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5849,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u117 Z2751 117),(R (R Z7094 u64 64) u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3829,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R Z1340 u74 74),(R Z5032 u15 15),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2237,(R Z6154 u74 74),Z2237,Z2237⟩,⟨(R u57 Z2929 57),(R Z7485 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z732,Z4162,Z732,Z732⟩,⟨(R u96 Z1539 96),Z5288,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u78 Z2394 78),Z6453,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3105,(R Z7793 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3386,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),Z4594,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1818,Z5579,Z1818,Z1818⟩,⟨Z2672,(R Z6805 u64 64),Z2672,Z2672⟩⟩,⟨⟨(R u78 Z263 78),Z3649,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1178,Z4725,Z1178,Z1178⟩,⟨(R u104 Z2073 104),Z5871,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u117 Z2787 117),(R (R Z7171 u64 64) u74 74),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3875,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1392 91),(R Z5050 u15 15),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u106 Z2271 106),(R Z6230 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z2945 121),Z7576,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z749,Z4246,Z749,Z749⟩,⟨(R u96 Z1588 96),(R Z5339 u26 26),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2439,Z6518,Z2439,Z2439⟩,⟨(R Z3182 u64 64),(R Z7851 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3443,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u53 Z1038 53),(R Z4626 u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1864 68),Z5706,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2700,Z6913,Z2700,Z2700⟩⟩,⟨⟨(R u4 Z335 4),Z3737,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1215,(R Z4936 u15 15),Z1215,Z1215⟩,⟨(R u106 Z2164 106),Z6002,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7286 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4057 u15 15) u26 26),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u96 Z1432 96),(R Z5087 u26 26),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2318,Z6309,Z2318,Z2318⟩,⟨(R u57 Z3011 57),Z7656,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z786 78),(R Z4295 u26 26),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u96 Z1641 96),(R Z5388 u26 26),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6570,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u96 Z3305 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z913 u114 114),Z4401,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u65 Z1689 65),(R Z5408 u26 26),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6686 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z171 68),Z3540,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1108,Z4670,Z1108,Z1108⟩,⟨(R u104 Z1961 104),(R Z5827 u114 114),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u117 Z2737 117),(R Z7036 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z401 1),Z3794,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4995 u15 15),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2215,Z6094,Z2215,Z2215⟩,⟨(R u104 Z2905 104),Z7442,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4110 u15 15),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1500,(R Z5206 u26 26),Z1500,Z1500⟩,⟨(R u78 Z2378 78),Z6402,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3092,(R Z7731 u64 64),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3355,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z958 91),Z4488,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1787 u39 39),Z5558,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2659,(R (R Z6747 u64 64) u74 74),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z214 65),Z3613,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1135,Z4702,Z1135,Z1135⟩,⟨(R u104 (R u103 Z2057 103) 104),(R Z5855 u114 114),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u53 Z2755 53),(R (R Z7117 u64 64) u74 74),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u91 Z525 91),Z3839,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1375 91),(R (R Z5036 u15 15) u114 114),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2241,(R (R Z6166 u64 64) u74 74),Z2241,Z2241⟩,⟨(R u121 Z2933 121),Z7501,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z736,Z4178,Z736,Z736⟩,⟨(R u78 Z1543 78),Z5303,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2407,Z6466,Z2407,Z2407⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7812,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3413,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),Z4602,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1833 4),Z5680,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2677,Z6836,Z2677,Z2677⟩⟩,⟨⟨Z277,Z3716,Z277,Z277⟩,⟨Z1182,Z4730,Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z5954,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2806,Z7191,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z563 4),Z3879,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R (R Z1417 u26 26) u27 27) u32 32),(R Z5057 u26 26),(R (R (R Z1417 u26 26) u27 27) u32 32),(R (R (R Z1417 u26 26) u27 27) u32 32)⟩,⟨(R u106 Z2279 106),Z6246,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 Z2951 57),(R Z7596 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z753,(R Z4266 u26 26),Z753,Z753⟩,⟨(R u91 Z1596 91),(R (R Z5357 u26 26) u114 114),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u103 Z2444 103),(R Z6532 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3206⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3471,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1059 117),Z4634,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5798,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R Z2713 u114 114),(R Z6945 u64 64),(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨(R u4 Z346 4),Z3749,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1219 96),(R (R Z4944 u15 15) u26 26),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2183 106),(R Z6026 u64 64),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7306 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4068 u15 15),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1447,Z5131,Z1447,Z1447⟩,⟨Z2325,Z6330,Z2325,Z2325⟩,⟨(R u121 Z3028 121),(R Z7672 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u96 Z792 96),(R Z4303 u26 26),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u96 Z1645 96),(R Z5392 u26 26),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u104 Z2485 104),(R Z6600 u64 64),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u96 Z3310 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,Z4406,Z917,Z917⟩,⟨Z1712,(R Z5412 u26 26),Z1712,Z1712⟩,⟨Z2576,(R Z6700 u64 64),Z2576,Z2576⟩⟩,⟨⟨Z175,Z3550,Z175,Z175⟩,⟨Z1115,(R Z4678 u114 114),Z1115,Z1115⟩,⟨(R u104 Z1966 104),Z5834,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2741 117),(R Z7050 u74 74),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3801,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1319,(R Z5022 u15 15),Z1319,Z1319⟩,⟨Z2222,(R Z6110 u74 74),Z2222,Z2222⟩,⟨(R u57 Z2917 57),(R Z7452 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4118 u15 15),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u96 Z1528 96),Z5231,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u78 Z2383 78),Z6418,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3097,(R Z7753 u64 64),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3373,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),Z4498,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z1796 103),Z5564,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2663,(R Z6778 u64 64),Z2663,Z2663⟩⟩,⟨⟨Z228,Z3635,Z228,Z228⟩,⟨Z1152,Z4707,Z1152,Z1152⟩,⟨(R u104 (R u103 Z2061 103) 104),(R Z5861 u114 114),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u53 Z2759 53),(R Z7134 u74 74),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z532,Z3859,Z532,Z532⟩,⟨(R u91 Z1384 91),(R (R Z5042 u15 15) u114 114),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2249,Z6190,Z2249,Z2249⟩,⟨(R u121 Z2937 121),Z7512,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z741,(R Z4190 u26 26),Z741,Z741⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5328 u26 26),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u103 Z2429 103),Z6484,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7829 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3420,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1012 68),Z4610,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z5687 u114 114),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2681,Z6860,Z2681,Z2681⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3725,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R Z1203 u32 32),(R Z4917 u15 15),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5970,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u53 Z2817 53),Z7220,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3883,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5076 u26 26),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u106 Z2284 106),Z6278,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7632 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z757,(R Z4282 u26 26),Z757,Z757⟩,⟨(R u96 Z1633 96),(R Z5361 u26 26),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2450,Z6541,Z2450,Z2450⟩,Z3211⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3491,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 Z1067 117),Z4642,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5806 u114 114),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2717,(R Z6981 u64 64),Z2717,Z2717⟩⟩,⟨⟨(R u68 Z366 68),Z3758,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1226 96),(R (R Z4948 u15 15) u26 26),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6042,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R Z2882 u40 40),(R Z7369 u64 64),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4088 u15 15),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1461,Z5184,Z1461,Z1461⟩,⟨Z2345,(R Z6348 u64 64),Z2345,Z2345⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7682,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z4307 u26 26),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 Z1649 96),(R Z5396 u26 26),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u104 Z2489 104),Z6622,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3321,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z941 u27 27),Z4412,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1736 u42 42),(R Z5416 u26 26),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2585,(R Z6710 u64 64),Z2585,Z2585⟩⟩,⟨⟨(R u1 Z192 1),Z3585,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1123,(R Z4688 u114 114),Z1123,Z1123⟩,⟨(R u104 (R u103 Z2008 103) 104),(R Z5841 u114 114),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u117 Z2745 117),(R Z7071 u74 74),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3823,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1336,(R Z5028 u15 15),Z1336,Z1336⟩,⟨Z2230,(R Z6126 u74 74),Z2230,Z2230⟩,⟨(R u57 Z2922 57),Z7472,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 (R Z701 u74 74) 78),Z4134,(R u78 (R Z701 u74 74) 78),(R u78 (R Z701 u74 74) 78)⟩,⟨(R u78 Z1534 78),Z5281,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u106 (R u78 Z2387 78) 106),Z6442,(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨Z3101,Z7764,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3380,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),Z4510,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z1803 103),(R Z5575 u114 114),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2668,Z6790,Z2668,Z2668⟩⟩,⟨⟨(R Z253 u14 14),Z3642,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1163,Z4718,Z1163,Z1163⟩,⟨(R u104 (R u103 Z2066 103) 104),Z5865,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨(R u53 Z2763 53),(R (R Z7151 u64 64) u74 74),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z546,Z3866,Z546,Z546⟩,⟨(R u91 Z1388 91),(R (R Z5046 u15 15) u114 114),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2266 u42 42),Z6214,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2941 121),Z7561,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z745,(R Z4230 u114 114),Z745,Z745⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z5334 u26 26) u114 114),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u103 Z2435 103),Z6493,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3178,(R Z7845 u64 64),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3427,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1018,Z4618,Z1018,Z1018⟩,⟨(R u68 Z1859 68),Z5698,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2690,(R Z6882 u64 64),Z2690,Z2690⟩⟩,⟨⟨(R u103 Z323 103),Z3730,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1209,(R (R Z4931 u15 15) u114 114),Z1209,Z1209⟩,⟨(R u121 Z2125 121),Z5986,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2834 117),(R Z7247 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3963,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R Z5082 u26 26) u114 114),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2295,Z6294,Z2295,Z2295⟩,⟨(R u57 Z3000 57),(R Z7642 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z4290 u26 26) u114 114),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1637 96),(R (R Z5384 u26 26) u114 114),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2461,Z6562,Z2461,Z2461⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3498,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1087,(R Z4650 u114 114),Z1087,Z1087⟩,⟨(R u117 Z1917 117),Z5812,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2725 53),(R Z7008 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3763,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R u57 Z1253 57),(R Z4970 u15 15),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2196,Z6058,Z2196,Z2196⟩,⟨(R u104 Z2891 104),Z7409,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4092 u15 15),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1471,(R Z5196 u26 26),Z1471,Z1471⟩,⟨Z2350,Z6361,Z2350,Z2350⟩,⟨Z3052,Z7694,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z843 65),Z4374,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1653 96),(R Z5400 u26 26),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u104 Z2497 104),Z6638,(R u104 Z2497 104),(R u104 Z2497 104)⟩,(R u96 Z3294 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3301,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z888 u26 26),Z4396,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u96 Z1658 96),(R (R Z5405 u26 26) u114 114),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6674,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z168 68),Z3527,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1100,Z4660,Z1100,Z1100⟩,⟨(R Z1947 u40 40),Z5822,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u53 Z2732 53),Z7031,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3784,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z4977 u15 15),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,Z6082,Z2210,Z2210⟩,⟨(R u104 Z2901 104),Z7431,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4104 u15 15),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1497,(R Z5203 u26 26),Z1497,Z1497⟩,⟨(R (R Z2371 u14 14) u42 42),Z6394,(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,⟨Z3084,Z7709,Z3084,Z3084⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3351,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z952 91),Z4482,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1761 u114 114),Z5555,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2637,(R Z6738 u74 74),Z2637,Z2637⟩⟩,⟨⟨(R u65 Z208 65),Z3595,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1128,Z4694,Z1128,Z1128⟩,⟨(R u103 Z2018 103),Z5852,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2752 117),(R (R Z7106 u64 64) u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3830,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u91 Z1370 91),(R Z5033 u15 15),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2238,(R Z6158 u74 74),Z2238,Z2238⟩,⟨(R u121 Z2930 121),(R Z7487 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z733,(R Z4166 u114 114),Z733,Z733⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5290,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2401,Z6454,Z2401,Z2401⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7795 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3388,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z990 4),Z4596,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),Z5580,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2673,Z6825,Z2673,Z2673⟩⟩,⟨⟨(R u78 Z268 78),Z3651,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1179,Z4726,Z1179,Z1179⟩,⟨(R u104 Z2076 104),Z5872,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u117 Z2788 117),(R (R Z7172 u64 64) u74 74),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3876,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1393 91),(R Z5053 u15 15),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u106 Z2272 106),(R Z6232 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z2946,(R Z7577 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z750,Z4248,Z750,Z750⟩,⟨(R u96 Z1589 96),(R Z5354 u26 26),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2440,Z6524,Z2440,Z2440⟩,⟨Z3183,(R Z7852 u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3445,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1053 117),(R Z4628 u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1871,(R Z5790 u114 114),Z1871,Z1871⟩,⟨Z2701,(R Z6916 u64 64),Z2701,Z2701⟩⟩,⟨⟨(R u4 Z339 4),Z3738,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1216 96),(R (R Z4938 u15 15) u26 26),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2173 106),Z6014,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u117 Z2845 117),(R Z7289 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4058 u15 15) u26 26),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 Z1433 96),Z5106,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2319,Z6310,Z2319,Z2319⟩,⟨(R u57 Z3013 57),(R Z7659 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u96 (R u78 Z787 78) 96),(R Z4296 u26 26),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u96 Z1642 96),(R Z5389 u26 26),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6585,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3243⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u96 Z3306 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z914 u114 114),Z4402,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u65 Z1692 65),(R Z5409 u26 26),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6688 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z172 68),Z3546,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1110,Z4672,Z1110,Z1110⟩,⟨(R u104 Z1962 104),Z5828,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u117 Z2738 117),(R Z7038 u74 74),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3795,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R Z4998 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,(R Z6098 u64 64),Z2219,Z2219⟩,⟨Z2907,(R Z7443 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u78 Z688 78),(R Z4112 u15 15),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1509,(R Z5207 u26 26),Z1509,Z1509⟩,⟨(R u106 Z2379 106),Z6406,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3094,(R Z7732 u64 64),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z961 91),(R Z4490 u114 114),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1788 u39 39),Z5559,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2660,Z6749,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z218 65),Z3620,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1137,Z4704,Z1137,Z1137⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z5856 u114 114),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u53 Z2756 53),(R Z7125 u74 74),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z526,Z3840,Z526,Z526⟩,⟨(R u91 Z1377 91),(R Z5038 u15 15),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2242,(R (R Z6168 u64 64) u74 74),Z2242,Z2242⟩,⟨(R u121 Z2934 121),Z7508,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z738,Z4182,Z738,Z738⟩,⟨(R u78 Z1546 78),Z5305,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2413,Z6474,Z2413,Z2413⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7817 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3415,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1006 68),Z4604,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1834 4),(R Z5681 u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2678,(R Z6838 u64 64),Z2678,Z2678⟩⟩,⟨⟨Z281,Z3718,Z281,Z281⟩,⟨Z1186,Z4732,Z1186,Z1186⟩,⟨(R u57 Z2102 57),(R Z5958 u74 74),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2807 53),Z7200,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3880,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1418 u26 26) u27 27),Z5061,(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨(R u106 Z2280 106),Z6253,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 Z2973 121),(R Z7617 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z754,(R Z4267 u26 26),Z754,Z754⟩,⟨(R u91 Z1597 91),(R Z5358 u26 26),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u103 Z2445 103),Z6533,(R u103 Z2445 103),(R u103 Z2445 103)⟩,Z3207⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3472,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1062 117),Z4636,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1903 117),(R Z5802 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2714 u114 114),Z6956,(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R u4 Z351 4),Z3750,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1221,(R (R Z4945 u15 15) u26 26),Z1221,Z1221⟩,⟨(R u106 (R Z2184 u74 74) 106),(R Z6028 u64 64),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨Z2859,(R Z7342 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z627 78),(R Z4074 u15 15),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1450,Z5136,Z1450,Z1450⟩,⟨Z2336,Z6338,Z2336,Z2336⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7678,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u96 Z794 96),(R Z4304 u26 26),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u96 Z1646 96),(R Z5393 u26 26),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2486,Z6602,Z2486,Z2486⟩,Z3258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3311,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z924,Z4408,Z924,Z924⟩,⟨Z1724,(R Z5413 u26 26),Z1724,Z1724⟩,⟨Z2580,Z6702,Z2580,Z2580⟩⟩,⟨⟨(R u1 Z176 1),Z3581,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1118,(R Z4682 u114 114),Z1118,Z1118⟩,⟨Z1975,Z5836,Z1975,Z1975⟩,⟨(R u117 Z2742 117),(R Z7051 u74 74),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3803,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1325,(R (R Z5023 u15 15) u114 114),Z1325,Z1325⟩,⟨Z2224,(R Z6114 u74 74),Z2224,Z2224⟩,⟨(R u57 Z2918 57),Z7457,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4120 u15 15),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5232,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u78 Z2384 78),Z6422,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3098,Z7759,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3375,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),Z4502,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z1797 103),Z5567,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2665,Z6784,Z2665,Z2665⟩⟩,⟨⟨(R Z249 u14 14),Z3637,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1153,Z4708,Z1153,Z1153⟩,⟨(R u104 (R u103 Z2062 103) 104),(R Z5862 u114 114),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u53 Z2760 53),(R (R Z7136 u64 64) u74 74),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u91 Z535 91),Z3860,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1385 91),(R (R Z5043 u15 15) u114 114),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2259,Z6193,Z2259,Z2259⟩,⟨(R u121 Z2938 121),Z7520,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z742,Z4206,Z742,Z742⟩,⟨(R u96 Z1581 96),(R Z5331 u26 26),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2431,Z6486,Z2431,Z2431⟩,⟨Z3158,(R Z7831 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3422,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),Z4612,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1853 68),Z5688,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2683,(R Z6868 u64 64),Z2683,Z2683⟩⟩,⟨⟨(R u103 Z316 103),Z3726,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨(R Z1206 u32 32),(R Z4920 u15 15),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5974,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u53 Z2819 53),(R Z7226 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3884,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1423 91),(R Z5079 u26 26),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2285,Z6282,Z2285,Z2285⟩,⟨(R u121 Z2979 121),Z7639,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z758,(R Z4284 u26 26),Z758,Z758⟩,⟨(R u96 Z1634 96),(R Z5362 u26 26),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2454,Z6549,Z2454,Z2454⟩,Z3229⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3493,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),Z4644,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5807,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R Z2718 u114 114),(R Z6991 u64 64),(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3759,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨(R u96 Z1228 96),(R (R Z4949 u15 15) u26 26),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 (R Z2188 u74 74) 106),Z6046,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7391 u64 64),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4089 u15 15),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1464,Z5189,Z1464,Z1464⟩,⟨Z2346,Z6350,Z2346,Z2346⟩,⟨(R u121 Z3039 121),(R Z7684 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4308 u26 26),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1650 96),(R (R Z5397 u26 26) u114 114),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u104 Z2491 104),(R Z6626 u64 64),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3327,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z942 u27 27),Z4414,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1737 u42 42),(R Z5417 u26 26),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2613,Z6716,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z193 1),Z3586,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1124,(R Z4689 u114 114),Z1124,Z1124⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z5842 u114 114),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u117 Z2747 117),(R Z7080 u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),Z3826,(R (R (R Z465 u14 14) u26 26) u42 42),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨(R Z1337 u74 74),(R Z5029 u15 15),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2233,(R Z6129 u74 74),Z2233,Z2233⟩,⟨(R u57 Z2926 57),(R Z7473 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z702 78),Z4142,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u78 Z1536 78),Z5283,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u106 Z2391 106),(R Z6446 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3102,(R Z7765 u64 64),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3382,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),Z4512,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1805,(R Z5576 u114 114),Z1805,Z1805⟩,⟨Z2669,Z6791,Z2669,Z2669⟩⟩,⟨⟨(R Z254 u14 14),Z3644,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1169,Z4720,Z1169,Z1169⟩,⟨(R u104 Z2068 104),Z5866,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u117 Z2781 117),(R Z7156 u74 74),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3868,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1389 91),(R Z5047 u15 15),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2268 u42 42),Z6218,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z2942 121),(R Z7565 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z746,Z4236,Z746,Z746⟩,⟨(R u96 (R u91 Z1585 91) 96),(R Z5336 u26 26),(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,⟨(R u103 Z2436 103),Z6494,(R u103 Z2436 103),(R u103 Z2436 103)⟩,⟨(R Z3179 u64 64),(R Z7847 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3428,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1023,Z4620,Z1023,Z1023⟩,⟨(R u68 Z1860 68),Z5701,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2692,(R Z6883 u64 64),Z2692,Z2692⟩⟩,⟨⟨(R u103 Z327 103),Z3732,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨(R u96 Z1210 96),(R Z4932 u15 15),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2126 121),Z5989,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7254,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R Z595 u74 74),Z3970,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5084 u26 26),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2299,Z6298,Z2299,Z2299⟩,⟨(R u57 Z3001 57),Z7648,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z4291 u26 26) u114 114),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1638 96),(R Z5385 u26 26),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2467,(R Z6565 u64 64),Z2467,Z2467⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3500,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1088,(R Z4652 u114 114),Z1088,Z1088⟩,⟨Z1924,Z5813,Z1924,Z1924⟩,⟨(R u53 Z2726 53),(R Z7015 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3775,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1254 57),(R (R Z4973 u15 15) u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2198,Z6061,Z2198,Z2198⟩,⟨(R u104 Z2893 104),(R Z7410 u64 64),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z639,(R Z4094 u15 15),Z639,Z639⟩,⟨Z1472,(R Z5199 u26 26),Z1472,Z1472⟩,⟨Z2351,Z6362,Z2351,Z2351⟩,⟨Z3072,(R Z7696 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z845 65),Z4376,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1654 96),(R Z5401 u26 26),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u104 Z2498 104),Z6642,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u96 Z3303 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z895,(R Z4398 u114 114),Z895,Z895⟩,⟨Z1659,(R (R Z5406 u26 26) u114 114),Z1659,Z1659⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6678,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z169 68),Z3531,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1103,Z4666,Z1103,Z1103⟩,⟨(R Z1948 u40 40),(R Z5823 u114 114),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u53 Z2735 53),(R Z7033 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3787,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4978 u15 15),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2212,Z6086,Z2212,Z2212⟩,⟨(R u104 Z2902 104),Z7432,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4106 u15 15),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1498,(R Z5204 u26 26),Z1498,Z1498⟩,⟨(R (R Z2373 u14 14) u42 42),(R Z6398 u64 64),(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,⟨Z3086,Z7727,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3352,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z954 91),Z4484,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1765,Z5556,Z1765,Z1765⟩,⟨Z2649,(R Z6740 u74 74),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z212 65),Z3596,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1129,Z4696,Z1129,Z1129⟩,⟨(R u103 Z2021 103),(R Z5853 u114 114),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2753,(R Z7115 u74 74),Z2753,Z2753⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z3833,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1372 91),(R Z5034 u15 15),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2239,(R Z6160 u74 74),Z2239,Z2239⟩,⟨(R u121 Z2931 121),(R Z7488 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z734,Z4170,Z734,Z734⟩,⟨(R u96 Z1541 96),Z5296,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2402,Z6458,Z2402,Z2402⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7796 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨Z88,Z3390,Z88,Z88⟩,⟨(R u68 Z999 68),(R Z4598 u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1827 4),Z5584,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2674,Z6827,Z2674,Z2674⟩⟩,⟨⟨(R u78 Z269 78),Z3671,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1180,Z4727,Z1180,Z1180⟩,⟨(R u104 Z2082 104),Z5914,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u117 Z2789 117),Z7186,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3877,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1394,(R Z5055 u15 15),Z1394,Z1394⟩,⟨Z2274,Z6234,Z2274,Z2274⟩,⟨(R u57 Z2947 57),Z7586,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z751,(R Z4258 u26 26),Z751,Z751⟩,⟨(R u91 Z1590 91),(R Z5355 u26 26),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u103 Z2441 103),Z6526,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3200⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3469,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1056 117),Z4630,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1879 53),Z5792,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2709,(R Z6931 u64 64),Z2709,Z2709⟩⟩,⟨⟨(R u4 Z340 4),Z3739,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1217 96),(R (R Z4940 u15 15) u26 26),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2174 106),Z6018,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7291 u64 64),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4059 u15 15) u26 26),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u96 Z1438 96),Z5113,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2320,Z6318,Z2320,Z2320⟩,⟨(R u121 Z3026 121),Z7664,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z788 78),(R Z4298 u26 26),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u96 Z1643 96),(R Z5390 u26 26),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6589,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3244⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u96 Z3308 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z915 u114 114),Z4403,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u65 Z1700 65),(R Z5410 u26 26),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6694,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z173 68),Z3547,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1113,(R Z4674 u114 114),Z1113,Z1113⟩,⟨(R u104 Z1963 104),Z5830,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2739 117),(R Z7042 u74 74),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3799,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R Z5000 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,(R Z6100 u64 64),Z2220,Z2220⟩,⟨(R u57 Z2914 57),Z7449,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4114 u15 15),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R (R Z1526 u14 14) u26 26) u32 32),Z5226,(R (R (R Z1526 u14 14) u26 26) u32 32),(R (R (R Z1526 u14 14) u26 26) u32 32)⟩,⟨(R u106 Z2380 106),Z6409,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3095,(R Z7740 u64 64),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z966,Z4494,Z966,Z966⟩,⟨Z1789,(R Z5560 u114 114),Z1789,Z1789⟩,⟨Z2661,Z6762,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z219 65),Z3632,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1146,Z4705,Z1146,Z1146⟩,⟨(R u104 (R u103 Z2059 103) 104),(R Z5859 u114 114),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u53 Z2757 53),(R (R Z7127 u64 64) u74 74),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u91 Z529 91),Z3854,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1379 91),(R Z5040 u15 15),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2247,Z6174,Z2247,Z2247⟩,⟨(R u121 Z2935 121),Z7510,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z739,Z4184,Z739,Z739⟩,⟨Z1553,Z5308,Z1553,Z1553⟩,⟨(R (R Z2423 u15 15) u39 39),Z6478,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7826 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3417,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),Z4606,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1838 4),Z5682,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2679,(R Z6847 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3719,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1192,(R (R Z4905 u15 15) u26 26),Z1192,Z1192⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5962,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u53 Z2808 53),(R Z7201 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3881,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5064,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u106 Z2281 106),Z6262,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7626 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z755,(R Z4278 u26 26),Z755,Z755⟩,⟨(R u91 Z1598 91),(R Z5359 u26 26),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2446,Z6537,Z2446,Z2446⟩,Z3208⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3488,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1064 117),Z4638,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1905 117),(R Z5803 u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2715 u114 114),(R Z6958 u64 64),(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u68 Z361 68),Z3756,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1222 96),(R (R (R Z4946 u15 15) u26 26) u114 114),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 (R Z2185 u74 74) 106),(R Z6030 u74 74),(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R (R Z2880 u40 40) u64 64),Z7350,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4076 u15 15),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1455,Z5161,Z1455,Z1455⟩,⟨Z2342,Z6342,Z2342,Z2342⟩,⟨(R u121 Z3036 121),Z7679,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4305 u26 26),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 Z1647 96),(R Z5394 u26 26),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2487,Z6610,Z2487,Z2487⟩,Z3259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3317,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z938 u27 27),Z4410,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1734 u42 42),(R Z5414 u26 26),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2581,(R Z6706 u64 64),Z2581,Z2581⟩⟩,⟨⟨(R u1 Z180 1),Z3582,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1121,(R Z4683 u114 114),Z1121,Z1121⟩,⟨(R u104 (R u103 Z2005 103) 104),(R Z5838 u114 114),(R u104 (R u103 Z2005 103) 104),(R u104 (R u103 Z2005 103) 104)⟩,⟨(R u117 Z2743 117),(R (R Z7052 u64 64) u74 74),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z436 u74 74),Z3805,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1329,(R Z5024 u15 15),Z1329,Z1329⟩,⟨Z2225,(R Z6118 u74 74),Z2225,Z2225⟩,⟨(R u57 Z2920 57),Z7461,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),(R Z4126 u26 26),(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨(R u96 Z1530 96),Z5250,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u106 Z2385 106),Z6434,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3099,(R Z7762 u64 64),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3376,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),Z4506,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1799,Z5570,Z1799,Z1799⟩,⟨Z2666,Z6785,Z2666,Z2666⟩⟩,⟨⟨(R Z250 u14 14),Z3639,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1160,Z4714,Z1160,Z1160⟩,⟨(R u104 (R u103 Z2064 103) 104),Z5863,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u53 Z2761 53),(R (R Z7144 u64 64) u74 74),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u91 Z538 91),Z3861,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1386 91),(R (R Z5044 u15 15) u114 114),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2261,Z6202,Z2261,Z2261⟩,⟨(R u121 Z2939 121),(R Z7530 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z743,Z4220,Z743,Z743⟩,⟨(R u96 Z1582 96),(R Z5332 u26 26),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u103 Z2432 103),(R Z6490 u64 64),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3175,(R Z7832 u64 64),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3424,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1015 68),Z4614,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1854 68),Z5692,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2684,(R Z6877 u64 64),Z2684,Z2684⟩⟩,⟨⟨Z321,Z3727,Z321,Z321⟩,⟨(R Z1207 u32 32),(R (R Z4921 u15 15) u26 26),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2121 121),Z5978,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2821 53),(R Z7237 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3885,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1424 91),(R Z5080 u26 26),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2287,Z6286,Z2287,Z2287⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7640,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4286 u26 26),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1635 96),(R Z5382 u26 26),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2455,Z6550,Z2455,Z2455⟩,Z3230⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3495,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1070,Z4646,Z1070,Z1070⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5809,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2721 53),Z6998,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3761,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1231,(R (R Z4950 u15 15) u26 26),Z1231,Z1231⟩,⟨Z2189,Z6050,Z2189,Z2189⟩,⟨(R (R Z2884 u40 40) u64 64),(R Z7396 u64 64),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4090 u15 15),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1469,Z5192,Z1469,Z1469⟩,⟨Z2347,Z6354,Z2347,Z2347⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7686 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4310 u26 26),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1651 96),(R Z5398 u26 26),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2493,(R Z6628 u64 64),Z2493,Z2493⟩,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3331,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z943 u27 27),Z4416,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u106 Z1740 106),Z5525,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2623,(R Z6730 u64 64),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z202 65),Z3589,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1125,(R Z4690 u114 114),Z1125,Z1125⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5843,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u117 Z2748 117),(R (R Z7081 u64 64) u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),Z3827,(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨(R Z1338 u74 74),(R (R Z5030 u15 15) u114 114),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2235,(R Z6138 u74 74),Z2235,Z2235⟩,⟨(R u57 Z2927 57),(R Z7482 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 (R Z703 u74 74) 78),Z4154,(R u78 (R Z703 u74 74) 78),(R u78 (R Z703 u74 74) 78)⟩,⟨(R u96 Z1537 96),Z5285,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z6448 u64 64),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3103,(R Z7767 u64 64),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3384,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),Z4590,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z1808 103),Z5577,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2670,(R Z6792 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u78 Z256 78),Z3645,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1176,Z4722,Z1176,Z1176⟩,⟨(R u104 Z2070 104),Z5867,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u117 Z2782 117),(R (R Z7157 u64 64) u74 74),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3873,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1390 91),(R Z5048 u15 15),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u106 Z2269 106),Z6222,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z2943 121),(R Z7566 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z747,Z4238,Z747,Z747⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z5337 u26 26),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2437,Z6502,Z2437,Z2437⟩,⟨(R Z3180 u64 64),(R Z7848 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3430,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u53 Z1027 53),Z4622,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5704,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨Z2697,(R (R Z6900 u64 64) u74 74),Z2697,Z2697⟩⟩,⟨⟨Z328,Z3733,Z328,Z328⟩,⟨Z1212,(R Z4933 u15 15),Z1212,Z1212⟩,⟨(R u121 Z2128 121),Z5990,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2836 117),(R Z7256 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z599,(R Z4050 u15 15),Z599,Z599⟩,⟨(R u91 Z1429 91),(R Z5085 u26 26),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2304,Z6302,Z2304,Z2304⟩,⟨(R u57 Z3002 57),Z7650,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4292 u26 26) u114 114),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1639 96),(R Z5386 u26 26),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6566 u64 64),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3501,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1090,Z4654,Z1090,Z1090⟩,⟨Z1942,Z5814,Z1942,Z1942⟩,⟨(R u53 Z2727 53),Z7018,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3776,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4974 u15 15),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2200,Z6062,Z2200,Z2200⟩,⟨(R u104 Z2895 104),(R Z7422 u64 64),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z641,(R Z4096 u15 15),Z641,Z641⟩,⟨Z1473,(R Z5200 u26 26),Z1473,Z1473⟩,⟨Z2356,Z6370,Z2356,Z2356⟩,⟨(R Z3073 u64 64),Z7701,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z864,Z4388,Z864,Z864⟩,⟨(R u96 Z1655 96),(R Z5402 u26 26),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u104 Z2500 104),Z6646,(R u104 Z2500 104),(R u104 Z2500 104)⟩,(R u96 Z3297 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3304,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z911,(R Z4400 u114 114),Z911,Z911⟩,⟨(R u1 Z1663 1),(R (R Z5407 u26 26) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6682,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z170 68),Z3534,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1105,Z4668,Z1105,Z1105⟩,⟨(R Z1950 u40 40),(R Z5826 u114 114),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u53 Z2736 53),(R Z7035 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3789,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4994 u15 15),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2214,Z6090,Z2214,Z2214⟩,⟨(R u104 Z2904 104),(R Z7433 u64 64),(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4108 u15 15),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1499,(R Z5205 u26 26),Z1499,Z1499⟩,⟨(R u106 Z2375 106),(R Z6400 u64 64),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3088,Z7730,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3353,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z956,Z4486,Z956,Z956⟩,⟨Z1773,Z5557,Z1773,Z1773⟩,⟨Z2658,(R Z6745 u74 74),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z213 65),Z3604,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1134,Z4698,Z1134,Z1134⟩,⟨(R u103 Z2029 103),(R Z5854 u114 114),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2754 53),(R Z7116 u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z523,Z3837,Z523,Z523⟩,⟨(R u91 Z1373 91),(R Z5035 u15 15),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2240,(R Z6162 u74 74),Z2240,Z2240⟩,⟨(R u121 Z2932 121),(R Z7500 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z735,Z4174,Z735,Z735⟩,⟨(R u96 (R u78 Z1542 78) 96),(R Z5301 u114 114),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2404,Z6462,Z2404,Z2404⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7802 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3412,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4600 u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1828 4),Z5678,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2675,(R Z6828 u64 64),Z2675,Z2675⟩⟩,⟨⟨(R u78 Z274 78),Z3675,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1181,Z4728,Z1181,Z1181⟩,⟨Z2083,Z5947,Z2083,Z2083⟩,⟨(R Z2805 u114 114),(R Z7187 u64 64),(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R u4 Z561 4),Z3878,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R (R Z1415 u26 26) u27 27) u32 32),(R Z5056 u15 15),(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R (R Z1415 u26 26) u27 27) u32 32)⟩,⟨Z2278,Z6238,Z2278,Z2278⟩,⟨(R u57 Z2948 57),(R Z7587 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z752,(R Z4265 u26 26),Z752,Z752⟩,⟨(R u91 Z1591 91),(R Z5356 u26 26),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u103 Z2442 103),(R Z6530 u64 64),(R u103 Z2442 103),(R u103 Z2442 103)⟩,Z3205⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3470,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1058 117),Z4632,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1881 53),Z5794,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2710,Z6932,Z2710,Z2710⟩⟩,⟨⟨(R u4 Z345 4),Z3741,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1218,(R (R Z4943 u15 15) u26 26),Z1218,Z1218⟩,⟨(R u106 Z2176 106),Z6022,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u117 Z2847 117),(R Z7292 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4060 u15 15) u26 26),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u96 Z1439 96),Z5130,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2321,Z6322,Z2321,Z2321⟩,⟨(R u121 Z3027 121),(R Z7666 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u96 Z790 96),(R Z4302 u26 26),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u96 Z1644 96),(R (R Z5391 u26 26) u114 114),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2481,Z6594,Z2481,Z2481⟩,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u96 Z3309 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z916 u114 114),Z4404,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1706,(R Z5411 u26 26),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6698 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z174 68),Z3548,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1114,(R Z4676 u114 114),Z1114,Z1114⟩,⟨(R u104 Z1965 104),Z5831,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u117 Z2740 117),(R Z7043 u74 74),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3800,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1316,(R Z5021 u15 15),Z1316,Z1316⟩,⟨Z2221,(R Z6102 u74 74),Z2221,Z2221⟩,⟨(R u57 Z2916 57),Z7450,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4116 u15 15),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 Z1527 96),Z5230,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6414,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3096,(R Z7747 u64 64),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3372,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,Z4496,Z970,Z970⟩,⟨(R Z1790 u39 39),Z5561,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2662,(R Z6763 u64 64),Z2662,Z2662⟩⟩,⟨⟨Z225,Z3633,Z225,Z225⟩,⟨Z1151,Z4706,Z1151,Z1151⟩,⟨(R u104 (R u103 Z2060 103) 104),(R Z5860 u114 114),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R u53 Z2758 53),(R Z7133 u74 74),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u91 Z531 91),Z3858,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1381 91),(R Z5041 u15 15),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2248,Z6186,Z2248,Z2248⟩,⟨(R u121 Z2936 121),(R Z7511 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z740,Z4186,Z740,Z740⟩,⟨Z1568,Z5310,Z1568,Z1568⟩,⟨Z2428,Z6482,Z2428,Z2428⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7827,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3418,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),Z4608,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1848 68),Z5686,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2680,(R Z6855 u64 64),Z2680,Z2680⟩⟩,⟨⟨(R Z304 u39 39),Z3722,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1198,(R Z4907 u15 15),Z1198,Z1198⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5966,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u53 Z2810 53),(R Z7214 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3882,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1420 u26 26) u32 32),Z5065,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u106 Z2282 106),Z6266,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 Z2976 121),(R Z7629 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z756,(R Z4281 u26 26),Z756,Z756⟩,⟨Z1599,(R Z5360 u26 26),Z1599,Z1599⟩,⟨(R u103 Z2447 103),Z6538,(R u103 Z2447 103),(R u103 Z2447 103)⟩,Z3209⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3489,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1065 117),Z4640,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1907 117),(R Z5805 u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2716 u114 114),(R Z6970 u64 64),(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R u68 Z365 68),Z3757,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1223 96),(R (R Z4947 u15 15) u26 26),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6034,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R Z2881 u64 64),(R Z7361 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4086 u15 15),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1459,Z5183,Z1459,Z1459⟩,⟨Z2344,(R Z6346 u64 64),Z2344,Z2344⟩,⟨(R u121 Z3037 121),(R Z7681 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4306 u26 26),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 Z1648 96),(R Z5395 u26 26),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u104 Z2488 104),Z6618,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3319,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,Z4411,Z940,Z940⟩,⟨Z1735,(R Z5415 u26 26),Z1735,Z1735⟩,⟨Z2582,(R Z6708 u64 64),Z2582,Z2582⟩⟩,⟨⟨(R u1 Z186 1),Z3583,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1122,(R Z4686 u114 114),Z1122,Z1122⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z5839 u114 114),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u117 Z2744 117),(R Z7065 u74 74),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z3806,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R Z1335 u74 74),(R Z5025 u15 15),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2228,(R Z6122 u74 74),Z2228,Z2228⟩,⟨(R u57 Z2921 57),Z7466,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 (R Z700 u74 74) 78),(R Z4127 u26 26),(R u78 (R Z700 u74 74) 78),(R u78 (R Z700 u74 74) 78)⟩,⟨(R u78 Z1532 78),Z5251,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u106 Z2386 106),Z6438,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3100,Z7763,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3378,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),Z4508,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z1802 103),(R Z5572 u114 114),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2667,Z6786,Z2667,Z2667⟩⟩,⟨⟨Z251,Z3641,Z251,Z251⟩,⟨Z1161,Z4716,Z1161,Z1161⟩,⟨(R u104 (R u103 Z2065 103) 104),Z5864,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R u53 Z2762 53),(R Z7150 u74 74),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z541,Z3862,Z541,Z541⟩,⟨(R u91 Z1387 91),(R (R Z5045 u15 15) u114 114),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2264 u42 42),Z6206,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2940 121),Z7543,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z744,Z4224,Z744,Z744⟩,⟨(R u96 Z1583 96),(R Z5333 u26 26),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2434,(R Z6492 u64 64),Z2434,Z2434⟩,⟨Z3176,Z7843,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3425,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u68 Z1016 68),Z4616,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z5696 u114 114),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨Z2689,(R Z6880 u64 64),Z2689,Z2689⟩⟩,⟨⟨(R u103 Z322 103),Z3729,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨(R Z1208 u32 32),(R Z4928 u15 15),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2123 121),Z5982,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2833 117),Z7245,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3886,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5081 u26 26),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2293,(R Z6290 u64 64),Z2293,Z2293⟩,⟨Z2999,Z7641,Z2999,Z2999⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4288 u26 26),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u96 Z1636 96),(R Z5383 u26 26),(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨Z2458,Z6561,Z2458,Z2458⟩,Z3231⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3496,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1076,Z4648,Z1076,Z1076⟩,⟨(R u117 Z1914 117),Z5810,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2724 53),(R Z7000 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3762,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1235,(R (R Z4951 u15 15) u26 26),Z1235,Z1235⟩,⟨Z2194,Z6054,Z2194,Z2194⟩,⟨(R (R Z2885 u40 40) u64 64),(R Z7397 u64 64),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4091 u15 15),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1470,(R Z5194 u26 26),Z1470,Z1470⟩,⟨Z2348,Z6358,Z2348,Z2348⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7687 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4312 u26 26),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1652 96),(R Z5399 u26 26),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u104 Z2494 104),Z6634,(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3337,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z945 91),Z4420,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u106 Z1743 106),Z5527,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2634,(R Z6733 u74 74),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z206 65),Z3591,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1126,(R Z4691 u114 114),Z1126,Z1126⟩,⟨(R u104 (R u103 Z2012 103) 104),Z5846,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R u117 Z2750 117),(R Z7093 u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z493,Z3828,Z493,Z493⟩,⟨(R Z1339 u74 74),(R Z5031 u15 15),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2236,(R Z6142 u74 74),Z2236,Z2236⟩,⟨(R u57 Z2928 57),Z7483,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 (R Z704 u74 74) 78),Z4158,(R u78 (R Z704 u74 74) 78),(R u78 (R Z704 u74 74) 78)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R Z5286 u114 114),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6450,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3104,(R Z7768 u64 64),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3385,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),Z4592,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1815,Z5578,Z1815,Z1815⟩,⟨Z2671,Z6803,Z2671,Z2671⟩⟩,⟨⟨(R u78 Z262 78),Z3647,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1177,Z4724,Z1177,Z1177⟩,⟨(R u104 Z2072 104),Z5868,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u117 Z2783 117),(R Z7167 u74 74),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3874,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1391 91),(R Z5049 u15 15),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u106 Z2270 106),Z6226,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z2944 121),Z7567,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z748,Z4243,Z748,Z748⟩,⟨(R u96 Z1587 96),(R Z5338 u26 26),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u103 Z2438 103),Z6514,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R Z3181 u64 64),(R Z7850 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3441,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u53 Z1032 53),Z4624,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5705,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨Z2698,Z6902,Z2698,Z2698⟩⟩,⟨⟨Z334,Z3735,Z334,Z334⟩,⟨(R u96 Z1213 96),(R Z4935 u15 15),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2163 106),Z5998,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u117 Z2843 117),(R Z7277 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z619,(R Z4056 u15 15),Z619,Z619⟩,⟨(R u96 Z1431 96),(R Z5086 u26 26),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2316,Z6306,Z2316,Z2316⟩,⟨(R u57 Z3010 57),(R Z7651 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4294 u26 26),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1640 96),(R Z5387 u26 26),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2477 u64 64),(R Z6568 u64 64),(R Z2477 u64 64),(R Z2477 u64 64)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3505,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1093,Z4656,Z1093,Z1093⟩,⟨(R Z1945 u40 40),(R Z5817 u114 114),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u53 Z2728 53),(R Z7021 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3778,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R u121 Z1268 121),(R Z4975 u15 15),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2204,Z6070,Z2204,Z2204⟩,⟨(R u104 Z2897 104),Z7429,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z651,(R (R Z4098 u15 15) u114 114),Z651,Z651⟩,⟨Z1495,(R Z5201 u26 26),Z1495,Z1495⟩,⟨Z2362,Z6374,Z2362,Z2362⟩,⟨(R Z3074 u64 64),Z7702,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z885 u26 26),Z4390,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u96 Z1656 96),(R (R Z5403 u26 26) u114 114),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2503,(R Z6650 u64 64),Z2503,Z2503⟩,(R u96 Z3299 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31120 ok31120)
