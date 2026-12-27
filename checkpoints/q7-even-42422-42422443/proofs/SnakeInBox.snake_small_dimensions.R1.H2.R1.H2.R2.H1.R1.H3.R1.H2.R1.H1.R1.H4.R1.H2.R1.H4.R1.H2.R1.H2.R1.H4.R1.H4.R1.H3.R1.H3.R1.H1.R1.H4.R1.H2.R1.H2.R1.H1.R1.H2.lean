import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s18355 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 113261375242286) (lf 286727) (lf 286727)) (node (lf 26941055082509) (lf 8560036935707285307424) (lf 26941055082509) (lf 26941055082509)) (lf 66526426882121) (lf 3178809)) (node (node (lf 112711552835723) (lf 125358687682646) (lf 112711552835723) (lf 112711552835723)) (lf 104465954029718) (lf 132506789404901) (lf 3219847)) (node (node (lf 5973155865) (lf 7010510422517748121612) (lf 5973155865) (lf 5973155865)) (lf 918844288368394372) (lf 17114718439) (lf 139646903238708)) (node (node (lf 105014032031887) (lf 7010501419716539875348) (lf 105014032031887) (lf 105014032031887)) (lf 121509793800333) (lf 17114710206) (lf 1144046255673950320))) (node (node (node (lf 122887) (lf 125351037141044) (lf 122887) (lf 122887)) (node (lf 8707709976289488486540) (lf 990906277968871456) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 120960977551514) (lf 3375445)) (node (node (lf 7600770206283894702214) (lf 131956831289446) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 33539064504365) (lf 892971) (lf 9060122652)) (node (node (lf 50031738724379) (lf 1044956069225103372) (lf 50031738724379) (lf 50031738724379)) (lf 5973286983) (lf 132506789224625) (lf 1026932874152804428)) (node (node (lf 55528894275619) (lf 7674701299961603538964) (lf 55528894275619) (lf 55528894275619)) (lf 131405666967695) (lf 3178761) (lf 14362001436))) (node (node (node (lf 1187975) (lf 14630469690) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715651726) (lf 990888686185218086) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 8523472927) (lf 3457381)) (node (node (lf 11879456911) (lf 120958627897400) (lf 11879456911) (lf 11879456911)) (lf 69823216607263) (lf 7584194661) (lf 94566925942828)) (node (node (lf 33537319477261) (lf 6051252710184853962766) (lf 33537319477261) (lf 33537319477261)) (lf 15638077641) (lf 7852564533) (lf 981902375437156438)) (node (node (lf 1035923583082487942) (lf 6789140491931134230550) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 132505178579145) (lf 3293463) (lf 113260301500446))) (node (node (node (lf 1812045835) (lf 117661569302606) (lf 1812045835) (lf 1812045835)) (node (lf 16174686383) (lf 8560145037491505184828) (lf 16174686383) (lf 16174686383)) (lf 1892455) (lf 3482023)) (node (node (lf 1220740) (lf 7231790286609372577804) (lf 1220740) (lf 1220740)) (lf 1548465) (lf 16980484301) (lf 11678048302)) (node (node (lf 4228128799) (lf 7010609502809062080526) (lf 4228128799) (lf 4228128799)) (lf 42336231399437) (lf 136904835801273) (lf 15301927012)) (node (node (lf 15637749925) (lf 7010483408616565243930) (lf 15637749925) (lf 15637749925)) (lf 12544308436063486623764) (lf 3457325) (lf 11543199788)))) (node (node (node (node (lf 1138823) (lf 125356003328046) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307651596) (lf 6936804522011184791584) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 136903762043081) (lf 3391803)) (node (node (lf 7527046280383705464964) (lf 138552827412566) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1405154423310975000) (lf 136904835915945) (lf 3441021)) (node (node (lf 14563877015) (lf 6936804511016068513804) (lf 14563877015) (lf 14563877015)) (lf 127007486189767) (lf 17114718383) (lf 119855693643834)) (node (node (lf 855771350710796430) (lf 6936768486617095995412) (lf 855771350710796430) (lf 855771350710796430)) (lf 8117504253868195217548) (lf 16980582641) (lf 86865311154204))) (node (node (node (lf 1171591) (lf 15435874356) (lf 1171591) (lf 1171591)) (node (lf 26941189349415) (lf 6789194542823244169252) (lf 26941189349415) (lf 26941189349415)) (lf 16913244378) (lf 3539285)) (node (node (lf 1140973581) (lf 136355548954736) (lf 1140973581) (lf 1140973581)) (lf 68723570860077) (lf 811083) (lf 1105948)) (node (node (lf 120407194820747) (lf 7010429358823966933006) (lf 120407194820747) (lf 120407194820747)) (lf 7047028805) (lf 1007735) (lf 981897977390645326)) (node (node (lf 88255274414891845003001860) (lf 7674737328758622568468) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 936862535504150670) (lf 3293449) (lf 16107044892))) (node (node (node (lf 1253509) (lf 16107044922) (lf 1253509) (lf 1253509)) (node (lf 62125695688749) (lf 990896382766727206) (lf 62125695688749) (lf 62125695688749)) (lf 811043) (lf 3457383)) (node (node (lf 14026940557) (lf 120960775381080) (lf 14026940557) (lf 14026940557)) (lf 12819226783) (lf 8389501029) (lf 981879285692973100)) (node (node (lf 10478020865789331144716) (lf 6936696425724523053070) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 6107537483) (lf 8121147479) (lf 14362402902)) (node (node (lf 3825541159) (lf 6936804516513626652694) (lf 3825541159) (lf 3825541159)) (lf 8855378520966094717072) (lf 3522845) (lf 125354929586206))) (node (node (node (lf 11476770955) (lf 136353267253326) (lf 11476770955) (lf 11476770955)) (node (lf 16174686377) (lf 990910677894496316) (lf 16174686377) (lf 16174686377)) (lf 131407277777095) (lf 3424627)) (node (node (lf 10671562903) (lf 990874390789013516) (lf 10671562903) (lf 10671562903)) (lf 1515681) (lf 7584211047) (lf 1135002772535476270)) (node (node (lf 34636696870927) (lf 6936651393026784149524) (lf 34636696870927) (lf 34636696870927)) (lf 12249124497688531337228) (lf 1007707) (lf 16644087928)) (node (node (lf 1400875) (lf 990895282449776666) (lf 1400875) (lf 1400875)) (lf 48934106587207) (lf 3457327) (lf 119858310889516)))) (node (node (node (node (lf 106501) (lf 138550143057966) (lf 106501) (lf 106501)) (node (lf 103915460059277) (lf 990895282852429856) (lf 103915460059277) (lf 103915460059277)) (lf 136354006220952) (lf 3522875)) (node (node (lf 81605370651179753903570950) (lf 131956025983066) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 2039993) (lf 9150666052579048063176) (lf 3359103)) (node (node (lf 14563942553) (lf 990895281510252556) (lf 14563942553) (lf 14563942553)) (lf 127008023109831) (lf 13577312605488510992464) (lf 1105978)) (node (node (lf 1297054836638056472) (lf 7674674278363839266836) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 1695823) (lf 139654890193136) (lf 1144001175226662940))) (node (node (node (lf 139271) (lf 17046683700) (lf 139271) (lf 139271)) (node (lf 34637770711055) (lf 7010591500505180471332) (lf 34637770711055) (lf 34637770711055)) (lf 8523571287) (lf 3440987)) (node (node (lf 2214731789) (lf 139654620758136) (lf 2214731789) (lf 2214731789)) (lf 68723570810909) (lf 1958125) (lf 139646903238684)) (node (node (lf 18143888236565) (lf 6936651389728249266190) (lf 18143888236565) (lf 18143888236565)) (lf 13490512069) (lf 13651140118578578866258) (lf 1144027563976278094)) (node (node (lf 125355869642884) (lf 6936669408524805292054) (lf 125355869642884) (lf 125355869642884)) (lf 1712209) (lf 3260685) (lf 1035953265466703900))) (node (node (node (lf 1384593) (lf 1135039055815114810) (lf 1384593) (lf 1384593)) (node (lf 11215841098488869093392) (lf 990896383437815856) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 107598678076773038304280612) (lf 3391851)) (node (node (lf 7674638256168252850316) (lf 7010402336126691033100) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 17114325167) (lf 8389500973) (lf 1135001673023848492)) (node (node (lf 18144022454287) (lf 6789149494732342476814) (lf 18144022454287) (lf 18144022454287)) (lf 14698520779) (lf 2039929) (lf 1135024762768031830)) (node (node (lf 7046766629) (lf 7674692293861860409366) (lf 7046766629) (lf 7046766629)) (lf 5839167571) (lf 3277089) (lf 138549069316126))) (node (node (node (lf 13624270987) (lf 14630469716) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286613) (lf 1044956072983199812) (lf 33538930286613) (lf 33538930286613)) (lf 130857387475110) (lf 3252619)) (node (node (lf 963857191877664902) (lf 6493974566855176880140) (lf 963857191877664902) (lf 963857191877664902)) (lf 13356277955) (lf 8523735143) (lf 117656670355508)) (node (node (lf 2080563215) (lf 990876590349172756) (lf 2080563215) (lf 2080563215)) (lf 112713566560397) (lf 14020088513050675347516) (lf 17046683653)) (node (node (lf 3959775267) (lf 990910675612794906) (lf 3959775267) (lf 3959775267)) (lf 14497276102) (lf 3244337) (lf 136350985551916)))) (node (node (node (node (lf 1155205) (lf 131948912001076) (lf 1155205) (lf 1155205)) (node (lf 130304812884133) (lf 7969849211738563002400) (lf 130304812884133) (lf 130304812884133)) (lf 121510733373595) (lf 3457357)) (node (node (lf 96217938911371) (lf 126459138850916) (lf 96217938911371) (lf 96217938911371)) (lf 94905178124558541550600218) (lf 9150666052579047833768) (lf 3473791)) (node (node (lf 32437673631771) (lf 990896381021896716) (lf 32437673631771) (lf 32437673631771)) (lf 8486466157489772093574) (lf 132507192074449) (lf 927853682350473292)) (node (node (lf 10805829777) (lf 7969840197942238478356) (lf 10805829777) (lf 10805829777)) (lf 114912858300615) (lf 3449251) (lf 475164))) (node (node (node (lf 598033) (lf 13825065018) (lf 598033) (lf 598033)) (node (lf 96218744414351) (lf 990895283120865316) (lf 96218744414351) (lf 96218744414351)) (lf 8523571231) (lf 3318163)) (node (node (lf 5436088337) (lf 855771896774901792) (lf 5436088337) (lf 5436088337)) (lf 1564735) (lf 1958059) (lf 10604290078)) (node (node (lf 33537051025429) (lf 5903651735997144842254) (lf 33537051025429) (lf 33537051025429)) (lf 14027399365) (lf 8389566565) (lf 125353251864660)) (node (node (lf 10847144904496058220550) (lf 6936696430122569564182) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 132505178595533) (lf 3178773) (lf 94568603549726))) (node (node (node (lf 1646761) (lf 131955086458956) (lf 1646761) (lf 1646761)) (node (lf 11879702701) (lf 990895284463042616) (lf 11879702701) (lf 11879702701)) (lf 129757943210148) (lf 3375473)) (node (node (lf 46732801187861) (lf 5903624713299868942348) (lf 46732801187861) (lf 46732801187861)) (lf 1564857) (lf 16175177901) (lf 95666437783598)) (node (node (lf 34636831121431) (lf 6936768483318561112078) (lf 34636831121431) (lf 34636831121431)) (lf 13893197963) (lf 13872496543863466033208) (lf 1035947769988956250)) (node (node (lf 11342766245) (lf 990896381692985366) (lf 11342766245) (lf 11342766245)) (lf 46734814781461) (lf 3162407) (lf 9150620975343705309214))) (node (node (node (lf 1155085) (lf 16643981396) (lf 1155085) (lf 1155085)) (lf 11363716799950764670996) (lf 66528037642343) (lf 3449251)) (node (node (lf 3825410071) (lf 990879888347234316) (lf 3825410071) (lf 3825410071)) (lf 46734412161093) (lf 16175194343) (lf 125353251864628)) (node (node (lf 88521357615247) (lf 7010483405318030360596) (lf 88521357615247) (lf 88521357615247)) (lf 130306960662733) (lf 16980353213) (lf 1135032459349426276)) (node (node (lf 11745452171) (lf 7010501426313609642016) (lf 11745452171) (lf 11745452171)) (lf 14430027926) (lf 3424565) (lf 11677368366))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 11677630510) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538393350157) (lf 7010555469509138186272) (lf 33538393350157) (lf 33538393350157)) (lf 66526426882073) (lf 3277113)) (node (node (lf 112711552868493) (lf 126458199326806) (lf 112711552868493) (lf 112711552868493)) (lf 1515577) (lf 136904835916005) (lf 3375485)) (node (node (lf 10268893333) (lf 7010555458514021908492) (lf 10268893333) (lf 10268893333)) (lf 1026930679425286276) (lf 16040911055) (lf 112159112134714)) (node (node (lf 855771900802187414) (lf 8560027921910960783380) (lf 855771900802187414) (lf 855771900802187414)) (lf 130305886822541) (lf 2089213) (lf 774706000279355420))) (node (node (node (lf 188423) (lf 14362001460) (lf 188423) (lf 188423)) (node (lf 8707709974640019669132) (lf 8560226086891635212320) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14698496154) (lf 3391829)) (node (node (lf 7600842263877932630150) (lf 136354877866086) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 33539064504349) (lf 909411) (lf 229381)) (node (node (lf 50031738740763) (lf 5903624714399380570126) (lf 50031738740763) (lf 50031738740763)) (lf 7047028807) (lf 8892402629997261095088) (lf 1144026464464650316)) (node (node (lf 29140078370853) (lf 7969849205141493235732) (lf 29140078370853) (lf 29140078370853)) (lf 113813078204559) (lf 3211529) (lf 14630469660))) (node (node (node (lf 1253511) (lf 1135026961187029050) (lf 1253511) (lf 1253511)) (node (lf 8781505959783715618958) (lf 8560081975002093977638) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 827491) (lf 3359079)) (node (node (lf 14026940559) (lf 972880880249536572) (lf 14026940559) (lf 14026940559)) (lf 1564847) (lf 8389533805) (lf 918828890909671468)) (node (node (lf 33537050976269) (lf 6125039686479826386958) (lf 33537050976269) (lf 33537050976269)) (lf 15638143177) (lf 7852433461) (lf 14362001413)) (node (node (lf 1384489) (lf 6936714444521079078934) (lf 1384489) (lf 1384489)) (lf 132505178579089) (lf 3375389) (lf 10603888670))) (node (node (node (lf 1812062219) (lf 119860592590926) (lf 1812062219) (lf 1812062219)) (node (lf 11879686313) (lf 7674728343549600366652) (lf 11879686313) (lf 11879686313)) (lf 108203214782563847118798918) (lf 3539313)) (node (node (lf 10256524826167014998022) (lf 990873291277369356) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1548449) (lf 16980484269) (lf 1026916381478387758)) (node (node (lf 17044242358287) (lf 990896381156114446) (lf 17044242358287) (lf 17044242358287)) (lf 12248998395249496195084) (lf 136904768684216) (lf 15436128358)) (node (node (lf 15637815465) (lf 990879889286758426) (lf 15637815465) (lf 15637815465)) (lf 102762974708232082422267924) (lf 3522861) (lf 112161729380396)))) (node (node (node (node (lf 1597575) (lf 126455514972206) (lf 1597575) (lf 1597575)) (node (lf 90673421238057828838834188) (lf 7010591498306157215776) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 136903762043033) (lf 3440955)) (node (node (lf 918828891447050372) (lf 139652339056726) (lf 918828891447050372) (lf 918828891447050372)) (lf 1405189058262794264) (lf 136904835899593) (lf 3473789)) (node (node (lf 10805780629) (lf 7010609501709550452748) (lf 10805780629) (lf 10805780629)) (lf 118211393151171) (lf 16040714415) (lf 475141)) (node (node (lf 1318945) (lf 7010555462912068419604) (lf 1318945) (lf 1318945)) (lf 8707800064226900869260) (lf 2072825) (lf 10603446300))) (node (node (node (lf 1237127) (lf 16107044916) (lf 1237127) (lf 1237127)) (node (lf 34637904994343) (lf 6936768495413189017636) (lf 34637904994343) (lf 34637904994343)) (lf 138553297944780) (lf 3424599)) (node (node (lf 2214731791) (lf 138554572243056) (lf 2214731791) (lf 2214731791)) (lf 68723570860061) (lf 811051) (lf 125353251864604)) (node (node (lf 10604470410) (lf 990873291411587086) (lf 10604470410) (lf 10604470410)) (lf 5973352521) (lf 974947) (lf 13825515598)) (node (node (lf 125905692598437) (lf 990906277163565076) (lf 125905692598437) (lf 125905692598437)) (lf 1071971074416656526) (lf 3326217) (lf 16643981340))) (node (node (node (lf 1384581) (lf 16643981370) (lf 1384581) (lf 1384581)) (node (lf 62125695688745) (lf 6936804530807277813808) (lf 62125695688745) (lf 62125695688745)) (lf 1876069) (lf 3506535)) (node (node (lf 11879587985) (lf 5903597691702104670220) (lf 11879587985) (lf 11879587985)) (lf 17114325167) (lf 7315693645) (lf 11543814188)) (node (node (lf 10478020867438799912972) (lf 7010483402019495477262) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 6107553867) (lf 8523800679) (lf 1026938371710943318)) (node (node (lf 7046766631) (lf 7010609507207108591638) (lf 7046766631) (lf 7046766631)) (lf 1080978823360118928) (lf 3178785) (lf 126454441230366))) (node (node (node (lf 13624254603) (lf 138552290541646) (lf 13624254603) (lf 13624254603)) (node (lf 16174686353) (lf 1044956072446328892) (lf 16174686353) (lf 16174686353)) (lf 128108608413863) (lf 3473779)) (node (node (lf 118208171548823) (lf 5903651734897633214476) (lf 118208171548823) (lf 118208171548823)) (lf 1450145) (lf 8523751535) (lf 8925954100)) (node (node (lf 2080595983) (lf 990874391325884436) (lf 2080595983) (lf 2080595983)) (lf 114912724082885) (lf 1007675) (lf 16644104312)) (node (node (lf 3154485291) (lf 7969849208440028119066) (lf 3154485291) (lf 3154485291)) (lf 5839151175) (lf 3522863) (lf 125355869110316)))) (node (node (node (node (lf 172037) (lf 139649654702126) (lf 172037) (lf 172037)) (node (lf 103915728511141) (lf 7231979448788838760480) (lf 103915728511141) (lf 103915728511141)) (lf 136354006106264) (lf 3350935)) (node (node (lf 81605370723237347941498886) (lf 136354072559706) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 34638576050203) (lf 9150666052579048063144) (lf 3383707)) (node (node (lf 14564139161) (lf 8560136003903971360780) (lf 14564139161) (lf 14564139161)) (lf 7896134315035445444742) (lf 13577312605488510992432) (lf 125353251864634)) (node (node (lf 1297054836638023696) (lf 8560117993903508357140) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 5436465227) (lf 3195139) (lf 11543085084))) (node (node (node (lf 204807) (lf 1144039658134208564) (lf 204807) (lf 204807)) (node (lf 91277957943850287122169894) (lf 8560118002699601379364) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 6107619359) (lf 3473755)) (node (node (lf 3288473613) (lf 139654889193596) (lf 3288473613) (lf 3288473613)) (lf 68723570745373) (lf 1941707) (lf 927828393717252126)) (node (node (lf 18143888236557) (lf 7010438366023221690382) (lf 18143888236557) (lf 18143888236557)) (lf 14027399367) (lf 8389599349) (lf 119855693643860)) (node (node (lf 1368103) (lf 7010456384819777716246) (lf 1368103) (lf 1368103)) (lf 62127843434573) (lf 3162383) (lf 1117018059967332380))) (node (node (node (lf 1646737) (lf 1144052852273938490) (lf 1646737) (lf 1646737)) (node (lf 11216124826914795126824) (lf 990906279042613296) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 107598678076771388835266596) (lf 3441003)) (node (node (lf 1543675923) (lf 7674485122781442850828) (lf 1543675923) (lf 1543675923)) (lf 17114325151) (lf 7315497005) (lf 1144008872278605868)) (node (node (lf 34636831121435) (lf 6936723447322287325198) (lf 34636831121435) (lf 34636831121435)) (lf 13758980235) (lf 66528440164409) (lf 1144031962022789206)) (node (node (lf 3825606697) (lf 7969840199041750106134) (lf 3825606697) (lf 3825606697)) (lf 6107603027) (lf 3178789) (lf 139648580960286))) (node (node (node (lf 11476885643) (lf 15301640276) (lf 11476885643) (lf 11476885643)) (node (lf 31339638464533) (lf 1044956073117417542) (lf 31339638464533) (lf 31339638464533)) (lf 1908841) (lf 3375481)) (node (node (lf 1253401) (lf 6936696424625011425292) (lf 1253401) (lf 1253401)) (lf 111063963566275) (lf 7449927759) (lf 119855693643828)) (node (node (lf 4228112407) (lf 6051252713483388846100) (lf 4228112407) (lf 4228112407)) (lf 121510062301381) (lf 1711436586065756220) (lf 17046741118)) (node (node (lf 3959775243) (lf 1044956070164627482) (lf 3959775243) (lf 3959775243)) (lf 14497276054) (lf 3260721) (lf 138550008840236)))) (node (node (node (node (lf 1220741) (lf 13690830900) (lf 1220741) (lf 1220741)) (node (lf 6936768500368374268044) (lf 990896382364074016) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14765744330) (lf 3490125)) (node (node (lf 113810124955787) (lf 131956697071716) (lf 113810124955787) (lf 113810124955787)) (lf 11585104750433446215706) (lf 9150666052578913616040) (lf 3506559)) (node (node (lf 50029859676187) (lf 8560145011103226118156) (lf 50029859676187) (lf 50029859676187)) (lf 1646665) (lf 16175194321) (lf 963882479369502796)) (node (node (lf 88521290481808) (lf 990895282047123476) (lf 88521290481808) (lf 88521290481808)) (lf 114912858300559) (lf 3514795) (lf 13690830876))) (node (node (node (lf 598041) (lf 688186) (lf 598041) (lf 598041)) (node (lf 131403384938639) (lf 8560172045895129923620) (lf 131403384938639) (lf 131403384938639)) (lf 8523538511) (lf 3514795)) (node (node (lf 5436219409) (lf 972865487086747680) (lf 5436219409) (lf 5436219409)) (lf 34638576082975) (lf 1663147) (lf 10604306462)) (node (node (lf 33537051025421) (lf 6936669404126758780942) (lf 33537051025421) (lf 33537051025421)) (lf 14564270277) (lf 8389566549) (lf 126452763508820)) (node (node (lf 11745435815) (lf 7010483406417541988374) (lf 11745435815) (lf 11745435815)) (lf 114912858316945) (lf 3195157) (lf 95668115193886))) (node (node (node (lf 7379454317793767374980) (lf 136353133035596) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 132503030849709) (lf 8560136028093227171896) (lf 132503030849709) (lf 132503030849709)) (lf 1062977070777794724) (lf 3408241)) (node (node (lf 83417800140907063963435012) (lf 6051198665889813790732) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1564849) (lf 16980484325) (lf 11677319173)) (node (node (lf 2214846487) (lf 7010555459613533536270) (lf 2214846487) (lf 2214846487)) (lf 14698504387) (lf 13872496542763149099064) (lf 1135026961791287386)) (node (node (lf 11879653543) (lf 990900779739562006) (lf 11879653543) (lf 11879653543)) (lf 48933972254741) (lf 3260711) (lf 9371981904228622581790))) (node (node (node (lf 42334217805837) (lf 16912449620) (lf 42334217805837) (lf 42334217805837)) (lf 1515671) (lf 66528037642341) (lf 3473785)) (node (node (lf 2214797333) (lf 6936714439023520940044) (lf 2214797333) (lf 2214797333)) (lf 55531042054213) (lf 17114734831) (lf 131950321729588)) (node (node (lf 105014166282395) (lf 990879888884105236) (lf 105014166282395) (lf 105014166282395)) (lf 121510062301325) (lf 139104060407996) (lf 1144039658604183652)) (node (node (lf 95669055742090) (lf 6494001599448057430048) (lf 95669055742090) (lf 95669055742090)) (lf 1777753) (lf 3473717) (lf 1135002771930906670))))) (node (node (node (node (node (lf 1138821) (lf 117659421818926) (lf 1138821) (lf 1138821)) (node (lf 33538124849165) (lf 7674638256163890004000) (lf 33538124849165) (lf 33538124849165)) (lf 66526426865737) (lf 3309881)) (node (node (lf 774698310208405636) (lf 131955757547606) (lf 774698310208405636) (lf 774698310208405636)) (lf 66524279119913) (lf 136905372803303) (lf 3391869)) (node (node (lf 10805780631) (lf 7674638245168773726220) (lf 10805780631) (lf 10805780631)) (lf 1630279) (lf 16040911023) (lf 8926167098)) (node (node (lf 855771900802187406) (lf 7010510426915794632724) (lf 855771900802187406) (lf 855771900802187406)) (lf 130306960629901) (lf 2089209) (lf 783713199668314140))) (node (node (node (lf 319495) (lf 14630469684) (lf 319495) (lf 319495)) (node (lf 8707709976289488437388) (lf 8560262115688654241824) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 139103053766861) (lf 3424597)) (node (node (lf 7600842271574581174406) (lf 138553901154406) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 68723570860085) (lf 909387) (lf 1089564)) (node (node (lf 50031738707987) (lf 6124985643284297842702) (lf 50031738707987) (lf 50031738707987)) (lf 5436416069) (lf 974965) (lf 963883578881130574)) (node (node (lf 55528894341157) (lf 990896381558767636) (lf 55528894341157) (lf 55528894341157)) (lf 131405532684431) (lf 3227913) (lf 15301640220))) (node (node (node (lf 1646727) (lf 15301640250) (lf 1646727) (lf 1646727)) (node (lf 8781505959233624260750) (lf 8560118003799113007142) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 843875) (lf 3408231)) (node (node (lf 10805715085) (lf 972881979761164350) (lf 10805715085) (lf 10805715085)) (lf 1564831) (lf 7584194637) (lf 94566926155820)) (node (node (lf 10478020867438799962132) (lf 6493974567954688507918) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 1663051) (lf 8523817079) (lf 14362386518)) (node (node (lf 2751782949) (lf 6936723451720333836310) (lf 2751782949) (lf 2751782949)) (lf 1080978823360118984) (lf 3473693) (lf 117658348077086))) (node (node (node (lf 9597722763) (lf 126457662455886) (lf 9597722763) (lf 9597722763)) (node (lf 11879686289) (lf 990899682778054716) (lf 11879686289) (lf 11879686289)) (lf 108203214782563847118798886) (lf 3359091)) (node (node (lf 10256777027746147745798) (lf 8559955859918876213260) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12416589985) (lf 15906480301) (lf 1080959577006932014)) (node (node (lf 34636696870935) (lf 990900779202691086) (lf 34636696870935) (lf 34636696870935)) (lf 12249124497688531386380) (lf 1024123) (lf 16107217008)) (node (node (lf 15637881001) (lf 8560009910810986151962) (lf 15637881001) (lf 15637881001)) (lf 12544308436063486509076) (lf 3359023) (lf 11543412780)))) (node (node (node (node (lf 1597579) (lf 131953073193006) (lf 1597579) (lf 1597579)) (node (lf 103915460059301) (lf 8560118000500578123808) (lf 103915460059301) (lf 103915460059301)) (lf 136354006221000) (lf 3473723)) (node (node (lf 918828891648401540) (lf 125358956118106) (lf 918828891648401540) (lf 918828891648401540)) (lf 1515689) (lf 136904835899561) (lf 3506557)) (node (node (lf 12416393365) (lf 7674692288364302270476) (lf 12416393365) (lf 12416393365)) (lf 127007486173379) (lf 1974385) (lf 1089594)) (node (node (lf 10625473221738958618640) (lf 990888684977258516) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 8707854109071898132620) (lf 2072817) (lf 1035914782559158300))) (node (node (node (lf 1368199) (lf 16643981364) (lf 1368199) (lf 1368199)) (node (lf 26941189316623) (lf 7010555471708161441828) (lf 26941189316623) (lf 26941189316623)) (lf 16913244364) (lf 3359067)) (node (node (lf 3288473615) (lf 139654083887216) (lf 3288473615) (lf 3288473615)) (lf 33538661785629) (lf 614443) (lf 131950321729564)) (node (node (lf 14631026843) (lf 5682272792713718054926) (lf 14631026843) (lf 14631026843)) (lf 7047094345) (lf 974931) (lf 1035941172919189582)) (node (node (lf 94569275629700) (lf 1044956069761974292) (lf 94569275629700) (lf 94569275629700)) (lf 1071971074416623758) (lf 3195149) (lf 16912449564))) (node (node (node (lf 1646725) (lf 16912449594) (lf 1646725) (lf 1646725)) (node (lf 62125695688721) (lf 8560118009296671146032) (lf 62125695688721) (lf 62125695688721)) (lf 57731139018789) (lf 3309929)) (node (node (lf 14027071633) (lf 6124958620587021942796) (lf 14027071633) (lf 14027071633)) (lf 17114325151) (lf 7315693613) (lf 11543830572)) (node (node (lf 1302559) (lf 7674566188674247294990) (lf 1302559) (lf 1302559)) (lf 13893214411) (lf 8523800663) (lf 1035945570965700694)) (node (node (lf 3288670245) (lf 7231970436092025864214) (lf 3288670245) (lf 3288670245)) (lf 1080978823360086160) (lf 3211553) (lf 131951999451166))) (node (node (node (lf 10403045515) (lf 139651802185806) (lf 10403045515) (lf 10403045515)) (node (lf 8855234388183685070992) (lf 990906279982137406) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 130857454854342) (lf 3506547)) (node (node (lf 14429659287) (lf 6936669403027247153164) (lf 14429659287) (lf 14429659287)) (lf 855787295642878112) (lf 7584211023) (lf 112159112134708)) (node (node (lf 4228112411) (lf 5903651739295679725588) (lf 4228112411) (lf 4228112411)) (lf 114912724082829) (lf 2072701) (lf 16912523388)) (node (node (lf 3959791659) (lf 990896381961420826) (lf 3959791659) (lf 3959791659)) (lf 103367511405016791359471638) (lf 3178801) (lf 126455380754476)))) (node (node (node (node (lf 303109) (lf 9372080992216517935150) (lf 303109) (lf 303109)) (node (lf 130304007577741) (lf 7305766425083811184672) (lf 130304007577741) (lf 130304007577741)) (lf 1794139) (lf 3547567)) (node (node (lf 96217938927759) (lf 138553095848026) (lf 96217938927759) (lf 96217938927759)) (lf 11585104751533025091626) (lf 8855486620552901755048) (lf 3408255)) (node (node (lf 7969822190145161576596) (lf 7674701295563557027852) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8486430125394151096454) (lf 13577312605488510795824) (lf 131950321729594)) (node (node (lf 1297054836503805968) (lf 7010609506107596963860) (lf 1297054836503805968) (lf 1297054836503805968)) (lf 5436465223) (lf 3260675) (lf 11677319196))) (node (node (node (lf 598023) (lf 1135039055815114804) (lf 598023) (lf 598023)) (node (lf 91277957943849737030778894) (lf 7010609514903689986084) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 8523571279) (lf 3490139)) (node (node (lf 5435957261) (lf 855765299705135124) (lf 5435957261) (lf 5435957261)) (lf 16980091053) (lf 1941675) (lf 963857190736281630)) (node (node (lf 33537319477275) (lf 7305586271203111387150) (lf 33537319477275) (lf 33537319477275)) (lf 14564270279) (lf 8121131109) (lf 1089620)) (node (node (lf 10846892702916925472774) (lf 990876590483390486) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12396576851988690042896) (lf 3211535) (lf 1117019159478976540))) (node (node (node (lf 1384601) (lf 13690896460) (lf 1384601) (lf 1384601)) (node (lf 11216124826914795094032) (lf 1044956071641022512) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 128108474179749) (lf 3457387)) (node (node (lf 1812111379) (lf 990869992742436876) (lf 1812111379) (lf 1812111379)) (lf 140200551768223) (lf 16175177957) (lf 95666437521454)) (node (node (lf 2214846491) (lf 7305658328797149446158) (lf 2214846491) (lf 2214846491)) (lf 13893198019) (lf 13872496543863466164312) (lf 14630821978)) (node (node (lf 7046832169) (lf 990895282181341206) (lf 7046832169) (lf 7046832169)) (lf 48933972369477) (lf 3227941) (lf 8486529181489698734110))) (node (node (node (lf 13624369291) (lf 15435874388) (lf 13624369291) (lf 13624369291)) (node (lf 33538661720085) (lf 990910679236673616) (lf 33538661720085) (lf 33538661720085)) (lf 62129454243941) (lf 3408249)) (node (node (lf 1677910037) (lf 7010483400919983849484) (lf 1677910037) (lf 1677910037)) (lf 1613893) (lf 8523735119) (lf 1089588)) (node (node (lf 4228112399) (lf 6789122476433113088020) (lf 4228112399) (lf 4228112399)) (lf 130306155323589) (lf 1711436586065690684) (lf 17046683655)) (node (node (lf 11745468587) (lf 6789140497428692369440) (lf 11745468587) (lf 11745468587)) (lf 118761685827734) (lf 3309873) (lf 139649520484396)))) (node (node (node (node (lf 1351813) (lf 13825065012) (lf 1351813) (lf 1351813)) (node (lf 8707709976289488486564) (lf 8560145022098342395936) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14765744282) (lf 3539277)) (node (node (lf 113811198828687) (lf 136354743648356) (lf 113811198828687) (lf 113811198828687)) (lf 11585104751532957843482) (lf 909421) (lf 3539327)) (node (node (lf 32437539397651) (lf 990906276626694156) (lf 32437539397651) (lf 32437539397651)) (lf 4899528773) (lf 132507057856721) (lf 981896877879017548)) (node (node (lf 2617548835) (lf 8560136008302017871892) (lf 2617548835) (lf 2617548835)) (lf 131405666967751) (lf 3547567) (lf 13825064988))) (node (node (node (lf 598057) (lf 139646433132602) (lf 598057) (lf 598057)) (node (lf 7010555477762724118670) (lf 6789194543922755797030) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 5839118367) (lf 3375461)) (node (node (lf 9731956877) (lf 972874283179769904) (lf 9731956877) (lf 9731956877)) (lf 69823216705583) (lf 130857723052202) (lf 783720902088310828)) (node (node (lf 18143888187405) (lf 7010456380421731205134) (lf 18143888187405) (lf 18143888187405)) (lf 15638012101) (lf 8389566517) (lf 131950321729620)) (node (node (lf 15503532199) (lf 990879889018322966) (lf 15503532199) (lf 15503532199)) (lf 132505178595529) (lf 3277077) (lf 10603626526))) (node (node (node (lf 1138699) (lf 139651667968076) (lf 1138699) (lf 1138699)) (node (lf 11879702697) (lf 7231979464182001549372) (lf 11879702697) (lf 11879702697)) (lf 127558718357668) (lf 3441009)) (node (node (lf 83418980732527781374738436) (lf 6936642381429482881036) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1564833) (lf 15906676941) (lf 11678031918)) (node (node (lf 34636831121423) (lf 990888684574605326) (lf 34636831121423) (lf 34636831121423)) (lf 14698504331) (lf 16712016089) (lf 1144034161046044762)) (node (node (lf 15637749927) (lf 1044956069896192022) (lf 15637749927) (lf 15637749927)) (lf 12544308436063486623812) (lf 3375405) (lf 95669054717996))) (node (node (node (lf 81000833945388945089052676) (lf 17046683732) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 1564823) (lf 66528037642313) (lf 3506553)) (node (node (lf 3825410069) (lf 7010501415318493364236) (lf 3825410069) (lf 3825410069)) (lf 55531042086981) (lf 16175194319) (lf 136348368306228)) (node (node (lf 88521357582479) (lf 6493992585651732906004) (lf 88521357582479) (lf 88521357582479)) (lf 130306155323533) (lf 2089087) (lf 1144039658738401380)) (node (node (lf 1417261) (lf 6789149504627947126816) (lf 1417261) (lf 1417261)) (lf 66526426882133) (lf 3506485) (lf 95663149236270))))) (node (node (node (node (node (lf 1597573) (lf 119858445107246) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307651620) (lf 990888685782564896) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 66526426865689) (lf 3359035)) (node (node (lf 918813498284261508) (lf 136353804124246) (lf 918813498284261508) (lf 918813498284261508)) (lf 66524279119897) (lf 136904835915977) (lf 3416479)) (node (node (lf 12416393367) (lf 990888684440387596) (lf 12416393367) (lf 12416393367)) (lf 56630687948871) (lf 17114718415) (lf 117656670355514)) (node (node (lf 855771900802154638) (lf 6789194534027151147028) (lf 855771900802154638) (lf 855771900802154638)) (lf 8707854109071898132676) (lf 2089201) (lf 86864908501020))) (node (node (node (lf 581639) (lf 15301640244) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 1044956070567280672) (lf 1433647) (lf 1433647)) (lf 14832845004) (lf 3490133)) (node (node (lf 7600842271574514024582) (lf 139653412798566) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 33539064438813) (lf 909355) (lf 229383)) (node (node (lf 50031738707979) (lf 6936642382528994508814) (lf 50031738707979) (lf 50031738707979)) (lf 5973286981) (lf 958547) (lf 963883579015348302)) (node (node (lf 88253503491431971867082756) (lf 8560145015501272629268) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1071971074416656582) (lf 3260681) (lf 15435874332))) (node (node (node (lf 1187973) (lf 15435874362) (lf 1187973) (lf 1187973)) (node (lf 1450033) (lf 7010609516003201613862) (lf 1450033) (lf 1450033)) (lf 811075) (lf 3424615)) (node (node (lf 11879456909) (lf 120960238510160) (lf 11879456909) (lf 11879456909)) (lf 2089151) (lf 7584194605) (lf 963864887183458348)) (node (node (lf 10478020867438799962124) (lf 6789122473134578204686) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 5302231115) (lf 8121147495) (lf 14362001415)) (node (node (lf 3288670247) (lf 6936768487716607623190) (lf 3288670247) (lf 3288670247)) (lf 941365585509941392) (lf 3490077) (lf 119857371365406))) (node (node (node (lf 10403029131) (lf 131955220676686) (lf 10403029131) (lf 10403029131)) (node (lf 16174686381) (lf 8560226102284798001212) (lf 16174686381) (lf 16174686381)) (lf 108203214782563297027211302) (lf 3391859)) (node (node (lf 10256777031044749778950) (lf 6936651388628737638412) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 1515697) (lf 1957999) (lf 1116988374025961518)) (node (node (lf 2080595991) (lf 990906276760911886) (lf 2080595991) (lf 2080595991)) (lf 12249124496039062568972) (lf 1040507) (lf 16107044871)) (node (node (lf 8560118009301034123428) (lf 990888685379911706) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1761367) (lf 3408175) (lf 117659287601196)))) (node (node (node (node (lf 106661890015364) (lf 136351119769646) (lf 106661890015364) (lf 106661890015364)) (node (lf 95119232770189) (lf 7010609512704666730528) (lf 95119232770189) (lf 95119232770189)) (lf 119311374549144) (lf 3506491)) (node (node (lf 81604190059559036492267526) (lf 126458467762266) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 1515673) (lf 136905372803241) (lf 3539325)) (node (node (lf 14563877013) (lf 7969840193544191967244) (lf 14563877013) (lf 14563877013)) (lf 127008023044291) (lf 62129454063665) (lf 475143)) (node (node (lf 10625473221738958618640) (lf 7010591491709087449108) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 8707854109071898083468) (lf 2040049) (lf 1116979577059786780))) (node (node (node (lf 1630343) (lf 16912449588) (lf 1630343) (lf 1630343)) (node (lf 34637904994319) (lf 8560081973902582349860) (lf 34637904994319) (lf 34637904994319)) (lf 6107619407) (lf 3391835)) (node (node (lf 5435957263) (lf 138555109113976) (lf 5435957263) (lf 5435957263)) (lf 68723570810925) (lf 109412288176133264657432618) (lf 138547391594524)) (node (node (lf 14631002250) (lf 5903633721598635327502) (lf 14631002250) (lf 14631002250)) (lf 7047159881) (lf 811091) (lf 1135020364721520718)) (node (node (lf 125355601207428) (lf 5903651740395191353366) (lf 125355601207428) (lf 125355601207428)) (lf 1071970524325265550) (lf 3244301) (lf 17046683676))) (node (node (node (lf 1253521) (lf 17046683706) (lf 1253521) (lf 1253521)) (node (lf 62125695672361) (lf 7010609521500759752752) (lf 62125695672361) (lf 62125695672361)) (lf 107598678076773038304280644) (lf 3359083)) (node (node (lf 14027202705) (lf 6493893502061884063756) (lf 14027202705) (lf 14027202705)) (lf 12819226783) (lf 8389501005) (lf 1026915281966759980)) (node (node (lf 18144022454295) (lf 990879888481452046) (lf 18144022454295) (lf 18144022454295)) (lf 13758980291) (lf 7986798679) (lf 1080981567239487574)) (node (node (lf 3825541157) (lf 7305757412386998288406) (lf 3825541157) (lf 3825541157)) (lf 1080978823225868432) (lf 3244321) (lf 136350046027806))) (node (node (node (lf 11476787339) (lf 14362001492) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286629) (lf 8560226106682844512324) (lf 33538930286629) (lf 33538930286629)) (lf 130857454854310) (lf 3539315)) (node (node (lf 14429708439) (lf 990876589812301836) (lf 14429708439) (lf 14429708439)) (lf 1597507) (lf 7584210991) (lf 8926167092)) (node (node (lf 34636696838159) (lf 6936669407425293664276) (lf 34636696838159) (lf 34636696838159)) (lf 121509793849541) (lf 1711436586065756268) (lf 16912539772)) (node (node (lf 3959808043) (lf 990906277566218266) (lf 3959808043) (lf 3959808043)) (lf 119311441649815) (lf 3211569) (lf 131952938975276)))) (node (node (node (node (lf 565253) (lf 475188) (lf 565253) (lf 565253)) (node (lf 103915460010125) (lf 7674701306558673305632) (lf 103915460010125) (lf 103915460010125)) (lf 12765696388194831515674) (lf 3440973)) (node (node (lf 113810124972175) (lf 139652607492186) (lf 113810124972175) (lf 113810124972175)) (lf 11585104751533025091610) (lf 9150634525732254580904) (lf 3441023)) (node (node (lf 1269787) (lf 7969849200743446724620) (lf 1269787) (lf 1269787)) (lf 8486466154191170060422) (lf 16175194345) (lf 138547391594554)) (node (node (lf 10805829785) (lf 7674692292762348781588) (lf 10805829785) (lf 10805829785)) (lf 5436465167) (lf 3416479) (lf 426012))) (node (node (node (lf 598021) (lf 13690830906) (lf 598021) (lf 598021)) (node (lf 97318524477583) (lf 7674692301558441803812) (lf 97318524477583) (lf 97318524477583)) (lf 6107553823) (lf 3539291)) (node (node (lf 3288604689) (lf 972858890016981012) (lf 3288604689) (lf 3288604689)) (lf 16912982188) (lf 1958091) (lf 981871589111578654)) (node (node (lf 15944730714125) (lf 990874390923231246) (lf 15944730714125) (lf 15944730714125)) (lf 15638012103) (lf 8121131093) (lf 1106004)) (node (node (lf 88859811084653856798556166) (lf 8559982887014198624278) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 114912858317001) (lf 3260687) (lf 1117024657037197340))) (node (node (node (lf 1646745) (lf 117661435084876) (lf 1646745) (lf 1646745)) (node (lf 11216124826914660876304) (lf 7010609525898806263864) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 129757943210180) (lf 3285391)) (node (node (lf 1812127763) (lf 5682263784414951669772) (lf 1812127763) (lf 1812127763)) (lf 1564861) (lf 16175177933) (lf 95666437570606)) (node (node (lf 18144022421519) (lf 990883187016384526) (lf 18144022421519) (lf 18144022421519)) (lf 14698537163) (lf 13872496543863466164280) (lf 14630838362)) (node (node (lf 7046897705) (lf 8560136009401529499670) (lf 7046897705) (lf 7046897705)) (lf 48933972369429) (lf 3309861) (lf 9150611968144450551838))) (node (node (node (lf 7453250302387237781643) (lf 16107044948) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11363716799950966136852) (lf 66527500755045) (lf 3424633)) (node (node (lf 2214797335) (lf 7674566187574735667212) (lf 2214797335) (lf 2214797335)) (lf 55531042021443) (lf 8523735087) (lf 1105972)) (node (node (lf 88521357615255) (lf 6936696429023057936404) (lf 88521357615255) (lf 88521357615255)) (lf 114912724033677) (lf 16980484285) (lf 17046757502)) (node (node (lf 11611234443) (lf 6936714450018637217824) (lf 11611234443) (lf 11611234443)) (lf 118761685827734) (lf 3375413) (lf 8855464070661142249516)))) (node (node (node (node (lf 1613957) (lf 688180) (lf 1613957) (lf 1613957)) (node (lf 8707655931444491223180) (lf 7969930276531855818784) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 120960977551514) (lf 3342673)) (node (node (lf 6420178585566483398790) (lf 139653278580836) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1548349) (lf 893003) (lf 8925904924)) (node (node (lf 32437539397643) (lf 990910674673270796) (lf 32437539397643) (lf 32437539397643)) (lf 5436416071) (lf 16175145169) (lf 13691297868)) (node (node (lf 1351717) (lf 7231979442191768993812) (lf 1351717) (lf 1351717)) (lf 114912858267791) (lf 3383707) (lf 688156))) (node (node (node (lf 79791760605869320014184452) (lf 14362001466) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781505959783715651750) (lf 6936768496512700645414) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8523538463) (lf 3424613)) (node (node (lf 10805715087) (lf 855785090914435128) (lf 10805715087) (lf 10805715087)) (lf 69823216705567) (lf 1941613) (lf 94566925893676)) (node (node (lf 33537319477269) (lf 990876589946519566) (lf 33537319477269) (lf 33537319477269)) (lf 14564335817) (lf 7852564565) (lf 139646903238740)) (node (node (lf 15503581351) (lf 8560009908611962896406) (lf 15503581351) (lf 15503581351)) (lf 132505178595473) (lf 3162391) (lf 10603675678))) (node (node (node (lf 1006739467) (lf 13825114190) (lf 1006739467) (lf 1006739467)) (node (lf 11879702673) (lf 7969849227131725791292) (lf 11879702673) (lf 11879702673)) (lf 129757741613220) (lf 3457393)) (node (node (lf 10201768068) (lf 7010429357724455305228) (lf 10201768068) (lf 10201768068)) (lf 1548473) (lf 15906676909) (lf 11677319175)) (node (node (lf 2214846479) (lf 6936804512115580141582) (lf 2214846479) (lf 2214846479)) (lf 1679437) (lf 16711884985) (lf 15301910628)) (node (node (lf 11879653541) (lf 6936696432321592819738) (lf 11879653541) (lf 11879653541)) (lf 12544182333624451366932) (lf 3440941) (lf 11543150636))) (node (node (node (lf 81000834017446539126980612) (lf 119861129461846) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1368215) (lf 108807751488355205353373736) (lf 3187075)) (node (node (lf 3825475609) (lf 7674584201973245181964) (lf 3825475609) (lf 3825475609)) (lf 125907840311491) (lf 16175194287) (lf 138547391594548)) (node (node (lf 87421577519247) (lf 6936714443421567451156) (lf 87421577519247) (lf 87421577519247)) (lf 130306960629957) (lf 14093884496544902529086) (lf 1144040758115811430)) (node (node (lf 33538393350181) (lf 7010510433512864399392) (lf 33538393350181) (lf 33538393350181)) (lf 48934106603545) (lf 3522869) (lf 11677417518))))))
set_option maxRecDepth 524288 in
private def p18355 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14ec34346158cca155430a86729623199c34a4af389b6115a574c06d013d2b862fa85a2814f01b40534677899619da55ecabd0ae12a6626885708d2701b4050425f84be097402d4687899e2b0a340cae5053119fe066819a84cb0994131805a8cf3168c2fa82568cef0bf4227467183c612621d4c4b7075119be17883168cdb0ff42aa466b80522c722f2c2490bc919962a78ae08cc300bc54c4607827e181a32fc56b15d1195e22286708c871364588463b8ad62bca119c4ef0465029601580a487970b141e542998ad60a62227c443089d036e00980da88c7111423141a9802a06a20d3c015034d01fe008807e80fb004403e40e580460392073c02301cd038e01180e2811f008404740938042024a048c021012106de01281b6837300940dc41b5804a06d206ec01301b9119622284648c471a1c31145a98d2616a230ac6930c85000e32b80028bb7195c2ed45b18cae16c22f9c6570be516de32b85b68bff18542ff45e38c2a178a2e4c6150b91189e31d86268c3718ec30d45c78c76171a32ac6610ca91936330865e8c7f19e433b45f98cf217e2312c6790c49187e33c863e8c27184c30f46398c7219322fac6390be9175e31c85d68b271a042c945d98cfe1762298c66f0a61194e33685308b5719ac29845a98cca14c2257c653095d00fe2d5803e8b4716a401f45a18b4600fa2cac5a1007d000e2ca80028b27164c0014acb89d2111456542958ad60a5214ec56b05390a5e2b58296853715ac14d45758aca15d254ac2c31529105e2b4841688a3110c228445389a6114a320c3b90c812bc60fa8af0956b00bc55a410d803604320e0c02d03810c5e0178316862b00bc18a4313805e0c4a18cc02f0631022e00c808a810f006404340a38052028a053c029014d038600d80e081e300ac078409f8052027a050c0290141022600c8088811b006404641ad803a06b20d7c01d035d06c600e81b08603007c1804303803e0c0a542c56515090e6e014839a908715944214b0b89b22c2a58ec09f00de01c425e439b81860e6c03880a0908715a42b58842840f13340d28206963721ac21d8888963324644d2813d14352c5e19a833b05e52c56098813d11dd190627e834d0755184630886150c81167e2b2859e96270af455d4afb8032007414f8b1115f61bac15786c09623099c1124abb8aca2aea587c0fd156d2c3629c84c90ae315942b845e18cc217822b9c5650ae52ba60f78294957715c4530cabb15d1269e530844d14b9246e4d3891b027a2872476c60711e604dc4ef4607826204f4476459f8b3e181a320c69d0afd17ee32086610bf52c2e00c801d04b607d410f45df8c7e19e42ef4947928e09cc49145998b3214c2584c6610c8119c627884628b4b19c42d2803e960f18fc33c8688960b0fbc0c345bf8cfe16fa333c6870cce14c22ddc6810b7506562e78194960703fc55b4b01960221b4217888a960310c421a88609447218c21d887e8b5b288c2d64aff8a8219a633c86690a6116ce33f85b295fb1a042d64afb85520a9435f4af9819a016a57bc2f507b9188631083e08efb19242fd45d58ce217523bdc77b0efa016a57ac0c300b509ae135826900b52bce0f682a905312bc612d84ff04812bbe30886150c6d18ae33c862a95db18543084aeb84b208fa324c6610c912ba63038ae78ace0a52572ca970d052b8e2898247047d2b86183846295bf0cf402d4add8ba2169e2d3803e8c0b18e4302449788d6125a342c0e900b5195632a84ae8b2f165c342459f8b3e1a0c2b84adb813a0eaa316c6930c592b66029805703352b5e1888492882313642c8440d881a015c2084ad581de060a569c0ef07ed2b4627e84bc86b30d641aa800e8adf159c2b785eb0aff159c2a584f10afd119e2228466959f140c1888470959b07740ec84588c9f167c32784ae8c6b12bc34186930c9d166e2cd86348c5f1a1c317434f86a60d3c0074acb88ea119230cc6610c312b2626383b3068e01ec1b24ac78a261a14343865a8cb329dc32c45e5898e08cc28985e50d261962562c4eb0d23159c2bf45eb95761a422cec59d0bd5191e33c8646846707ac12482328ca319442574ac38aca15ba560c4b108b12afe07783f8957b18b455dc6930d0517a633085e8814b029402780f095730a442b14ab7851600fc30185a78cae169a55ac2f10629289600e81d9035d288e34085cc943f02c40c640df8036037a197c32f144a0cb450f432f865e0cac5114ab3805a07d40e04ab1942a0c8c50e4aaf83b6076410e4aad89ba135c24a4aab8a060d3425e4aa983a60a22086c10d01bd2a9e0fa84e5154b0d4425e4aa38a3e0f3a550c02f066e016a30bc217010b00640424453834a0ab422945998cd219e4305445385fa14fc03d844308a618fc2cc85df0c2e2a042568366953f013c2074a9d8a160eba54dc129001d2a6653d842306b60c5254bc6930c0d2a560dd825d04850f2e0cb80e9030d0f161e2805307952a4e07781889503134c5404a9189c60ad41104a7f888615042668a7e951f03bc1f94a8d86a21082545c567057e046415381ed05312a2615681a501b225fa543c35708352a1629e84d1055e15c2541c6950c131a1c3044a8180f6082a53fc1a508a529f619e849894f70d5c21146518d0e194253cc56902460a6253bc6930d21124e28281bf08e1124624880590925) (ReplayFast.packedGroup 6 0x14342c84c07818a301603380849807153c1fe86149803130c5bb4077810207dc03b4bff963622ca5fec4e5010a0e225fdc055081d2fe602f80a900f92fde19a805a8b770444209422586862fd210dc21b096a089217cc3430825063e02f80dd0b9a063a06ec13d00722bf42dd807d05f203725fac11117a92fce0bc8b7497e32f2c1fc4bef86be10b25f6c1ad175606ba5f5c381010d2fa6062808697cf0bc4198830097cb0cec20740e381f2075c071828b0c0b18142e04be382ee03c25f0c065017a021a002c0050012016a5efc04f00a6104a5eec6670c8a119a5edc38106012a8e1a08aa2875b140c237420f841e0eb2034c06900d612f25ecc1d903592f5e05e808497ab0064062805a97a7035413980da831b181414440f781ee063254fc053153d173e05b85ce978b08dc0e04375802e0c9c2d3433986720dd2303c60711ae04d446e47858f221e2415e8784977b2ef43d240d381ea034c071409f817a019404f418d81ae053c5e2818c8447007400c822297a3043c2094bcf8206037a5e6c06501452f2e089833508252f2632a860d05352f1e2e3860e8f6311e423d87b0811f16cc0474bc58b9616fc07145f7952e17da3dbc09707551ed614d84ad082d1a8634f86a100b51ece3d987b708ea1ed25e1c1bb03cd0dde19c80c906ee0f3a5e0c6950c120a5a5dfc2bd0c22197a5dec7a708ea1ea250ec0c91439173e2d285ce95c32b841284bbb944a08fa5dcc43b0f81288e22088608afb15f45808a22968f1a2c341864d152e2d1c2884bb7868214845dac0cf07992ece27585450d212ec6218883e892f0cdc24b45a38b4618145544baf896212d41204bad944a06b45d5c4df08ad125e0ee849697530bc41814ba786ae0eaa2e7c5cf032528fe1188a3e974b117c0f084569747137417f845e96f714d45bd4ba1817e2ba25cfc02b005206225cec34d07722c9a5cdc3510835199622286649733118c2aa8305172f0fec1f8461589da111423c8614972b141c2c04b938d1619342884b9186220fc20cac5a503292e3e2398510971b0d442114b8b8d22129c14a4b898bf218fc3348277170f0f5c2ac4b858aae18fc32e45ab8caa16aa5c1cb090c652e06241856296ff07b414a47fd898615d456182ab0a761ff25becb790d312d865b0869696f711ec2274b5396122d4a5bcc64d0a252dde29e82a50ae12dd603280bd010a021c050809f16e70d342858a1296db141411f438f896212dc1c54389871e12cc1c4410b8216037a5b5c23b14250e9623483a506290eb61a083cf0a3a146425e40dd827a03721d4c3a907592b1e28085809563033c1e74a1d86f60f3a50ac0c90799284e2728b3e93ff016402883cc8cdf130c56345d78a0a06fc23745d380ce04ba072c31b01ca2874558832d06522dac50b44858636104a0dcc561082503960dc8a1901ca0c6c2ae841286eb0dcc18041b9864e284c1908a1505e20cac50b831b06e906a6033808681cb039450c832714260c8450a82f106360c040728a19064e284c19585d681cb00f418d8113021e282c4bc80e5090a2db450b831f064a0cb450a8a13143a19bc186846b08c227fc181844b08aa27e4139819d035206e42ec85d296db2db4072855d08192dbe178866f09060c0a5b6c31b143a2ac41948b6b94260bc41ba4aad80be024403e8afd0b691216072831b155a285c5b58a1306520c7450e8a150632013c24283cc96d703945568a17009e0c6c1e380e5155a175a1bac37506012c8e11380a2955b0c6c18f8325142a2c8c50940e5809e0c6c0728b6d078e285c18f8325142a284c178830081cb2dbc50980e50baf285c1bac37314350396072834d16de284c20580430092015418d831f065a285450e82f106222ab424c84fd0c820dae25e806f001d03965b78a1307ce04244dd810f12f2034c0898a0b007600f418d836b142e0c7c1968a15143a0bc455a830308d6112c22a89ff13f2067413980e50352175c2e0436b96de284c027831b06d60dd41e6851f15620bc41818b6b0086012402a8459001e07dc0d64b6f8816013c02a831b06520c741928a1d142a285c5b78b718a3e0f325b7c311077212625b6c31b16de2db45518a1696db0c6c18f832516da28525b7c31b143a2ac41948b6d86160c045094485890a10325b5c31b079a0f1c26b84bd0a3213e418a8ab08143019405e80a095cf2a5c5734b698ad62d9c32a860d15cd2d9e2958b658d222d8e5418294958f2b1c5614adf803e2b7a5b0c63f0aad2d7e24e86908ce716a43394b5d960e113a31cc1ef157511fe2d1863908fd19be198866e96b7043c06f4b59818a02320b1c16312952d5e1598a998a762a625aac4f7101929e60f78a7896a7067c2284b518a060c442364b4f834a15042284b4d854a197a5a5c53b0ae52d262a38668968f128414d4b45894215c25a1c1f504412d060fa8240967f07d425e4b3d82460a6a3fbc4c909a21fda593c503164d2c7e29e8b1e96770ac429e8572967316a43414add95ba0632428c05900aa104a41ac4bb0441206640c88350546214240cc2b10556206259bc05100aa066a59ac04f079d2cce08c82968433086425e4b2585622c92598c04f08252cbe26e8302965b127c5614b2b899214e45614b2980d20212593c311074d2c9606c81448bd717ac2b84b2385e20c4a590c305074d2c7e1588570963b)) (q (ReplayFast.packedGroup 6 0x28421c1c94f02e226f21b8c371070612f21a4c3d30691239609f814111c90d261a48416810f01a40434a7d869a179250fc0c70119184e25884b7070d113e29f84c108f60f4c17e8349089e2e0c20b43b58bd2195c180403f807e184c1da4a1d8a920ff42ac49d3940e263409889e693a300bc187800e939f06fc5b649cd84422f8412149c587a6105a4dcc22117c22d024d8c02b0052061a338cbe708ae0cdc332409389b6195c338809315811fde24c84588ccb2e9424c84568caf17a402c833d035a116230ac4c70411180e2b483d30ccd17ce22c8a7d08bd17b629b8c028bd702740c245e988be2e940d645e58a162b6a2edc0670115173623d8535098216d45d982470d322d4c10e4107820e03c22e5c097075116f6264853908a10dd61ae800e846b0d6c20d41018b6a2ecc125824d0d3204042f48025004208d2080cbb30d322c2419186970c7e16d423d85450b7a155408083750c062aa22dec47b0b732d845d945b78ad62f222dac4eb09822ecc23d8b7c8b6714142eb81bf08e62b8a2d8c48f01bb1a0c25380dc8b2b07d426c84bc8a3b124c2eb8337062514662b384f703de0af432a860d0539128e5c28512891f17ac348448596ee2b945a643c785462cca1d2c2a116fd0e662228bdc86ff153c30a437b976221021b5c4a316cd0ce627785e4866300ac57c432b884a2e6a193c35b18150c9619e8b6e80c30784030407786a601da191c4c116f50c862798664863f130c3fb42558a96195a047c0ad04aa023c2f642ef80ca2f5a12bc331175108f605e8bcc841f0b4c5ca41e386622ad20dcc50b013a09120dbc25b1685063e576868f0ae5037654b829481ab06e406a887b098621dc0c780d510f6130c43b826701ba20ec0ce81b701b615142c78878836f0ae415e880309fe07d411f419d85561e7a06ac83b097e0ad42bd858d10ee131442a879f084a21c42c588790b0621f42a280dd103e0a8c06d82b9057e0af421a87c31006217c06a81f5013a08f206ec0dd10f6067443984c1036d067641d81e301ba21ec3cf819d10fa162c43c8545037e207c40182a3057a036a0f1c0dd10f612fc0dc82b50af6163443b84c510aa1094438819d10fa162c43c8545159a06cc24e8875156611e423286470d2e15fc21a885f069a12f441d850b057a200a0dcc0dd10f61f9426381b78b1a21da0cec0dd0b0621ea06ec4c310ee03740c7c58710f90376267885509a21f942618877097e20ec2c788790a8a207c15280db05720afc15e87c3100613fc0fa8af1013a217c21a8aa510e1036e24e84a116c9035612c82610fca131c43b409383be06b2048c32b01761652044c0c9011901f60bf807d0a162ba203ec17f0d25018622a81ae807b1364291403b818e301201cc4b909760eba01bc09311ce02240308037136206dc4e6832713a60c744e7832913ae0c944e8803b007200f418d8413081a013c08889b906fe287c2e585cd0ba216cc57e85f301aa271c04883c7079a0d7c2868bf900fa0954498805d164502460db89cd063a273c19289d100720e441cf893100be024206acbb706220daa049c1b7139a0c944e88037012626c2044c037136206dc4e6832713a60c944e88089022226e419c88e70127018c4ea408980c206dc4e68327090a274a031c0c906f606a2030c1b7139a0ca44eb83270aba274a01bc1b7139a00dc4b4832713a60ca44eb831b0aba2f4201bc03701aa045c0db89cd064a274401d8039019a032406189b911ce23b44988151031d00de0db89cd0652275c19289d1063600dc2dc85b316e206dc4e6831d139e0c944e88039073e0e940318930806f00dc4dc8131036e273418e89cf0652275c19289d10636275404989c300c2239c50e837b0a3214741e380690732083c0444061836e273419489d7006e26e409880931386078406a803b063a273c19289d1007200f418d806101ba16d42f783a5176e0f340d689c70a1a095a049c1b7139a0c9c4e9803b01262f4c08989c8806f00dc18f8930806f27540db89cd064e274c088831d139e00bc19489d7064a274401c831b00c600dc02d8225003a239c4e18137012616e42de85b30b620e9403e835f078d024e0db89cd064e274c19489d700760c6c5e981b9139100de06a81b7139a0c9c4e9831d139e0ca44eb832513a200ec18d81e103ca07740f189c3139227144e38273033a00dc2de80db026e239c209848f143900de0318037006a176c2db800305de024a18fc1b7139a0c744e7832913ae0c944e8831b073e2dc212bc1fd04ad06de0db89cf0646275c18f89d10642274c18d8aad154615745984aad836e273c18f8c1713a1118606180a2874b0e441cf8c1512610e5e03a8073097906de60c81b686ff05340af8931073e1a4a1b7c0cd079d0dae2908670836f0dac5f34093807200f418d822d00c606dc049846107220c521b5c31b05e20dac5ed89d486d70d7c17889d1003e239c4ea836f06fe0cac4e9831b065a275c01c83a513720ce41cb836b12610e962ae85ba86d700bc1d2836a872f0e5c0af8aac98332f9c60bc37313a930560b58090867304f44b489d516b6274c1938321065627344e789d105e20ce257cc10515f1090e12184b90479304e22284e90c9d120e24185d69823204c24988a6981f136c2bd4bfd97fa0e1a597cb2f0719303605f86929817003409584209813) (ReplayFast.packedGroup 6 0xa943ca82bd06d516c634081210f5d094e048828301de053421483e70a6e15444208897104a1e8c1528b3b01b21a242fc8277050e0a1407089a512d6266c15e80e70b220adc17085c10a1a07f44c685f504a50a0e29b8c2b050616c43c587bd024218da0f8c63b0d2a18dc618809d03e21fe2340c84f0c6e20c231dc62f0b2e2cb44e24637854a15cc341862d152e2d9c4e245d984b20bb22d8c53705060f4c2b2843910620a942b986890d062d2454b8a7918210a0e44b87c7104a1514114c2bf054a036c2d88b7683e30af461d4091858e02420e2c6810ae5024629b8229172a02442c388ab0fee2e5443584ed0f5a21341688581158e204425b882f114a07bc21182a30a8e11e408b829b0c1a182c324863f1731024629b8091102e1e6415880d90b0e15cc424868b0d121924312863f038a2be441f41c5972a20e42768ac7108e151c23c8b9881232b1c29b8b950122161c0e282ab0ae61a2431f86250d16192416881f1182a139c14185d908ca11e4336866f104620141158c328bb314dc414888301b22be2141c885164622820f8c537055615cc3448625183e1fb406c84c315f231920e2c7a90f3a1e842f68ac70f4d024611485370aa20b442c08ac70b0e12c425c84b709ce108c08b8ac30d121a0c31f8a9701220a0c17382df036a03bc09587ed00ce155c110863a836b2fc41f94091822e14dc5618683152e18dc15586890c7e17e4345864d0c922b1c421828101de1fb414d84c303e207bc3fc86db0dbe202c06c854708ca11e42ab8279038a06d433785550a220a1c2ec809090872b1c2a8827f0382194e42883f28c6f1e5c3ca82a503de0a6a2d1c1d30b4508a64218229112a21343d683d3024220bc15180d90aa62e245ca886a8aa714dc31886370b3618942fc8aed07c209dc14d85530956194a3fbcac7188508a62c388430a6e2b0c34586830c921fdc420884909862e54168883918361ffc2768501108e119423c8c25045219ba3fbcac71086161c3fb853715861a0c316868918be2e541e9853718ad1fde5638b950a6e2b0c341862d0d161924344855105a21fdc0778c5303663072629c53718a60f4c62bcb490f4e2e2443247f78fee1fb42618c5918ad2b0e5618c6b09862122635cac30ae6130c15587a898d30aac2b94c6789be06ba632c8230f8a31544024c638a6e0f441fe8549118619a23f6c82b0f9a203415d8c328c771fb440587cb057618ea630c2a9153130ce1528c3298bf14dc420889110fe223c41284c307a215242228c5d96722dda62dc811139f07d412c89ce98b32a5c0f78c59103a1f0415d8b4c98b310dc61287ca988722ac43588890bda229259eca971679307655f8c4305011fde60e87ba8caf06b432b87f698af21043e3880718aa20920edc1db1789315615d8484863f0c7c5614c53912211944474a79857629e2628c7bd01b21e2a627c7ff03ea2d82626c1f516c210ec40e4c4b89760d6c1ae8223001d311e3cc87930f36311c3ce4ae595ca18ea624c8b30fa211044354c4783da134c6224c1f983e1ef252ec9d107f10f5e52f836b07aa0f5c52e899517ce2f3c1fa4c4589ea0d1c5b44c4397960fca081c10301e1310607085db11c530fe0fb84bc95270b3c5494c3d887e21fa27ec4fd0772148a1b5c56706d530ee27b8690987313dc4084bb98d2a1a42511ca23087e2ee2511ca230f892a9e27f8aa6873313c407785450ace0a040d98399060a0fe21b5c36b0a6219a4576869717150dae255836a986f026c0974c11914e30441888c2d985a30dc220843910c530de44b843710d930d60c3818300da028a619c18f0cbd30c64128831086a2072617c3a50f7930b63e987c7086a1f02615c8411853213c21c87be8b2b13fc2ca4c278676104a612c4450696193a611c397025530862848aa693e3154420684290f8e04b43c587c502420ff44f84c1f904610f440e4c1d900e10dc4004c1b908220e421b8c150f7d30661dc8c17869a0e2a60ac2d30b01302e0d984648f6b18bc30487b498070e5c09748eb828623aa44cc47308f2175c44c4b3385f20d0c59946738a9219cc3364b3f89c62cfa5fcc4db08bd2bde00f801d08bd0b5628482d50b01156e29b86250c7e156c2ac84730a5a2bdc22b4bdd85a62f6e077818697af067c13c4af987a22be21c6c351071913ce22284f3069619525e9c4810bad2d262228b4887bb0ff43368ba907b92f462a78aca88db140c2364b238a7615941e88b22979b04dc47c4bc981b21c025dbc50b07552ea623982f508ad2e9634185729713048456d4b878aaa0f541914b6d952e18b41e9812116d92e1609883e0970700b4017847096ff12ec10f446589d211e42a3846496fb2c245a94b7b89ba115a1f6c0d307d9155e23c85470aad2c8e2228b2296e30d5c20f4ae986ae179204ac09501a11a160c28183012a1a12460c8c115d1193e279864e96df0bfc2f4466d8a6e19b25b6c417095a0a6250ec53714392d9e256829a96c3142c1ab84bc96a70bf41914b4382420d22336c5490cd92cce02a849a943f262450f88dc966312a43344b238a9e19a257cc3fd07c12ba629b8b8886030cec1804ae3970e19a256dc3d30696105a560c01d0032086a168c50905a2160255ac00d0255256e0af895a954b135c5524ab385de0612104c07b09a60822556c99b122204f45084aa98286))) (q (q (ReplayFast.packedGroup 6 0x68e223809103461dbc3d4882b01b220ac3d482a3056a151422585510c9e203416189cf01c2228424884771339068e04885370ede1ea43f782a710560364229819110b2045c1a88425084106460f681a5053617dc13c4149812215440c8829f056a11242b38545024e1dbc42487a911361fbc41584db01b20cac42c807b02921f342358885081a0ff431085791191052608c8a8b178e05220a5c07b01b2134c29b8405080e052c30e853107aa0da20a5c07b0b92178c0a58a810412068c2e74127824e0242224c09108921dbe2c6809089531fd43d7885d00f6213c07085e9076a2f9c0068abf01161f4c095811911ad0f8e1fe83d10a6e189431f84a907c5193e15e84f703de2d92254cba90cd906460c88447812216344244191812212a40938447084a06442b585450122154426d858d0f5220ac06c82a30c9e038423587cd02321a1c4b784e7184511ae1628a8f157e03bc5f386711796115c23582808d0f046415f8bc10d21193e2a88885081a19061fe86379186188629b83d107fa16a431044a98b1a11262c188ac888f303c0c8c58d1135049e2c68890824b18ac5d9400387a610e42a285670a6e2ecc34b86950c7e19a431782870952111c22488b9082e06440928127000518b626384c50fc518ae23d84430a8a159c29b86990d2e2c2431f8b870cd1180604e850b0b7f179425d82408b5b11cc23c85d7111d16ae2b3844509e216aa2ccc581096e106a144c1f9048908a60af896083e71a5430483a483e30aa45728a98812302440f888b30a8a20bc11482b9058a21343e881f30d2a18241e387ac845307c4426859903e220bc3d680d905121f44114809111661dbc3b68551057a0a8c3278811081a22241fe8b1b0a1602741ab8ae9153a0f2c19980df04be26645a082b68b3307c441787ad012222cc2a28567112a21342acc3d301b214dc09082a30aa6105c25684a90b320a6a208c09d030d0a2611481f1012222cc15f884c845307c442681f1105e024445985450a6e154411487ad05460dac1e988950c9e1f440f98a83078d08a60f8882f012222cc2a285670a6e1544206888907a20ff41b588c5054219a43f986970d2215fc27b8c5b114907ce459869118720534459857f189210fc4528ad7111107c60f882b9012214dc0f9854504520b14320422983e60ae416182890d0608a43cc8b3b102d08a61148c690f2d000e00185d087db12e4110428994ee2a5c34884a709ee1e5431b87fe83e70ae442787af05860b141558c6910261f4c34181ef02322a5c14c41f18ab210440f8853703e60f441fe85ad05121e6440b8b3b01b21b6a144c537057a0a243438c6118d21e6c3c987970f2a2ddc2618aa70f510a261fe83d10a8a14dc34486250c5618fc50e866d087611cc0eb83e101fa314431680d90ff22074144809d06ae180454e85bf060a0fb2316c7950bae2c8c3d345ad83e60ff41e885510c5a103420885450aca14dc46285ad0f32205c59c8b3a8b5b07cc1e884110a8a14dc2d68c690f2e0a941b545ad882215142a881f307fa18b420688c507a2159429b8b3883e7156431684110a8a07c404885370aa220fc3d082ab0ae61a24341868d0bf218fc54b85c7104603641438279033e07cc1af842d083a045c07081490536266c03c81e9056e164417084d9043d07ce42b83510846045c0a28149053602c40f981ed032616b403f4749801e1b7e1ad84228db71a2431283e08ab318b420885450a6e10fc41f822910450a1e29b8407050e1562316c1f10c5a10442a285370aa2193c3c587bf0f7a19041558b3b01b20af434486830f7617e454b8279033e1efc35d86b906ea10b41a88423022e04ac14d806700e607b43dc84e50d03096410f4375846a0dd420d464f957e2a3c077802f17960cd4140841300aa01241e58197030604a400789d106b608d40e0842d178a2dac15b82ec8c831e2c3df87bd05562cec3418a77152e2e2a316c1f10822151429b86410f32205c1588b3b01b21a0c3468a770b8e110441c8a7b022e05140b08b5f0c59190620885450a6e0afc1148797055604642b9868314ee2a5c34884a7053118de1558119053118b62b786910882211c27b88390622124c3ff44118122213c04885370822222c3d782ab0ae61a2429b83d107fa18941f080d910611046048877303e214dc2a887af055615cc34586890d0619243128a9708221f4c55f8a8f01de0c141fd8bcb066a0a0420988310366065c06c818307c2045c094852d053627442538467114d104629b80910f5e0aac2b9868d0b8e1a0c54b86890bf2154408c862d0fea20c41e380d905360aec13c814903d2204c0cf807904b2104410f462d83da0a6a2d8c4450c9d0dee278846683e302440f8837b0a6e16c42a28637087215f421889f10e921d143d082ab024215cc341862d16da2d0c4e282bd10ae0d1440285e50a1602741dd83b70c770f2c54a805a8c6f10a42a8840d0aca14dc3d1887f05560f441fe857311922ce22d8c09103e20dec29b85b1112d0dee1bd884e85070aa40f684d11625094e21887c483e302440f882c5050507c60488537050603bc12983d303e2205c3cc8b3b01b21a2431283e10beb0fec1f941f184a60f4c048828301de14dc2a885b10a8a10d42fa863703e21e5c61882ab174a18b41a4881b0c8216422fac117024206243ce8797013a) (ReplayFast.packedGroup 6 0x205c06c87110126303c21284e3024e14342a8846b0f7e312c1da8b97050e1a5c5d98441058209f66278838849f002c04884e3024e14dc127827d050a0a7415c82c517661a5c34a86250c7e18241b383d107b90d9e41183c70f890a76142855104fa1034127800b01220ad40498c0f084a138c14e80d910460ff41b382bd14be04fc0a181391432245c4f583d580ce2fa214ec28504fa093c0058091056a024c607842509c6049c29b829d07a20ff41f183e10d2e18a43138bb30bfe19f415e866d08e611640cf8367054609e21b3cc4d0ff10a762a288230546193c40289cf04b207d44e68883043a06cc0cf84650efa09e2142c55104fa103412785450ad6002c04884e3024e14dc3cb87a107a20ff4142829d05722ecc1b583d70d2d0a761fe83d10ad6024400584e30126049c29b829d057a1e544e781f516c21e9c2f6879c853b15145d988c516210a161fe862101c222da13ec127049e13ac2a2856b0016024415a8093181e1094271850d0a6e1544235828504fa0364628881b02320afc34384c51766050c34c86970d2a1864304829d095612b433483d906cd09f6048800b049e1514271812707aa0ae413e8bb30d2e17d414343d5850a024400580930aa20ad4607842509c6049c286846b049e13ac2a283d507f60a1c34b8bb3057a0afc3dd89cf04b207d433889cd04fe0fe21eac46b07aa0a8c32786870f76273c12c81f50ce2273413f83f487ab1bdc62583b507e10a16048800b012603842a882b5181e109427181270a1a11ac12785450ad61aa43cb878b18960afc5d98697076a0a141ea82c304fa1e541fa864f07f60f5e138855a87ab2ecc34b863f0f2e02442a282b509c614dc1ea83fb0ab6155413884790c9e1e9c4e7879487ab18fc2a2856b0a6e0f5c1fa827104f622fc57142858a6e0a1c1fd828504fa0fd21dacaf717ce19c422b89d108d230fa142c8b5050a19a2143c63f0c4a14dc1f28ba90aa90a164d183d5133e2f9c1f8424f8ad6024400582b50b06024c093850d0aa2101c41880d90546111c15a858310620a8c607842509c611ac07087d3023225bc09581f700da019c4938a9102ea057c17582db141d002e00588450126024426d8af701c21c443cc881701b2093c2bc8374849f1f843cc8817055a136c6078425106e0ed403d800d011623720cac583109d002e0498127012214dc2a8856b00161e943b0875f0fd6209c15381ed01b2052444f854509d6193c34388090f922264161814b081a22041e883fd0cda19d430486230cce0a6c5c288c305c622ea0a5ca8f157e03bc0da8b5b05020dd424b85791339002e048824f0af2154404881270126136c127829f095215140ca8285001610342b582d705c6052c3ef87e701b20ff4257414b824e18b427585450122136c2b580930a6e07b414380d90d0e193c0a583d107c61974210843b068a12ec1ab88010b5616cc432414b81b21544206850d10ae1d1c3a1807b18822dc41e288610766231c0a58a74850f1544206881b104601ec1fe843f123e10143de4195824e12a4127809109b6024c28685510f261e5c0f6828508ee10343d0857907fa0f4435386a3024e151414f856b012614dc16f82e105c60654210843b06ae1e72142c4550125065631f866911820a1c33688bb117a0a1423e80b7032912a6127809109b6024c093850d0aa2101c22a84a90aa210342b585830af220c444580d907fa1524257c8c90c4112a623583b506b62ad4211445586560242210c60b0536045c21044078122160c3d7424f8122136c2b58093024e154460784250b0611542a284a90016103412787df0fce03641518640849f093c15c82c517661a543048a8b185d093e1538551081a093c06c881b104601ec1fe843f121e31445ac840585de176c0c2424f854e154420685450ad619041538551081a13ac2a288570e8e1d0c03d868701c2266446e8a1f080a101c5ac824f0b9e25da005caf70a1a11ac1da800b001a2ad43a444a9824e024c048858308aa13ac2a28c0f084a18b426d856b0a1a15443c9879703da0a843278795058611dc20687a107fa318c21f88c30c161e2c257829b08760d1408b879d0bd6142c04e85e503320ebc19983ce88ef1e4c3cb82a108d61e2c15f83b5188e2ad453d44558122303c21284db0ad615443fa87af10620a9c06c84a9088f103444583fd0a9218da049c841024e024c446847b0f4614340488551088e0ad441280d90546160c44b85450c56193c5d98807057211264e7849101c22672223c1270126223423d84c10f4614dc3f482a7104a03641a7c1a5169e17ec13c40939082049c0a4889709d6151404884db0f4614342a88093056a20942bd82a3084e193c34388070f8e0b0c4e7825903ea2dcc447822110c60e042f684570cca21fc1a1833715a5024e0488093084e0d3c60740938292225c3d187e9054e1514327880701260d3e0938149112e15143d187e9054e20943278807058616b427586870f8e03640f685670122136c28685370aa20b7c17181a310fe10341e883fd0cda0f8c33a860b0c46199c14d8b851175068e0778281159a06fc32b4093824e16b43d1882501b21fa404887550eae14342a884db0af62dbc070899d001e0d3c2f481f90702115425e88dd12fe14140498201131105262c18090824f052422481a3024d08263f08453106d)) (q (ReplayFast.packedGroup 6 0x32e077809d059e061c065840503760fcc203c11100b60cd419f83a8880b0b3c55f81b9061607e400740cb813a142c06680cb0b7d0ff606c8bd687c716f45838b2a87bb193430643d78a7631a21dbc13d15510ed626e8b6e87330b0c4e7437b8a960dea1cbc4d718310e1e29f867686cf13345a7434f986a03040c34349821230d2191c4db15ed0c86240845a859b027454e42ad859a2b1a14ec4eb0a210a5604e82c904b20a1e2858b4084b707d427f825b047d0a16182825484fb11e4190427787f62e42129c31107f1093e282846e84132ad418a41f381b6123a0d1c50b167d065609087c68297036415182768293167c14a412793a211c2092c30b05e504060f98bb28017108c005841c812303ac17c400b86a210b2001c00b0006024416282c71851024604881250016000c5d84091812204942a2800b0202000c1e98537102e036421a843910721efc077858d109213ac09386330c62192431283e107f60fdc1828311108e11e42314127824a000c0058415086a20e421c87bf01de049c0a480ef05c630dc0c3414985c6060a093c125000602440058415086a20e421c87bf01de16344248101102e03641e985370292045c0708349106e138409387e1025e01cc0368081030e0bac5484127825e0e5c036850b030e049c3ff414981de1c340c4818301360ba41cc8a5d108d049e156824905d62622092c09100060652080c7990007002c08080030ad2052409285450ab210c441141258ad2222c41885490ab1040600187a1001602442c184310f5d000e00585690006049416282c7020215142ac84390f79049600580030ad202440a481010a8a1564092858d1055049600585690006052408085450ab2049c413844302420f4c29b8551024a113c21c82bd10361ef43fc814b0cd218c20a5c0ef07a62b6c20b881d068a02742f283f307960edc2094127801615a40018149020215142ac80910aa2136c093829f056a10e43de876f05be068c32787f8824f024426d800b0ad2000c0a481010a8a156409083d3082a14dc2a88c0f0b1a109c21c87bd024e1a5c34a862f1662105a093c82b09d61a4415e8c310ff203bc04e8b73030e0ba40d1410182420f4c2b48831054615643da81010a8e196c56d8b43082e229c436885d093e0d142528b51164e2e7423983b10a2222b2080c12107a615a406c85528007002c00182c5058e1e2c21c87ae800702442c187af00061e9400583d30a6e15a42a284430b5218f4301865b012210d43ce858d0f5213ac09284c108f62d4c21c82bd0a221e6c3c58795076229f2001c09101c2136c00587970b061ebc35386a3082a16343d4800308720af43c584350f2a03bc3ce81010a16300a080c0910f2e1a9c351800b0b1a1ea400182bd0f2a10d40c4809d0f39000e275854507a615a429b836b0d22000c34b82e90cd222d413888be812710e4129400b824e002c0498209029620fc2b381008297049c104856700160404191814a820311ec22181008297002c221812708f6024c104814b0a8a1304225850d012214dc2a8882301b20a8c327834f100a1f9c15a8448841302440ca856b0126049c005847b0886024408085831115040629b8100829715ac29b87a102030f443394093824e002c23d844b012602442a8824f02020a1414380d90c562ecc15c82090f7e2a3c55f80ef16b600bc5e582810e1a289424b814b130609bc4c9420988820b0410484e304f908261048839084a2a1a143c101102d0a163cc8101849e0a1414380d902020d9c6284101824e002c0488537057e0a7408087de86cf0244049800b050a0a1c06c86f70dea049c127854508f614dc54783fb06ea1554212867b16fa206a143c00b024e093c2a2847b0a6e15443158bb305720af415f87950f162a3c55f80ef07f60c145e582810aaa06fc33d87a70c920952142c0910126002c12781270a6e0a14143832385720492080c4e3056a0402143c44b09d6151423d850d0aa20a1c15a83230546193c34384490f761b74370814a8647112c14382b509c6154408082bd057e1fe43de825903ea2a3c55f80ef043a2f2c5128280820313ac2e681e903ea04043fc428789d6151423d84c10896154414386f50dee1f7c153814b0f7a0a7615f8a8b15062eca143c44b05460d3c34386cb0d9a052c3dc42858122024c005844b024e093c23d85510d4a1aa43cb862b17660ae415e82bf0f2a1e2c0a58a8f157e0a7c150833517961e4c2dd85d8849f02440ca8127001611ec26084430126024429b85830f5e20c406c82a3069e1fd4271824f05720b1416187d3102604641e381ef09de18342db8b090c9a0d145a983230a22217417a83b1084a0e1a127c0910126160c29b800b024e130423d844b10621ebc06c82a3069e1fd415a87770ee614342a8814b0fa603844ce899509220aec4e78812840f177c103400b812214dc2a8800b056a093c3d28845050a103444083d107fa15242c1889f104e0364151836b1332193c15c810d021617644044285849e21143af87610f4a024404981270aa2209c06c82a30b06227c2a284eb0c9e1a1c40487c911320b0c0a5424f8016024415a84e30126049c29b8c0f084a160c1278799102e213c06c8545050a20fc1e883fd07c2189c21d867d10721554239847908ae211c5f3846c850b024400582b50b06093c42785450f32) (ReplayFast.packedGroup 6 0x22a406e858d115d063e42d84c506c622c427587ab109608cc3f88331031e09da198c0911126037445782b509c621e442581e903de203c12c8b61044221a41d9824084ef1eac06e88af10f20d8c458821d0c4e212c6228b6910d20d140d1880f105a150c06c864f066214b42a5888707c209dc4514233898a0d8c45887ab109607b4153807b15ce31142ee88690c2a2a04124880f105a212c1b188b101ba22bc0488893074a0694576889d0d3a136c562823316c10d8e06e852a86730ccc18b41f18a7a052206ec7ab10960ce43f88363101e03743e78119057607c206ec3390fe21eac06e8b5710f1037606e8363101e0ce43f884d1109607b42b5868b0d0619341078c1510d2139c28084fb114622a42d88249072614521b1c0dd0a12305442587ab0f9e04641b183390fe2212c15c81f183e221e21b1c5bd01b90ce606e84970f56212c15583630672216c2ba868301ba15ac0f783650f9e083c60a88690a0213ec1a388a3182622a219cc0dd0f56212c155809111260ce4284880f03de21e41eb8683152e0a6c08b8b8c86730374048889306723084407433981ba0ce41b2c7ab10960aac08c829915da1a3c233436381ba130c2c388a8867330543e7433187a20daa048c84b01221eac0c7c2a31059024643c818f116208742cd884b08721f3c04881ef03da203c3f8829508de21a2048c879105a150c3d5887907a6212c2b5821d0b36048414d84170c162cc40c788b1086a21a421c87cf0662221c2a5809111450cc60c7843685eb0a8c090829a831f063c295424f8886132431a8b0c831f212c198882d054a14f412787cf0f5604840c7884b0536128425681ef05ea203c16a88b0849f212c41682a50246093c3418a9708720a5c45882b906710cc63f883310f550d2e2cf829a86630cc445480dd09a2212c15481ed043a166c09082c706721f3c1078869069613b420b852f0b6d0cc62c380dc85eb08742cd884b082e10d4297843910d214643e78295101d0a660f782988483087430d807906be096c17a82fd113a0cc410e861b00f21eac12d82fd113a166c4258b4311260d7c1b18c0f115e133c120836501920d1c0d48b7110d10d8e10e861b00f21eac12d82fd113a0bd42cd884b1686224c1af836906ca0d1c434846909be0d8a234c5db16e10da625f84d30fe20d8e10b845e866310b4579857904820324551425b86d2127c1b142418f56212c070882d054603644cb40dd8f5622c406e84cf10b613443f8825b115209044078aa7112610e421a87cf052a21a2120c84b1162115443c40dd9096133412d88a91162212c06e82bd101e11a445182410ae214ec43c424190960af440784ff04c20afc3e782b90d161a0c3248a97066207a4120823f013a06cc434837b08760c14294433189e2111442582bd101e13fc15f87cf0ad61dac3b4865506620d1443485e5013a0ef41df863a88d30e645e985d70fe222742398b0d105a1a2c584836681bb22c423484f510d213c445184f7101e212c06e825b11522f4c56b889d110e14e41b5c54d06d511a6458884b07fa07bc0f6880f0fe2093c3418a770afe0e6445143fd96c61a442928aba8663212c15f87cf058610d4449829b022e03b212dc56d1811093e23387aa843b0874457825b11521a344258c01105908763d5884b105a0a8c2c188b10b7e0afc3e782bd101e0ae4307824f112603b410e8117056a0a6c0f687f0849f212c2c188b10b7e0afc3e782bd101e1dac3b48431110e032c21a8868843b1eac425882d0546160c45885bf057e1f3c15e880f057217f430780ed022e0a6c0f481ed0fe2138c12c821d07fa21e2076c76b0ed20cc44438a8f157e108c19a8661037e093c23484bb01d90cc63b4843b10d20d5c28585e5013a0b342f58a9503120ccc19845bf8f56160c458869b0afe228c416860f10960a8c1d2865f0fe20e64407459d8b0622c2295c583115d1276261857087fb150c1fe446790960f5c43c425b8c1e212c2c3858d116222bc12d880f057a133432f425b893a1fc42c388b10d36192c42583990586228c12d84f10a9615fc0d982bf08ce1f3c182829510d20c1c294cabf110d12762c688af0d1a212c630887888df2e243d543dd83ea0f721adc5c70d190bce1ad82f2886f10c445842798a86036413c43dd8a122baa19cc437172a21a2076c2c3047e097c076828f050108ce25c854b1146153444387690466203c24981f913a108ce2a588a30a9a221c26384eb03da14a429582bd04920f740d982330672179c2ce84730ca2198c5a88515072621a21eec4c708de20b423983a507ba144a06ec527094e12740a440db81b607cc06e85708b7b14242c043bb830601b40c341a787761eda000c1cd04a217c42ea85a50002069a0dbc4d9036d154e08c829a8a8f151c5cc43878aa60e1a2ddc00310f916b60bc8c0c8b5707ec552455b849219ba2acca8f157e0cd43304553960e2c7229bc2bd0b6906360c685c08a630d4454d842285330aec14c44cd85561eaa257c345084512ae1ac8b26874712ec1d182448953269c51a44a588ea1f6224bc2d1101d11f623a8a6e88ef0e1c583857088d708ac565445b8c12165c5a2829881232d445c8809104a511560f782bd055629841eb444f8026005c1f2444b86160fe2224c64908c5111e05d85a2884f141c1d3442180da04aa202c3570599)))) (q (q (q (ReplayFast.packedGroup 6 0x1436e804909861c3415e8149090a0aac34f4149857a063a024c347003a007c02484d508bd012618980050db2052418986c506261ce402480470096013415781eb09ee0a0c2b38049008e012c0268b0d049e1a2c584820b00f60d8453f86a084172c3434585e1050607ac267831304160694377414989b20a0c267831305fa052419c826715f618e2133c3130e09052617e8283000a1b5429e84d9099e006400e826715f61b5c10f81e902910bf6189830685070c4c141834705fa0c1e00286d9057a1c1217ec2fd000a0d6c26486ef0db21ce4183873b0afe1a5430483170e090d6e37780050db21214382434786261cf20c7c1ef031d0c8615483fc85070c841898347000a1b641418704868f14cc29e86fc867314f437743218626163c39e431386260c7e2c78090862f0af45a64313800a1b9438a84550d590c1e00e801f06410bf626b84d90d850b3636883230d9d0a8627585128447110c57f420782ce24ba0dcc9f504ea28220b1c9e102c626ea0a2c97b179a278a01cc8dd12ee04cc4b740078e260c8c38b400580960124023804d09c60514167803900b6001c0dc80ef000a088c54740058372051404e8a93040e001417e82a1059a0c1c20d812e860f162421642cd86ae04ba150c09d0a160f3c5d3812e840f06e401c805b028a03bc1678019003e0b4400282a10a1602741a6839715ae2a4c0c382cd060a0c1c17e8291050206cc509801b003a04bc20a832b05c6081c18983170dfe1de43578a890da10c5e29d831e86271a2c324837b0ec50bf62098a8e854300e402d814503722a3c07782cf000e088e2098223062a2afa111c5d7037e158414042078eba0cac1d241b98072016c16882230e8a06e438f87730032007c1cb83a2837300e402d814504460bf43a282cf000e0b4415087230e4210c421d871d0e32101404e83170bae06fc23981b9048607a40fa82470dda1b0c1038702854300e402d82fd0e8a0b441da8145059e00e402d8007013a0d3419c85d7037e11cc24d81b9048607a40fa82470b161bd4365875f034a081c1f18716840f0d9c150820685fb088c01c805b05fa1c6c183c4dd15ed0bf601c805b04460514283843b05fa120c04842fd800e007400f845f0966137419c87188447051401c805b000e0d7c17e834704460d5c57483390bae12041e7422385a20c1c3a987250446114c3a7422386461d4426784f5003a007c1d98b1d04461a2a183c007062614741af801b05a20d6c398877f060e114c1e4878107660f5c4d4445389aa2bda1adc32308761cb43978b1d16461a221a3c74505a20d1c3b942fd8072016c168877305fa1d141a3c4310ea90bf6168803900b605141ad87730ace001c18b840508a61c943a5874d068e0bf4265845d16161b1c23e85b10c7a29fc378447d83da1c1a22ec74d0e961c941af801f079212543a783b308f9114e168803900b60ed63b983a388761caa1adc35f059e001c2eb8505092606fc28e83a3013a179412185211561051601c805b028a1ae2111c64d171e11720a2c2230072016c0a284e285cb05842bf41458032007c16883b50a0e10fc3a28a7b15ae2a1c37a81170ec6150c229876d17de1c7c1cb87650d4a130c17280d905622c7c0b0835b0289114e1ab84250646068c38f86a50ebe114c365450785a21dca271c0390e6a016a1dac77308821caa1d2c2b707690b96261856e844700e402d86b905a200e402d822308721dca111c2d10eba1adc21f84410e821ca417287090d6e0afc11186f30d922b5c3ac86110749088e15a822285cb1d6c168875d15ae1d64278854b0d6e1bcc39985430e1207ce15f82a503e5088e0fa84e3044500e61688777005a00a40158039068a141c167824305020b940c345078a0e1ad421d86b28a0f10fc2208726807300bc01680290a162a741ab8039048a0b3c35d84390ead13fe139899c89f710b45c6842889b7044425f41e583ca2b7a047c05f011d134e1548570899b04145f144c58222066a25fc33f081d12ee2bc842c892f162c214447782622b72237c53f099211da234c58f07b5119e148859080a7014c0288494886f09c41398a38882f2f7c1f0c33f07990f6e2dd80dc87af2f2435843b5876a1b4a1e9c33f15e902460018090876b0124023801b003a013435887010ef62a2439f439380061cd2157c2af05661a82022c0450086103a1b5c335067e0e9a19cc5e506720b321b4c235153610721b2c2b109390d8e442843111210d16015802f07f10cc60178bf684b7108c25b85808483141c119c2c70b010886532899b07b629a210ec1e307ed064615481ed057a063e27b83fc81db04f448540dd81ba22bc2ce809190f2212c0c7809111260afc3e782bd101e0ae4076818f0122224c10e882d0f5603642a1884b04421fc415382bf0f9e1dac3b48117032222741da8a9a843b21e43d5885b04421fc403d884b031e0af440782bf0f9e0ae40488893043a186c3b58769046621a41ab850b15d2027416683cb07622a541998be704b6097c02d82fd175e090c1df889d037e1992119c7ab01ba22bc10e861b159208ca110c84b031e0af440782bf0f9e0ae406e88af09c60ad40fa829504b221a411088790662216c4dc824109fe0ecc45443318122224c06e832b115d063e048889301ba22bc195818e84ef108c1ae874884671634454418f831e) (ReplayFast.packedGroup 6 0x5a658a89710266238a01cc47d007205a4475896c8a632394489813d133905060a088ee8a5f23e409d89e28a5b23a409e896a8a571e5c3d682a50f3105964de8a1b02ca278a040c081009914a6115822f1285149e3c684790f1d1496259883487db12c41f643b78a4a0edc4bd4525955a050409f88e2876f0edc47c42198a1a0862290ca2713e604c44d642198f621eca106c20d0431146609e88d48a2b0f7c5e1805a8a1328ac52582731311141e2598b7e889b28dc533844d14c513fe16882d303d51206563849881f703ec07f848089ef03ec07f8990837306e44b9897504de25da27ac26505d9138e2618b9304250f5e1eb8175128e2502109c53d093900960138025004225520efc1df042606b2252c80907c620420b1caf30686058a00bc013002e004447040b18162129224dc027093513560af896681c7075407140b1816e02c2252c0b1017602cc47b44918026005400888da88f705540ad89b682af11ec3eb84790fa905460ab815088f711ec2524485817a019424280a083c3281c2878a2682df057c4964163893212440f08bf882a3058c0a8893902de26ba269cb95158e078c1fc41d583aa07340e981c71465038e0e384d281af035c07141c783862eb40e344d3839e075c5174481930e143c4c9418d831a270413a89c8837306e4138827313ed0636138827313850576240818c82af05440ab815d02b224b2058c4d3016202e448244d391e202d450244cb862e2a72054c4cb128a02a447840ab8156134c05a80af1195134e47b80a9129902ae05880b90156234a267c029017a016a265c0b10156233a255cb0d0a722d72068c0d100b5128e10087ea8937008449a40ad815a02cc465448585aa028a241c22b045e24921e7c0c9079d072e178800e839304445f241c78392072c0ea81c71489072e0e48a3d039629320e4c1c903ae074c52144818396075c4fe418d9402072450640f584e209d451840d381ea0634069447f812221da23ec0390282181a0b4c1390276236201cc8ed0071055e4d989e102ae24f20a8c15102d2054c0b2892e82a3058c0a8814f126511de0aa820788ee05ac1034477927205c44d7411581d60452238c17f04be090a179c12f05e6003a22ec1f508b3137c25e432183da0c82229cb0d0ae615d429984c301ba163c44d419189a20642002c02900090e061c081a888a3044420744338aca3172203ca1b134a04c44f643e98f4210c43d143e5900a10c44034115832e04520cac3bb025d046e08d878b032a1efa08dc3e50f32046c42043e58232048c3d1409381261f4c4458433112d0f7e015802d05010f6601681dd00b50bf617e83d8874b14fc2a188328127024c61e87c681db03b447a8a0f028625e2076c0ed027e0e921eec79b07661e721ecca37040224321e9cb0107a50f5e50589f904e625e202cc05917f50f4e2be889686531134194847e87930a8c32743b5946a295c139899481db03b44ca43af8a92191c31f8b4908c60fa42aa43a592f2050446f43a380ae2cd2122c1bf04890e5e26f8458848b140c238830d013a0b3c12281f9001d0e4e1e5809b001d0d861dd800e84a72d4456781dd0622140c5c1836107e2094c0848317000a0eba144c2cf092606fc282830f001e0264144437580ce04aa1b4c2c505d903de05b80f6800b00141e94331800a0cc213bc00504ed0d9e002836886cb00142984361800a12aa1adc005080d049e002812686b3001454d4347800a0dd219cc0050e910c8e002868484bf001412f4265800a0992135c00504d50c5e002835886270014550405b800a016a183c1c703a6254217ec20303fe23fa065c00501950b362848501038107c615281f0855f134426942998a7a0d920d3c34d034d052e2a1814a85170b2c1ee428382f22e8212ec2c304ba06ec121426d8a7a30ca0e2c2ab0389099e08c829884170ba414041f7802602dc0a98476801f001400741eb83820a020d2c01300222362073c28b0c0a039a040c22f045a2922026c95d12ae08ac4b1404b801a04ba024c4e503ee020410f4047800a0d14092800e803f0f9429383de803b14ec55e89c48033251411889fa800b00142c28018800b00143b9401b8986315200cc3930ed1001e4c58903027a280a002c267000a162c06e4005809607ac02682670646154424d85450032012400d801d000e00141238249003e0b3436086bf0a6a11ec15e864f0b7209bc1388982800f15140f580190e2a1bec32782a30d59001613383230a8a00640248005056a011c00386f90c9e0a8c3554047809607ac02682670646154424d8545003213dc00d8535098211ec2da851309460af432e86eb0c3e082c228400583d600640248005008e012c13681a5059a14dc36041a5809607ac02682670646154424d80190092069400386f9057a04020d2c01d08f616d451782bd034a1baa133c0490ed9093e13a8273121107ae024858d0ed9006600280490dd200642c686e48033001400c86d8803f0ad45604019800a1b5400280490dd20c8c37184c109d614342a0801b00320074025804d03d61af415a821b048e162c373849b003e151423d84a3041709bc27f41eb800a012437483230dc606942c5801f800a012437483230dc6130428685410886159c00d801d003e012c02686e70936151423d8451130628ec31e83d90b51063e15281488093)) (q (ReplayFast.packedGroup 6 0x3400280150a1a15e42c882d7172a105a00ac0150976001200ac00d000a14342bc859105c60b5c5ca801502121604613838f090a2f741ba84fa802b143400680050af2164416b8ac7172a0b8c00a8485030e0fe419a8315156a13ea00ac50d000a15e42c882d70b02134c1c7400d85c600142bc842d0852006c16b800d056e0d1453d835108161024272801506ea2ad4095838b00da01ba00ac34514f600540bf83f906160d9200acb05075100360028579056e00142bc82d7085210b400d855f008e005400680a700150036002855f003615e4216842905ae011c2728351081610240068375156a0d141c5806f81a20c0a00ac0050abe006c2bc842d08520b5c02380150842002a00ac0050af210b42af801b05ae1394204840b048600b40688a25002a01a60418514808f13941a8840b08122e344d88abf160a02f41c5825705fe0d6200dc2e30b0a00142bc842d001a0de40238c2305ae04ac03684e70a1a00142bc842d06e60de422b83b1053e0adc024819f144a2fb412189ff04a601a43e1887b103e20ec00d880280d3063c05a804d0986114c34586890c9a17e42888279104e11d4414404d916621345df88a4808f00142bc8429001a10b41b983510252011c0028579085200340948345085a0dcc28680c305ae2c14179400d800a15e427d4005801a00140e3850d05c60b5c2cc85910aee0ad41938a870a1a2f7c20b8b5b00de10743498c05071a0c0402682f9166601540d6845e809b143420b81ab07ba1354510400d813e01340e382e3001a00145ad82d7025a02040a282f916ea01a2056c34305f20154240409f800a02363cf800301b901a60848150809b01a40268343000a143417c805509320b5c563406f81ba000c3e14069809a071c17180050a1a16442bb82b5025a0d0c28682f917be2ccc5ad8055093230b42818acf06222f6422f8069028a2ca41b8808c80d31e3c3c887830f0e1e2408084930f0901360e3800d05c62d6c09680810f15003600281c70a1a003402682e3067e104c599841700aa0e8c08484dd05ae12645ca8acf0b220ad4555812d00de0542026c00d038e0b8c19f80050a1a104c5998bdf082e015408783a309ba12641a6850300d20f12006c00d038e0b8c19f80050a1a104c20b8055021e04245a882d7172a16442bb82b5025a054417780ad028a06b42f98218801b071c171833f000a14342098bdf082e03cc08783a3022604245a8834d05ae2e542c884e1025a00340a289d3080e0ddc04f806902c6038c1ce815714e6074451389ad13e629c418e81f6801b04b42938a2714aa277407b89f2800b00140e382d705c6157420481f3150e2d6c026800d03c107ce2ae81c70816001417181f30f16037c096808083e70b8c002855d03c2071c0aa812d086d079e08b8476836315a427940a1899212aa037c06f014104960ec82cc81930d54092401583ea1a02000c01500010216167832280ef14f40f9400d80ee0f745468375001901de53681610f150036546800d025501360d5837501010016042858b0816071c026839b0742001403b84350abe09fc0f3820d056d01de042839f009b0214205843505c60b5c2af8a870812071c286836d06fa00ac1f78b5b04fe132c18b804d06ea03241bb83cf00b62dec02381e700ee06c2026c12d009a05143ca437d85c60b5c1c1816102b627621b6c08505ae10240e3850d099e131c1e7837d06da03241fc839d00d1133e01583ef04fe132c02687ba898f02145438b5b05c6071c1e2c78b025a0512042c50d078a14340668409142a2d6c0e38585025a05141d3406980d20212260c95b140512f64d8800e878b2a1c5cd83c4804f009c0108964817302dc05c8a52894b0b5c15a8ab2817b019405e84cf047a0bbc30b8b6b03cd126e013853488fb15d429d86da838f0b8c0e340cd867e03341e641c7838e0b5c56a44358aba0be21a3c2c5030d030e06183e0838f071c014834700da04ba1cfc39f07f1071e171843481c7071c071443585ae2f6a1d3c7af0f3a10d43d14239845a2402118c34d0c260e9a042c231010907ee1a68bfc83471fd4124881281f703ec27b40a1847207ea04fc0a1013e2f84177834d034511ee5628659054110de21b89ee831f1eb4261818e87d30fa43d7413f931a143c4d6413588f604fc4bd813512e104fe23d813f08f911ee4cd8a11026227a221bc9e70a1e27ca1cbc2db07be099210bc03b076d075e2a6864e835714840eb850f03c226ac09e891c8103126c04040d1872e06ac10b80d08713130426387ea831f1ebc3ca87ad0f32063c3cb43539256235409b893e816b02d425242a3909a0a8c4174271886e034a0ebc537144d02b623d8270815302b405440bb83ae142205ac80b08ea2022057c0b5017602bc46741418282285a118c4e5042212f20ebc1d7130e09bc4be40ad816e02b20b4c13702722442099c1330a5e28420a2c169028902064f789ab02622882026c081009a08c45284237846e0a020a0c915027a2682006c389001a0d4c59741338282244409989e8828304d40a04537935a04f449045218a42281a29ac02313b5146628c892a8a43241c09e898c8937274c2878520846308c4520447d8272278a13ac585081909c64df816713c9075e284827504e228a20eac1d716050746011849a81c7038c0ea8a2903a229320f0c1e11441) (ReplayFast.packedGroup 6 0x55c1f183d105f60364271866f039a11f4126843b007d009e08884ef0182047c08e81d70ee21dd4459889f10fa034441884c302ae0f8c1e8866f05ee0bec06c81cd034209342c9847d07fe1682009c2910026175c24380968027004c444888b107e201422a886e8027019c0dd8117002e0a445c083df004e004c239802f013e22b2017c1bb071200bc3ff880310221f7429d80bc805f13bc017884d108a1f8429c855a805f0e2401788b30fe6153415e824908f500be2778389037600bc0a4868b03462de2009c117002e11b407d8013056e058c07084290441009e0dd8117008a009c151406783560a4400b811717020f7c067839102de040423983ad08da03ec0de8309061a019c44b884103ae201a0b7c8ad1092075c406410182021ffc088c803102220243fc88130a760f4426184430a9a10ca080c4ef01821c3c385884d108a20ec05088170986055c23783d105f6138c06c83e30cde11f40e6824d007f0ffc01f40c18182075c45940fb88da0c341ac40cf808a0a8c08b801705222e04013c02717fe03060f784c30292227c29c834a8173005c55c40ab89860d2a04bc3df02b206fc074847080cf10541cc83df0a060e4c02d82650332025c0d384bd0856037c03380fa814715140c74017802e103203ec54d0a96220a02cc1450af200e2026c4eb16a9011640288130876200200bc585058a005a017c04d161a21ca00bc55d002d009e41f82b1109d005e2c7802f004e0a4403e84bf004e00bc02c8185013a005c060829100fa162c06f82e102de0114214813480b3009c017829100b201f64d8805501710166013802f00fa012c07f8a9f00b205fc19883a880fb009c1488ae906ae2a7c02c807d081d009e00b802f01460a4401340a393620cfc0678bb504c20d241354027804e005c0178185018201141e9402787a6005c0948027018205fc11b80a2804f005c170802f136204a42c5855107962d6c0d58a9f00b2103c198831b02fa06a421680110156284452c8a6b004e075200bc55d0522005a07dc3e903ee2c64290822f0225005e54f802f0b1e005c1f0833f136203ea07fc9b106c103ee02c840f01730424208811080e303fc09e8100802f00bc2c789b10b16053402c8071085207245ad820707a60fa40f08601017203ec0c981f70ba2044402d833106360cec1d4823102fe2f8424d80170a42092c2d341c980b200bc4d88183030a04245e7805b06760f4c1f4809b03f62f840a2407180b200bc4d8804500e22ba41ab811100b601f6198836b075211b403e81ea822304241c981eb061a11b2038c02f1362162c022812900b2044461a810900b601c40bec351162e003a088c02f0222061c13f8242822300bc2c589b105da01140bf807106a20a045b582b680e310b41b34045805e26c40c2804514f601c204cc885115a2284424880d0a9e193a038c0a300e2108a022c099067100be206829109b610342c78275005e0d0c228402f881a0b8c022802f033204440bc805906b504462c58551008a00bc0cc814d00b20d6c0be81ab0565011608883d30252114419a81c9008a0bca088c40d05d60b8c0cc81110b160a8c0f983d301be06ac27d8437083e266c0438168856713ec06b42b1887620e2151c8ad110a10ec433426d84da293a06bca6b13d2296406b89d48243225c090884e810f12cc25b8351010d0a7e10689e102e626ba147c94902d6277a027c587058e2e540274013864a158a008c01300222372027c057009e0f32127c8dd049e23ea146c45d03ea2eea136c4a9146a128c4854257896612dc2914239867a0f62111c28107b2158a10cc4b50972148a106c16702da26ea0f9c1f30f5d081e1b188ac83ef0f9440941f38f4210ec3ce41e78876217a0e8c58f0115073e21f886e838f288c44587d3087a21b20ddc1bb05660aac3f041bb8fe60a9c42641ab8a560a8c0cec52b05560ac440b406d855601b20c8c46705d9063e2a4888a82df063c3d4416390761f940f680d5107621ec40f816302cb14f41a5416390f6067441d4081877a02020acc1bf0501055e29d85390a7a20820a9c28f051a016a0a8c56b044503de1e183c100b5022e06e800307b6035441d80f710f5022626c8ad080d70bbc045808900d60eaa0a7c52d1379052e60a80ef0a0213fa089c519129d043e4d289ed026e2462080c101045608bc46641018472234207fc483130a08b449440f78292200a071c4d10179028642680a11089034645980a1113d030e1a1833f0a4502f60f6834a816f059405b8159029e27b205bc9b502a6276205ac2bb04d902b607781bb0501027e45587ef10920644406402f805200bc1d4400585c20012047c53d103d02061df805a80df135c27e40058b0a0012034c22f011d01365ab8b0d0fd500162c78004803f0134408400581020b8c2ae858b0aa2001414f83fb16b601a421688770a762d2c34486250bf2113c3d488490ece20ac06c814b04f2007c4c6897b135a073c05b80ff065101a600288770b160adc272806f01020b5c2ae82df08161024002829f16961a242fc809f109220ac22a880d04f207d40cf8069043d027e00287a88103162c00288aa80df0014456406d89860522002c2e10009006e27584e90fb500360b5894a800b0034002850d003615e42c882d70159011e0de828080371574006401583ce081c0ad816e801b))) (q (q (ReplayFast.packedGroup 6 0x135c12b838a80470d141b3400f8076002c011841b06ba08d41a2800e8047011c01d802305ba2e7c13b40478046011c028800b01222d6c02c8039000a1642011c04b05d6012c0bb800b032e0664011858b00d9008e02582e305d206640bb8179021605ec01d8129008e002c02883e7029a16442a8834507e60fe4216855d00b6070c14081d9001e026410d8ba309220bc406681bb04da013403c802305fa11343f54023804602bc196850f011e257c0348908811f2adc587808781f225a203cc9c7017626240698a4a809b275c52d80f901cd012e025800b05b60b9c07780ff157e0a040c3830f03b5012e026858b0122012c005806586d2014e5e58abe809b012c02885910122157c1b4404b801601442bc8591000a2a3a023c03b009a0314025804d0076002c06282e9031601e4028811707aa05ec0bb8c07070210941c2859105c60d141f983f90aba016c1828bab050206cc557804703d206ac0a385c50b8617243248a970d1e0a6c423837b10a620f41d28572809b002c01d804d068a014c5f082ef171a06040bf83f30812102c2af800509e9014e032800a809b00ec0288591065602445ef81a90097021c211403b8096042c01d404b801603bc0268053007605340cb819905d20bac16e82e30b160a041ef809d00b6070c0ec804b0132026c0c485d3043606ec047404b8016014c077803b032e066417482dd013a01342c582e305d605340258096813b2ae4111833707e9025e2a8855d019a025c06b404b87be03bc0258a8f07f2102402d804706290266225800e812f206421b8139027e26aa047c99b14b209c44ea40538076002c0cb819901de01b2022c91100a627a201dc04d011e02640478097009a002c173803b16b6085c022840b08120e5a022c08f009a00ec5ad83b7012e085c10a809c8077023c0268045012e0b9c00580c70076098c04f80e107e204541898562813f025c01d8215011e013404ec0510af6164204bc04d012e023c1db810d06d1023e0708097009a0b5c0a2804b011d025e02680970ba602660708134812f174c028800b012200142528590811f027c005406581de0d1a026c08f0016025c032809d05b60264026409f81de03fa04ec4970016027407781b4813303bc0ca4065813e031c005808f05b602640328beb05de096411e80c90979027e047800b013a0b6407785d30305027604780970af20da204cc5d30309012628384e50092072c1c54097892e01442c84091951e002a047c00b01de002c24b8085832e0664036c06d151d016e205840900b5008e01180211261020607a898104de263a03ec22f12a501ee4938131127501b61fc885106610146005858505a6083c07782d500da30d402881b5029501b62c280ef05d2194c0a5406b877604bc0c14067947e2562029c137133501360708058808b03841db402f8d161934324854b08c60e5414e400b8016083c00585870026007c009802f0f42002c3d487ad09861e9c3ce84ed0f321a9c351858501ba14cc13e847906fe19143238649080610042cb865d0cf630042898511088e155a017c00b05a62b1c00540138026160c00540138026161c0054013801600bc06e8003107621dc437887b055614cc24e868b0c921934022820f0025011606e85490006035443b82ad10ea13a423c827d08c6144442f830507620d5c213402f8b0a002a009c86f10e210bc42f400b8026002c00fc58b0119002e009801f00160fa2013c58f0119007e08b80130f5a1e5c29e8799033a007c0718792803f004c3d68799033a009c00f8794804f1ebc0eb87a0803f0a540f940138026007c427883b0b16024200fc01f0026162c1ed809110de21c42c5843107b5007e009858d0026162c06e8003003e1094022401f8026162c06e800307b621bc051801f1006009c3f282a7005e011639b8366805f162c1ed857901ba000c42a847f004e1f9403d87370876217c04e850b080a2ba4122806b04ba0f2c199836f10ea037c24c88f308f214c2013c003052a079a00fc58b07b6037400183c9103d005e60588748027005c4278013063e20ea00bc013002e22cc18f887a802f005c2348012802f0b1400b8013003e024439b886f0876217c130809d0c0209741e58080803f163c009401785560744009c2c50b220a440d5801f0026005c44288ab1056228443b8b230d122cea00bc3df002e009c4448ab9116610ec4358295013a0adc1e5825d008a122c017404580a6125418983410751009e013888b1062229c1098689164621f2013c0b908e6009c01fc53b011d009e261849d0d161a24324864d05420a7412383b10c02009c4418861072a0952013c43b004d00be12f805b03320642013c85f1646219200fc013002e026400f8027109e204c41881ef0a7a02ac08b800b0241009e04c804d15720f7c2398027091612340f580e900b600bc41f8817108e084c271843b0d160ec441c8649050a172a017c07d09860524402880b0ff21ff4222853d08661a2c1f58448804f01f42618157093a123c34586890c9219341508027108a1ffc2358846804f01f40a488051012202c3fc825507d60542009c29107be004c01381590bae124c074848709120c4c0cc8084804f009c4428889111620fc0368804804f06ac00b8291170205bc05c8473004e213c387870b109a21143ff883b0142205c02684c3070e) (ReplayFast.packedGroup 6 0x19605280a700c90186006837500c101ee1638ac70b0a161c0788057009e042424c832e80a72cdc174805303d501e603c807b120607fc47e407b840a080c5164079946a293c100890a80ef20c421f8822809b0afc14b402d805a0132034c4c102ea05844a2406782ce05ac49b4063801e0022028c93f02e226d2015c02b1859011600a8352808705fc210403b8a4a0142017c2bf05821ffa013c081076900760b981751261005600a800f16e9005600e803b0216005200ec015179e007417180b7003f003c002401d802a042c0994015828a0054171804502d204ec471401592e223bc0a1804505c60512005c9cb02e22582004c7990086009c3d484c3003e06ac004879500d205243d740098f2e010c01387a9003e06ac00582130d1619343248015094e00243c981f509860b2c2c2828b01ba06cc23285b30f4d002e00a84a700121e4c0218797003e06ac3cc80270f52130c3d7821307321e9c2a58077000a002c14a80ef00c60fe401781e308e62eac5de401580121e4c0218797003e06ac3cc80270f52130c03487af09d6019c10983fd022e1a2c15f8399000a002c3d3855900c606c43d140098f3207b43cb80430a7a007c0d580270f52130c0f882af0d062a5c14d811700d21ebc15f801d000a002c00480150ab20e9a034c5850119018e00a879c8087007c3d640298052024a020c175022500ae12980928053003c1f4400980120a2200ac0090195004e5ea8009868a1aa4009802b029a010c02080090052066c0958014807f056c4a540138026001200ec4d102921e5200dc15f124d001600287bb0f1601f43e887bf0556020c2618149010d001603e87d10f7e020c2618565000a1ee40f682d10fa613ac03182b90f7a2a14033868b0d06045c08d864d003a006c3e5401d8dbe01e453d851c800b0b0c03e87d10f7a14f43df878b0556020c261856500d200741688399000a1f4c3e581170a96036c14c82930d06006e2578c12800b01f43e881f50f16020c16883990fa61f2c00d829900f60374148803f08e611d43e484df000a2d84511403f8d161924041807d0fa21e2c3df82ab098600bc5a387c10762142c1ab803e80f71e2c03e87d101060a6434586490d1214f42b2847900f5007603e87d10f7a14f43c587bf0556020c26187c7023615c43418a9705ea12b400e801680d301f412c80830a1a1aec168819115b22cdc0348b7517ea2f54143810507e6071a043c7d3010b161400140838006163c3e6407d8b16000a03dc63f075e151c3e240798b6606fc28281f9024d002e005878a80d3086c1f68525051900160028562800703740018016807f2c8412a40179076207c00b80790f85005e00b887b0b06162c2c6887d01ba21dc15f8bb30d2a18241e3879e802f03545bb868314ee005c43e82bf00f5005e06a8b770d062a5c62a8803054a005c2c3858510ee00fc3f280690f3d00fe1658c2110aa01f45ca885e802f03544388123010621ec01f82a516ee31541a584390d16200c0f6887d0c9216143f2858701ba0a2c1cc801710ed020e4388583087221f203ec0dd076613b406a82a509c6315423c880310ea0b2c563407b8afe110443a885f04a6073a03cc00f0f3d01a60f68552803314a400c406580d20192038c1230a760a942b8801d0d0612b459e406180c203b202cc15f00b101be1ab8bb680b703b40a082e100b501b60d98bd080cb019414f815b136501ae563825b172a0822030c16102ea01844a4406982c20a7a006c00d02da05840ba8938801b01a400689e080d305540af893c80cf0a940b2406582aa0832031c4d10641018649181431195016e003850f1235016603d894880a70414078400184e60002028c21b051a319c335404b83d6015406f404797be131201ec28d17b100b602c8066804708bc115803c801f008c007800b05b60bac173826904c203bc0f58253069d008e005802d0046002c007804701de163c0424047801603bc162806a807b01c44a1403b85ae04ca016c00f0b1a10b400580ef001e011c0cb819900a2135c005802d0a2e07741ec831301860fda016c047001e01441748197033200f402d804b005a0b8c16e858f001600ec28d80f703b202b40078643001e135c60181290b5500ee26b8523007613e4029405b89ae0ee460b823900dd0166115807c80a7309c10e403d808e0b8c16e8199001e002c02581790352301403184d715e20144016803d03ba0894547403d843200f455784f903810146023804b05ba05dc105404d948e293c11689608097003c2c684fa809303f40434047801e163427d800f0b1a10b402680470832002c00784d70096147c1c5805100c2190c16b89b100922afa028c04d001e012c28f84d7008e10641c5800b0b1e163415b80510592025417689b103ca0d6402980eb05e20fda028c00f0b1a06ec2c780510115012e00784d70016011c026841900de016c032800f00de135c00581290b1e0e2c1e0804b036e118402c809080970f0c03782d7154e012a02dc00f00de135c0058047009a106402d806586e6148c27c81e3157d016e007858d056e06ec26b805107160f041e1805b05920bb44d8815280b7163c2c6808a80b30f2c209404d801e163421680470832002c007858f009a0194048404d801e002c2c682d7056e020c1088aa70112012e0778c34808f003c2c684288077)) (q (ReplayFast.packedGroup 5 0xf1c00a860b033e17e413c8016800f0b5c031800d0842004c00482e101c2003c0038063000a0034014802503fa02a401181a51296039447a89790042017c16f8a0b01fa074c2d285af0031008e0af8929027a2342007c063000a0b840158069002602a4006800901c200a401281fd02ea058400788cb0256017413d827f00460c1c12885ef15fa006600c807e80570034031842080532c6401481730086053a014c0411631004e03183750019003e019816102ea24ba006c063000a004c014800f05ae2dd4006400f8026018c002806501c200a4004800f16ea0162014c0090026038403081448027018c009401f8006014a007c00900c6001414780e116ea00e2001c0650012018c0028003010a003c40b88310882207412988290a9613c4343400f810a019400f8063000a14f40078841112e0afc06d854b0056223a007c003010a00240318005167600a4341868d109e29dc2e384411072094c53d8847022e0b940074029800a046459d86830d1a2a5c2e383c702c2003e5928016800701940048063000a00a400781c706ae01dc59d8683152e000c01a883e80072cec3418a970d16192429e843f109e046405a8067078e154c40987f5057207a428583990006117412c88a7113e01b411f400f80c600140078823087a090440e400f8012018c002800f107e10f41208838801f2cec3418a97078e05840074029803e018c0028841104a00a405a82d1100d00d608c804d04ce222c1688804803f021403180050872213c4188063000a007c00b40038b2a000a019c173007d00c61f6803a80470ae401140038006005a007c2d1001d007e0918071054a128424f829b15de2712001c009003e0024424811900ae00c4001853b006620340f782bb038900ce004811900ae0aac2c28399115a228415f854b09e2116c5dc40318012015c3f78b570d062a5c0188085115a2a2c4244031803e002200dc01b141e05d44a4401b82c208a200ac1b9049e04f400d401395b22cdc00a8105179e004c16e8061006100560048061002a01440024031801200140228175021d00060188033006a080400040678552038a00cc35f003101460338050807f05c401f406580fa06aa030c07d09f5016e03e87fa80af01f4455405580fa20ba029c07d1099013e03e8810809701f440a402580fa0ada00cc07d0859003e00782c7158e014c5ca82330b0a161c032800d0096040c078810700ae0154079804f07ae0c6424c807b024a06b4012815d03fa0dd403081df034a02c40348ae10cf2006402d404b858e2b1c025807d058e003411984b90962003c1ba8061056e0b8416f821f024a0a02025c10d0095) (q (ReplayFast.packedGroup 3 0x1ac02383f08007018c0068007166e04ac039837505d601d400781ad000209fc00680070b5a0bac08582e900c6001401682430006016c025802f004d000600382eb001a018c0968001099a010c08282530cfe01bc59b81c1005a000c027400180c6001c174800d025a0d5c140837500c6003400382e905d62cdc0048005021600440b9801d139225a401b88e7138e0a0c11d80490166089c01e89c3031a00042d14009821600140058bf3017e00c40d68079004e1f7a003c009000e018c0068065000a108400d400f87da086c22c81ae80130194031800d08420b640038063000a0384004800d06ea0ae400f800300aa) (ReplayFast.packedGroup 1 0x382dd000e0b8c0328007001a018c00280010b5a000c00e800a800700340038063025a133456c80030b0a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18355 : (runProg 6 (evenMask 217) (s18355,get4 s18355 0) p18355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  intro h46 h47 h48 h64 h78 h89 h91 h96 h106 h112 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u25 := (R u89 Z1235 89)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u90 := (R u121 (R u91 (R u89 Z1265 89) 91) 121)
  have u93 := (R u121 (R u91 (R u89 Z1274 89) 91) 121)
  have u81 := (R u121 (R u91 (R u89 Z1276 89) 91) 121)
  have u73 := (R u121 (R u91 (R u89 Z1277 89) 91) 121)
  have good : Claims4 f s18355 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5261 u48 48) u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1088,Z7421,Z1088,Z1088⟩,Z2250,Z3581⟩,⟨⟨Z264,(R (R Z5796 u48 48) u112 112),Z264,Z264⟩,(R (R u91 Z1392 91) u123 123),Z2693,Z3868⟩,⟨⟨(R u4 Z566 4),Z6809,(R u4 Z566 4),(R u4 Z566 4)⟩,(R Z1760 u106 106),(R u117 Z2843 117),(R Z4310 u90 90)⟩,⟨⟨Z745,Z7086,Z745,Z745⟩,Z1968,(R (R (R Z3263 u111 111) u123 123) u125 125),Z4718⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5376 u90 90) u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1126,(R Z7475 u46 46),Z1126,Z1126⟩,(R (R Z2346 u105 105) u125 125),Z3707⟩,⟨⟨Z329,(R (R Z5843 u48 48) u112 112),Z329,Z329⟩,Z1505,(R u53 Z2725 53),(R (R Z3988 u78 78) u90 90)⟩,⟨⟨Z609,(R Z6879 u46 46),Z609,Z609⟩,(R u4 Z1827 4),Z2904,Z4490⟩,⟨⟨Z873,Z7139,Z873,Z873⟩,Z2013,Z3351,(R (R (R Z4869 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z5559 u48 48) u93 93) u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1179,(R Z7574 u46 46),Z1179,Z1179⟩,(R u47 Z2421 47),Z3780⟩,⟨⟨(R u68 Z366 68),(R Z6517 u46 46),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1573,(R u53 Z2754 53),(R Z4134 u93 93)⟩,⟨⟨Z666,Z6932,Z666,Z666⟩,(R u68 Z1863 68),(R u57 Z2955 57),Z4590⟩,⟨⟨(R Z966 u81 81),Z7204,(R Z966 u81 81),(R Z966 u81 81)⟩,Z2068,Z3428,(R (R Z5005 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5718 u48 48) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1217 96),Z7739,(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2613,Z3830⟩,⟨⟨(R (R (R (R Z491 u73 73) u78 78) u90 90) u106 106),Z6740,(R (R (R (R Z491 u73 73) u78 78) u90 90) u106 106),(R (R (R (R Z491 u73 73) u78 78) u90 90) u106 106)⟩,(R u128 (R u96 Z1647 96) 128),(R u117 Z2787 117),(R (R Z4228 u48 48) u112 112)⟩,⟨⟨(R u47 Z715 47),Z6992,(R u47 Z715 47),(R u47 Z715 47)⟩,Z1931,Z3098,(R (R Z4652 u48 48) u112 112)⟩,⟨⟨(R u68 Z1012 68),Z7298,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R Z2159 u46 46),Z3531,(R (R (R Z5108 u48 48) u93 93) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5292 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1100,Z7434,Z1100,Z1100⟩,Z2276,Z3591⟩,⟨⟨Z277,(R (R Z5800 u48 48) u112 112),Z277,Z277⟩,(R (R Z1415 u27 27) u32 32),Z2701,Z3876⟩,⟨⟨(R u68 Z581 68),Z6829,(R u68 Z581 68),(R u68 Z581 68)⟩,Z1797,(R u117 Z2847 117),(R Z4390 u93 93)⟩,⟨⟨(R Z757 u111 111),Z7108,(R Z757 u111 111),(R Z757 u111 111)⟩,Z1972,(R u128 Z3301 128),(R (R Z4737 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z5398 u48 48) u90 90) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1130,Z7501,Z1130,Z1130⟩,(R (R (R Z2397 u78 78) u106 106) u112 112),Z3715⟩,⟨⟨(R u4 Z335 4),(R (R Z5847 u48 48) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,Z1509,(R u53 Z2731 53),(R (R (R Z4024 u48 48) u78 78) u112 112)⟩,⟨⟨Z640,Z6892,Z640,Z640⟩,(R u4 Z1834 4),(R u57 Z2919 57),Z4522⟩,⟨⟨Z888,Z7152,Z888,Z888⟩,(R Z2025 u111 111),Z3357,(R (R (R Z4885 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5568 u48 48) u93 93) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1186,(R Z7601 u46 46),Z1186,Z1186⟩,(R u57 (R u53 Z2525 53) 57),Z3789⟩,⟨⟨(R u68 Z373 68),(R Z6673 u46 46),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u96 Z1587 96),(R u53 Z2758 53),Z4158⟩,⟨⟨(R Z677 u46 46),Z6936,(R Z677 u46 46),(R Z677 u46 46)⟩,(R u53 Z1879 53),(R u57 Z3002 57),(R (R Z4596 u48 48) u112 112)⟩,⟨⟨(R u4 Z978 4),Z7238,(R u4 Z978 4),(R u4 Z978 4)⟩,Z2079,Z3458,(R (R Z5036 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5735 u48 48) u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1226 96),(R Z7759 u46 46),(R u96 Z1226 96),(R u96 Z1226 96)⟩,Z2645,Z3837⟩,⟨⟨(R u91 Z525 91),(R Z6760 u46 46),(R u91 Z525 91),(R u91 Z525 91)⟩,(R u128 (R u96 Z1651 96) 128),(R u53 Z2807 53),Z4246⟩,⟨⟨Z719,Z7043,Z719,Z719⟩,(R Z1950 u46 46),(R u57 (R u53 Z3122 53) 57),(R (R Z4662 u48 48) u112 112)⟩,⟨⟨Z1023,(R Z7358 u46 46),Z1023,Z1023⟩,Z2191,Z3540,(R (R Z5165 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5296 u48 48) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1110,(R Z7449 u46 46),Z1110,Z1110⟩,(R (R Z2291 u106 106) u112 112),Z3596⟩,⟨⟨Z303,(R (R Z5819 u48 48) u112 112),Z303,Z303⟩,(R u96 (R u91 Z1427 91) 96),Z2713,Z3880⟩,⟨⟨(R u68 Z590 68),(R Z6844 u46 46),(R u68 Z590 68),(R u68 Z590 68)⟩,Z1808,(R Z2880 u64 64),(R (R (R Z4396 u48 48) u93 93) u112 112)⟩,⟨⟨(R (R Z781 u32 32) u48 48),Z7122,(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,Z1977,(R u128 (R Z3311 u112 112) 128),(R Z4750 u78 78)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R (R Z5402 u48 48) u90 90) u112 112),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1146,Z7513,Z1146,Z1146⟩,(R u47 Z2413 47),Z3737⟩,⟨⟨(R u4 Z345 4),(R (R Z5851 u48 48) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,Z1519,(R u117 Z2737 117),(R Z4046 u78 78)⟩,⟨⟨Z653,Z6907,Z653,Z653⟩,(R u68 Z1848 68),(R u57 (R Z2929 u25 25) 57),Z4550⟩,⟨⟨(R (R Z915 u81 81) u90 90),Z7178,(R (R Z915 u81 81) u90 90),(R (R Z915 u81 81) u90 90)⟩,Z2030,Z3376,(R Z4889 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5582 u93 93),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1203 u32 32),(R Z7656 u46 46),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2582,Z3803⟩,⟨⟨Z384,Z6722,Z384,Z384⟩,(R u91 Z1597 91),(R u53 Z2762 53),Z4182⟩,⟨⟨Z707,Z6960,Z707,Z707⟩,(R u117 Z1905 117),Z3052,Z4614⟩,⟨⟨(R u4 Z986 4),Z7251,(R u4 Z986 4),(R u4 Z986 4)⟩,(R u57 Z2086 57),Z3472,(R (R Z5040 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R (R Z5761 u48 48) u106 106) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1300,(R Z7813 u46 46),Z1300,Z1300⟩,(R (R Z2665 u113 113) u123 123),Z3854⟩,⟨⟨(R Z541 u73 73),Z6781,(R Z541 u73 73),(R Z541 u73 73)⟩,(R u65 Z1689 65),(R u53 Z2817 53),(R Z4278 u90 90)⟩,⟨⟨(R u47 Z723 47),(R Z7064 u46 46),(R u47 Z723 47),(R u47 Z723 47)⟩,Z1957,(R Z3180 u64 64),(R (R Z4669 u48 48) u112 112)⟩,⟨⟨(R u53 Z1041 53),(R Z7388 u46 46),(R u53 Z1041 53),(R u53 Z1041 53)⟩,(R (R (R Z2236 u105 105) u111 111) u123 123),Z3547,(R (R Z5175 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5336 u90 90) u93 93),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1120,Z7456,Z1120,Z1120⟩,Z2330,Z3675⟩,⟨⟨Z321,(R (R Z5838 u48 48) u112 112),Z321,Z321⟩,Z1471,Z2717,Z3884⟩,⟨⟨Z602,(R Z6852 u46 46),Z602,Z602⟩,Z1816,Z2891,Z4470⟩,⟨⟨(R u96 Z792 96),Z7132,(R u96 Z792 96),(R u96 Z792 96)⟩,Z2004,Z3333,(R (R (R (R Z4819 u48 48) u78 78) u93 93) u112 112)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z5535 u48 48) u93 93) u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1167,(R Z7527 u46 46),Z1167,Z1167⟩,(R u47 Z2417 47),Z3756⟩,⟨⟨(R u4 Z352 4),Z6313,(R u4 Z352 4),(R u4 Z352 4)⟩,Z1553,(R u117 Z2745 117),(R (R Z4094 u48 48) u112 112)⟩,⟨⟨Z658,Z6917,Z658,Z658⟩,(R u68 Z1857 68),(R u57 Z2951 57),(R Z4566 u106 106)⟩,⟨⟨(R Z941 u27 27),Z7192,(R Z941 u27 27),(R Z941 u27 27)⟩,Z2059,Z3412,(R (R Z4914 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5689 u48 48) u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1210 96),(R Z7693 u46 46),(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R (R Z2608 u113 113) u122 122),Z3826⟩,⟨⟨Z459,Z6733,Z459,Z459⟩,(R u128 (R u96 Z1639 96) 128),(R u117 Z2783 117),(R Z4214 u106 106)⟩,⟨⟨Z711,Z6972,Z711,Z711⟩,(R u117 Z1913 117),(R Z3075 u64 64),Z4630⟩,⟨⟨(R u68 Z999 68),(R Z7261 u46 46),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2145,Z3498,Z5048⟩⟩,⟨⟨⟨Z228,(R (R (R Z5771 u48 48) u106 106) u112 112),Z228,Z228⟩,(R Z1313 u25 25),Z2671,Z3861⟩,⟨⟨(R u4 Z554 4),(R Z6789 u46 46),(R u4 Z554 4),(R u4 Z554 4)⟩,Z1723,(R u117 Z2833 117),(R Z4290 u90 90)⟩,⟨⟨Z733,Z7073,Z733,Z733⟩,Z1964,(R u128 Z3200 128),Z4686⟩,⟨⟨(R u117 Z1065 117),Z7402,(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R (R (R Z2241 u105 105) u111 111) u123 123),Z3566,(R (R (R Z5201 u48 48) u90 90) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5270 u48 48) u106 106) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1090,Z7425,Z1090,Z1090⟩,Z2252,Z3585⟩,⟨⟨Z270,(R (R Z5797 u48 48) u112 112),Z270,Z270⟩,Z1394,Z2694,Z3873⟩,⟨⟨(R u68 Z574 68),Z6820,(R u68 Z574 68),(R u68 Z574 68)⟩,(R Z1762 u106 106),(R u117 Z2844 117),(R Z4374 u93 93)⟩,⟨⟨(R Z754 u111 111),Z7093,(R Z754 u111 111),(R Z754 u111 111)⟩,Z1969,(R u128 (R u96 Z3294 96) 128),(R Z4733 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z5383 u48 48) u90 90) u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1127,Z7477,Z1127,Z1127⟩,(R (R (R Z2347 u105 105) u111 111) u125 125),Z3708⟩,⟨⟨Z330,(R (R Z5844 u48 48) u112 112),Z330,Z330⟩,Z1506,(R u53 Z2726 53),(R (R (R Z4021 u48 48) u78 78) u112 112)⟩,⟨⟨Z615,Z6886,Z615,Z615⟩,(R u4 Z1828 4),Z2908,Z4510⟩,⟨⟨Z875,Z7140,Z875,Z875⟩,Z2016,Z3352,(R (R (R Z4876 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5564 u93 93),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1180,Z7576,Z1180,Z1180⟩,(R u57 (R u53 Z2512 53) 57),Z3784⟩,⟨⟨(R u68 Z367 68),Z6549,(R u68 Z367 68),(R u68 Z367 68)⟩,(R u96 (R u91 Z1584 91) 96),(R u53 Z2755 53),Z4142⟩,⟨⟨Z669,Z6933,Z669,Z669⟩,(R u68 Z1864 68),(R u57 Z2956 57),(R (R Z4593 u48 48) u112 112)⟩,⟨⟨Z970,Z7205,Z970,Z970⟩,Z2072,Z3451,(R (R (R Z5014 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5725 u48 48) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1219 96),Z7742,(R u96 Z1219 96),(R u96 Z1219 96)⟩,Z2634,Z3832⟩,⟨⟨(R Z514 u27 27),(R Z6744 u46 46),(R Z514 u27 27),(R Z514 u27 27)⟩,(R u128 (R u96 Z1648 96) 128),(R u117 Z2788 117),Z4230⟩,⟨⟨Z716,(R Z7005 u46 46),Z716,Z716⟩,(R Z1946 u46 46),(R (R Z3102 u122 122) u123 123),(R (R Z4654 u48 48) u112 112)⟩,⟨⟨(R u68 Z1015 68),(R Z7303 u46 46),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2160,Z3534,(R (R Z5131 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5293 u48 48) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1101,Z7435,Z1101,Z1101⟩,Z2278,Z3593⟩,⟨⟨(R Z279 u78 78),(R (R Z5801 u48 48) u112 112),(R Z279 u78 78),(R Z279 u78 78)⟩,(R (R Z1419 u27 27) u32 32),Z2706,Z3877⟩,⟨⟨(R u68 Z583 68),Z6839,(R u68 Z583 68),(R u68 Z583 68)⟩,Z1802,(R u117 Z2848 117),(R (R (R Z4393 u48 48) u93 93) u112 112)⟩,⟨⟨Z758,Z7109,Z758,Z758⟩,Z1973,(R u128 (R u96 Z3303 96) 128),(R (R (R Z4744 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z5399 u48 48) u90 90) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1134,Z7502,Z1134,Z1134⟩,(R (R Z2398 u78 78) u112 112),Z3719⟩,⟨⟨(R u4 Z339 4),(R (R Z5848 u48 48) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,Z1510,(R u53 Z2732 53),(R Z4026 u78 78)⟩,⟨⟨(R (R (R Z646 u73 73) u78 78) u93 93),(R Z6897 u46 46),(R (R (R Z646 u73 73) u78 78) u93 93),(R (R (R Z646 u73 73) u78 78) u93 93)⟩,(R u4 Z1836 4),(R u57 Z2920 57),(R (R Z4526 u48 48) u112 112)⟩,⟨⟨Z903,(R Z7159 u46 46),Z903,Z903⟩,(R Z2027 u111 111),Z3359,(R (R (R Z4886 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z5569 u48 48) u93 93) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1189,Z7633,Z1189,Z1189⟩,Z2560,Z3791⟩,⟨⟨(R u68 Z377 68),Z6716,(R u68 Z377 68),(R u68 Z377 68)⟩,(R u96 Z1588 96),(R u53 Z2759 53),(R (R Z4162 u48 48) u112 112)⟩,⟨⟨(R Z678 u46 46),Z6937,(R Z678 u46 46),(R Z678 u46 46)⟩,(R u53 Z1885 53),(R u57 Z3010 57),Z4598⟩,⟨⟨(R u4 Z980 4),Z7248,(R u4 Z980 4),(R u4 Z980 4)⟩,(R Z2080 u112 112),Z3469,(R (R Z5037 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5736 u48 48) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1228 96),(R Z7764 u46 46),(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2649,Z3839⟩,⟨⟨Z526,Z6764,Z526,Z526⟩,(R u128 (R u96 Z1652 96) 128),(R u53 Z2808 53),(R (R Z4258 u90 90) u93 93)⟩,⟨⟨(R u47 Z720 47),(R Z7049 u46 46),(R u47 Z720 47),(R u47 Z720 47)⟩,Z1951,(R u57 (R u53 Z3123 53) 57),(R (R Z4664 u48 48) u112 112)⟩,⟨⟨(R u53 Z1027 53),Z7365,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u47 Z2200 47),Z3543,(R (R Z5172 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5297 u48 48) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1113,Z7453,Z1113,Z1113⟩,(R (R Z2294 u106 106) u112 112),Z3613⟩,⟨⟨Z304,(R (R Z5820 u48 48) u112 112),Z304,Z304⟩,Z1461,Z2714,Z3881⟩,⟨⟨(R u68 Z592 68),Z6846,(R u68 Z592 68),(R u68 Z592 68)⟩,Z1813,(R Z2881 u64 64),(R Z4398 u93 93)⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z7126,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,(R u47 Z1979 47),Z3319,(R (R (R Z4761 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z5407 u90 90),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1151,Z7520,Z1151,Z1151⟩,(R u47 Z2414 47),Z3738⟩,⟨⟨(R u4 Z346 4),(R (R Z5852 u48 48) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,Z1520,(R u117 Z2740 117),Z4080⟩,⟨⟨Z654,Z6908,Z654,Z654⟩,(R u68 Z1851 68),(R u57 Z2947 57),(R Z4558 u106 106)⟩,⟨⟨Z917,Z7179,Z917,Z917⟩,Z2033,Z3382,(R Z4891 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5586 u93 93),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1204 u32 32),(R Z7674 u46 46),(R Z1204 u32 32),(R Z1204 u32 32)⟩,Z2585,Z3805⟩,⟨⟨(R u1 Z389 1),Z6725,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u91 Z1598 91),(R u53 Z2763 53),Z4186⟩,⟨⟨Z708,Z6961,Z708,Z708⟩,(R u117 Z1907 117),Z3062,Z4618⟩,⟨⟨(R u4 Z987 4),Z7252,(R u4 Z987 4),(R u4 Z987 4)⟩,(R u57 Z2089 57),Z3488,(R (R Z5041 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R (R Z5768 u48 48) u106 106) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1302,(R Z7828 u46 46),Z1302,Z1302⟩,Z2666,Z3858⟩,⟨⟨Z546,Z6783,Z546,Z546⟩,(R (R Z1706 u105 105) u113 113),(R u53 Z2818 53),(R Z4282 u90 90)⟩,⟨⟨(R u47 Z724 47),Z7068,(R u47 Z724 47),(R u47 Z724 47)⟩,Z1961,(R (R Z3181 u46 46) u64 64),(R (R Z4670 u48 48) u112 112)⟩,⟨⟨(R u53 Z1043 53),(R Z7393 u46 46),(R u53 Z1043 53),(R u53 Z1043 53)⟩,(R (R (R Z2238 u105 105) u111 111) u123 123),Z3548,(R (R Z5176 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z5356 u48 48) u90 90) u112 112),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1123,(R Z7457 u46 46),Z1123,Z1123⟩,(R (R (R Z2342 u105 105) u111 111) u125 125),Z3677⟩,⟨⟨Z322,(R (R Z5839 u48 48) u112 112),Z322,Z322⟩,(R Z1472 u25 25),Z2718,Z3885⟩,⟨⟨Z603,Z6854,Z603,Z603⟩,Z1818,(R u128 Z2893 128),Z4478⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z7133 u46 46),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,Z2007,Z3337,(R (R (R Z4842 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R (R Z5544 u48 48) u93 93) u106 106) u112 112),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1174,Z7544,Z1174,Z1174⟩,(R u47 Z2418 47),Z3763⟩,⟨⟨(R u4 Z353 4),Z6329,(R u4 Z353 4),(R u4 Z353 4)⟩,Z1567,(R u117 Z2751 117),(R (R Z4096 u48 48) u112 112)⟩,⟨⟨Z660,Z6922,Z660,Z660⟩,(R u68 Z1859 68),(R u57 Z2952 57),(R Z4570 u106 106)⟩,⟨⟨(R u91 Z948 91),Z7193,(R u91 Z948 91),(R u91 Z948 91)⟩,Z2060,Z3413,(R (R Z4930 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5690 u48 48) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1212,Z7695,Z1212,Z1212⟩,(R Z2609 u113 113),Z3827⟩,⟨⟨Z461,Z6734,Z461,Z461⟩,(R u128 (R u96 Z1641 96) 128),(R u117 Z2784 117),(R (R Z4225 u48 48) u112 112)⟩,⟨⟨(R u47 Z712 47),Z6973,(R u47 Z712 47),(R u47 Z712 47)⟩,(R u117 Z1914 117),(R Z3078 u64 64),Z4642⟩,⟨⟨(R u68 Z1002 68),(R Z7274 u46 46),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2151,Z3503,Z5050⟩⟩,⟨⟨⟨Z248,(R (R (R Z5772 u48 48) u106 106) u112 112),Z248,Z248⟩,(R u91 (R u89 Z1370 89) 91),Z2677,Z3862⟩,⟨⟨(R u4 Z557 4),Z6796,(R u4 Z557 4),(R u4 Z557 4)⟩,Z1726,(R u117 Z2834 117),(R Z4298 u90 90)⟩,⟨⟨Z734,(R Z7078 u46 46),Z734,Z734⟩,Z1965,(R (R Z3209 u122 122) u125 125),Z4690⟩,⟨⟨(R (R Z1070 u81 81) u93 93),Z7411,(R (R Z1070 u81 81) u93 93),(R (R Z1070 u81 81) u93 93)⟩,Z2242,Z3568,(R Z5206 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5278 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1093,Z7428,Z1093,Z1093⟩,Z2256,Z3586⟩,⟨⟨(R Z275 u78 78),(R (R Z5798 u48 48) u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,Z1409,Z2697,Z3874⟩,⟨⟨(R u68 Z577 68),Z6823,(R u68 Z577 68),(R u68 Z577 68)⟩,Z1765,(R u117 Z2845 117),(R (R Z4382 u93 93) u106 106)⟩,⟨⟨(R Z755 u111 111),Z7098,(R Z755 u111 111),(R Z755 u111 111)⟩,Z1970,(R u128 (R u96 Z3297 96) 128),(R Z4734 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z5390 u48 48) u90 90) u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1128,Z7481,Z1128,Z1128⟩,Z2382,Z3710⟩,⟨⟨Z332,(R (R Z5845 u48 48) u112 112),Z332,Z332⟩,Z1507,(R u53 Z2728 53),(R (R (R Z4022 u48 48) u78 78) u112 112)⟩,⟨⟨Z618,Z6888,Z618,Z618⟩,(R u4 Z1831 4),(R u57 Z2914 57),Z4518⟩,⟨⟨Z882,(R Z7141 u46 46),Z882,Z882⟩,Z2022,Z3353,(R (R (R Z4883 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z5566 u48 48) u93 93) u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1181,Z7586,Z1181,Z1181⟩,(R u57 (R u53 Z2518 53) 57),Z3786⟩,⟨⟨(R u68 Z371 68),Z6581,(R u68 Z371 68),(R u68 Z371 68)⟩,(R u96 (R u91 Z1585 91) 96),(R u53 Z2756 53),(R Z4150 u106 106)⟩,⟨⟨(R Z675 u46 46),Z6934,(R Z675 u46 46),(R Z675 u46 46)⟩,Z1871,(R u57 Z3000 57),(R (R Z4594 u48 48) u112 112)⟩,⟨⟨(R u4 Z973 4),Z7217,(R u4 Z973 4),(R u4 Z973 4)⟩,(R Z2077 u112 112),Z3455,(R (R Z5022 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5733 u48 48) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1222 96),(R Z7744 u46 46),(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2635,Z3833⟩,⟨⟨(R Z517 u27 27),Z6746,(R Z517 u27 27),(R Z517 u27 27)⟩,(R u96 Z1649 96),(R u117 Z2789 117),Z4238⟩,⟨⟨Z717,(R Z7018 u46 46),Z717,Z717⟩,(R Z1948 u46 46),(R u57 (R u53 Z3110 53) 57),(R (R Z4658 u48 48) u112 112)⟩,⟨⟨(R u68 Z1016 68),Z7305,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R Z2162 u46 46),Z3536,(R (R (R Z5150 u48 48) u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5294 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1107,Z7442,Z1107,Z1107⟩,(R (R Z2289 u106 106) u112 112),Z3594⟩,⟨⟨(R Z280 u78 78),(R (R Z5817 u48 48) u112 112),(R Z280 u78 78),(R Z280 u78 78)⟩,(R u96 (R u91 Z1425 91) 96),Z2707,Z3878⟩,⟨⟨(R u68 Z586 68),Z6842,(R u68 Z586 68),(R u68 Z586 68)⟩,Z1803,Z2859,(R (R (R Z4394 u48 48) u93 93) u112 112)⟩,⟨⟨(R Z779 u32 32),(R Z7114 u46 46),(R Z779 u32 32),(R Z779 u32 32)⟩,Z1974,(R u128 (R u96 Z3305 96) 128),(R Z4746 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z5400 u48 48) u90 90) u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1135,Z7503,Z1135,Z1135⟩,(R (R (R Z2400 u78 78) u106 106) u112 112),Z3733⟩,⟨⟨(R u4 Z340 4),(R (R Z5849 u48 48) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,Z1517,(R u53 Z2735 53),(R Z4034 u78 78)⟩,⟨⟨(R (R (R Z648 u73 73) u78 78) u93 93),Z6901,(R (R (R Z648 u73 73) u78 78) u93 93),(R (R (R Z648 u73 73) u78 78) u93 93)⟩,(R u4 Z1837 4),(R u57 Z2921 57),Z4534⟩,⟨⟨(R (R Z911 u81 81) u90 90),(R Z7168 u46 46),(R (R Z911 u81 81) u90 90),(R (R Z911 u81 81) u90 90)⟩,(R Z2028 u111 111),Z3373,(R (R (R Z4887 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z5570 u48 48) u93 93) u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1192,Z7641,Z1192,Z1192⟩,Z2576,Z3799⟩,⟨⟨(R u68 Z378 68),Z6718,(R u68 Z378 68),(R u68 Z378 68)⟩,(R u96 Z1589 96),(R u53 Z2760 53),(R (R Z4164 u48 48) u112 112)⟩,⟨⟨Z705,Z6940,Z705,Z705⟩,(R u117 Z1900 117),(R u57 Z3011 57),Z4602⟩,⟨⟨(R u4 Z982 4),Z7249,(R u4 Z982 4),(R u4 Z982 4)⟩,(R Z2081 u112 112),Z3470,(R (R Z5038 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5737 u48 48) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1231,(R Z7783 u46 46),Z1231,Z1231⟩,(R (R Z2660 u113 113) u123 123),Z3840⟩,⟨⟨(R u91 Z529 91),Z6769,(R u91 Z529 91),(R u91 Z529 91)⟩,(R u96 Z1653 96),(R u53 Z2809 53),(R Z4266 u90 90)⟩,⟨⟨(R u47 Z721 47),Z7053,(R u47 Z721 47),(R u47 Z721 47)⟩,Z1954,Z3158,(R (R Z4666 u48 48) u112 112)⟩,⟨⟨(R u53 Z1032 53),(R Z7366 u46 46),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2213,Z3545,(R (R Z5173 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5312,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1118,Z7454,Z1118,Z1118⟩,Z2295,Z3620⟩,⟨⟨Z315,(R (R Z5821 u48 48) u112 112),Z315,Z315⟩,(R Z1469 u25 25),Z2715,Z3882⟩,⟨⟨Z595,Z6850,Z595,Z595⟩,Z1814,(R Z2883 u64 64),(R Z4406 u93 93)⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z7128,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,(R u47 Z1982 47),Z3323,(R (R (R Z4777 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z5413 u90 90),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1155,Z7522,Z1155,Z1155⟩,(R u47 Z2415 47),Z3739⟩,⟨⟨(R u4 Z347 4),Z6133,(R u4 Z347 4),(R u4 Z347 4)⟩,(R u96 Z1541 96),(R u117 Z2741 117),Z4088⟩,⟨⟨Z655,Z6910,Z655,Z655⟩,(R u68 Z1853 68),(R u57 Z2948 57),(R (R (R Z4562 u48 48) u106 106) u112 112)⟩,⟨⟨(R Z938 u27 27),(R Z7184 u46 46),(R Z938 u27 27),(R Z938 u27 27)⟩,(R Z2052 u48 48),Z3384,(R Z4895 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z5665 u48 48) u106 106) u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1207 u32 32),(R Z7683 u46 46),(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2602,Z3806⟩,⟨⟨(R u1 Z392 1),(R Z6727 u46 46),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1599,(R u117 Z2780 117),(R Z4190 u90 90)⟩,⟨⟨(R u47 Z709 47),Z6964,(R u47 Z709 47),(R u47 Z709 47)⟩,(R u117 Z1909 117),(R Z3073 u64 64),(R (R Z4622 u48 48) u112 112)⟩,⟨⟨(R u4 Z989 4),(R Z7253 u46 46),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2138,Z3491,Z5042⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R (R Z5769 u48 48) u106 106) u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1305,(R Z7833 u46 46),Z1305,Z1305⟩,Z2667,Z3859⟩,⟨⟨(R u4 Z548 4),Z6784,(R u4 Z548 4),(R u4 Z548 4)⟩,Z1712,(R u53 Z2820 53),(R (R (R Z4286 u48 48) u90 90) u112 112)⟩,⟨⟨(R u47 Z725 47),Z7071,(R u47 Z725 47),(R u47 Z725 47)⟩,Z1962,(R (R Z3182 u46 46) u64 64),(R (R Z4671 u48 48) u112 112)⟩,⟨⟨(R u117 Z1053 117),Z7400,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R (R Z2239 u105 105) u123 123),Z3550,(R (R Z5177 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z5366 u48 48) u90 90) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1124,Z7459,Z1124,Z1124⟩,(R (R (R Z2344 u105 105) u111 111) u125 125),Z3679⟩,⟨⟨Z327,(R (R Z5840 u48 48) u112 112),Z327,Z327⟩,(R Z1473 u25 25),(R u53 Z2721 53),Z3886⟩,⟨⟨Z605,(R Z6870 u46 46),Z605,Z605⟩,(R u4 Z1822 4),Z2897,Z4482⟩,⟨⟨(R u1 Z814 1),Z7135,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2009,Z3339,(R (R (R Z4852 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5550 u93 93) u106 106),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1176,Z7567,Z1176,Z1176⟩,(R u47 Z2419 47),Z3775⟩,⟨⟨(R u68 Z361 68),Z6473,(R u68 Z361 68),(R u68 Z361 68)⟩,Z1568,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z4122⟩,⟨⟨Z663,Z6923,Z663,Z663⟩,(R u68 Z1860 68),(R u57 Z2953 57),(R Z4574 u106 106)⟩,⟨⟨(R u91 Z952 91),(R Z7198 u46 46),(R u91 Z952 91),(R u91 Z952 91)⟩,Z2062,Z3417,(R (R (R Z4945 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨Z175,(R (R Z5692 u48 48) u112 112),Z175,Z175⟩,⟨(R u96 Z1213 96),Z7733,(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R (R Z2610 u113 113) u122 122),Z3828⟩,⟨⟨Z462,Z6738,Z462,Z462⟩,(R u128 (R u96 Z1642 96) 128),(R u117 Z2785 117),(R (R Z4226 u48 48) u112 112)⟩,⟨⟨Z713,(R Z6978 u46 46),Z713,Z713⟩,(R u117 Z1917 117),(R u128 Z3095 128),Z4646⟩,⟨⟨(R u68 Z1006 68),(R Z7288 u46 46),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R Z2157 u46 46),Z3527,(R (R Z5066 u48 48) u112 112)⟩⟩,⟨⟨⟨Z250,(R (R (R Z5773 u48 48) u106 106) u112 112),Z250,Z250⟩,(R u91 (R u89 Z1379 89) 91),Z2683,Z3863⟩,⟨⟨(R u4 Z560 4),Z6797,(R u4 Z560 4),(R u4 Z560 4)⟩,Z1729,(R u117 Z2835 117),(R Z4302 u90 90)⟩,⟨⟨Z736,Z7083,Z736,Z736⟩,Z1966,Z3211,Z4692⟩,⟨⟨Z1076,Z7412,Z1076,Z1076⟩,Z2245,Z3569,(R (R Z5225 u93 93) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5285 u48 48) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1098,(R Z7430 u46 46),Z1098,Z1098⟩,Z2258,Z3589⟩,⟨⟨(R Z276 u78 78),(R (R Z5799 u48 48) u112 112),(R Z276 u78 78),(R Z276 u78 78)⟩,Z1410,Z2700,Z3875⟩,⟨⟨(R u68 Z580 68),(R Z6825 u46 46),(R u68 Z580 68),(R u68 Z580 68)⟩,Z1782,(R u117 Z2846 117),(R Z4386 u93 93)⟩,⟨⟨(R Z756 u111 111),Z7107,(R Z756 u111 111),(R Z756 u111 111)⟩,Z1971,(R u128 (R u96 Z3299 96) 128),(R (R Z4735 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z5397 u48 48) u90 90) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1129,(R Z7484 u46 46),Z1129,Z1129⟩,(R (R (R Z2396 u78 78) u106 106) u112 112),Z3713⟩,⟨⟨Z333,(R (R Z5846 u48 48) u112 112),Z333,Z333⟩,Z1508,(R u53 Z2729 53),(R (R (R Z4023 u48 48) u78 78) u112 112)⟩,⟨⟨Z619,Z6891,Z619,Z619⟩,(R u4 Z1833 4),(R u57 Z2917 57),Z4520⟩,⟨⟨Z885,Z7143,Z885,Z885⟩,(R Z2024 u111 111),Z3355,(R (R (R Z4884 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z5567 u48 48) u93 93) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1182,Z7588,Z1182,Z1182⟩,(R u57 (R u53 Z2524 53) 57),Z3787⟩,⟨⟨(R u68 Z372 68),(R Z6657 u46 46),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u96 (R u91 Z1586 91) 96),(R u53 Z2757 53),Z4154⟩,⟨⟨(R Z676 u46 46),Z6935,(R Z676 u46 46),(R Z676 u46 46)⟩,(R u53 Z1874 53),(R u57 Z3001 57),(R (R Z4595 u48 48) u112 112)⟩,⟨⟨(R u4 Z976 4),Z7228,(R u4 Z976 4),(R u4 Z976 4)⟩,(R Z2078 u112 112),Z3456,(R (R Z5029 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5734 u48 48) u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1223 96),Z7757,(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2639,Z3835⟩,⟨⟨(R Z518 u27 27),Z6754,(R Z518 u27 27),(R Z518 u27 27)⟩,(R u128 (R u96 Z1650 96) 128),Z2806,Z4242⟩,⟨⟨(R u47 Z718 47),(R Z7023 u46 46),(R u47 Z718 47),(R u47 Z718 47)⟩,(R Z1949 u46 46),(R u57 (R u53 Z3116 53) 57),(R (R Z4659 u48 48) u112 112)⟩,⟨⟨Z1018,(R Z7339 u46 46),Z1018,Z1018⟩,Z2189,Z3538,(R (R Z5158 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),(R (R Z5295 u48 48) u112 112),(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1108,Z7444,Z1108,Z1108⟩,(R (R Z2290 u106 106) u112 112),Z3595⟩,⟨⟨Z302,(R (R Z5818 u48 48) u112 112),Z302,Z302⟩,(R u96 (R u91 Z1426 91) 96),Z2710,Z3879⟩,⟨⟨(R u68 Z587 68),Z6843,(R u68 Z587 68),(R u68 Z587 68)⟩,Z1805,Z2878,(R (R (R Z4395 u48 48) u93 93) u112 112)⟩,⟨⟨(R Z780 u48 48),Z7119,(R Z780 u48 48),(R Z780 u48 48)⟩,Z1976,(R u128 (R u96 Z3308 96) 128),(R Z4748 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5401 u48 48) u90 90) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1137,Z7510,Z1137,Z1137⟩,(R u47 Z2412 47),Z3735⟩,⟨⟨(R u4 Z341 4),(R (R Z5850 u48 48) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,Z1518,(R u53 Z2736 53),(R Z4042 u78 78)⟩,⟨⟨(R (R (R Z650 u73 73) u78 78) u93 93),Z6902,(R (R (R Z650 u73 73) u78 78) u93 93),(R (R (R Z650 u73 73) u78 78) u93 93)⟩,(R u4 Z1838 4),(R u57 Z2926 57),Z4546⟩,⟨⟨(R (R Z914 u81 81) u90 90),Z7173,(R (R Z914 u81 81) u90 90),(R (R Z914 u81 81) u90 90)⟩,(R Z2029 u111 111),Z3375,(R (R (R Z4888 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5571 u48 48) u93 93) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1195,Z7643,Z1195,Z1195⟩,Z2581,Z3801⟩,⟨⟨(R u68 Z379 68),Z6719,(R u68 Z379 68),(R u68 Z379 68)⟩,(R u91 Z1596 91),(R u53 Z2761 53),Z4166⟩,⟨⟨Z706,(R Z6942 u46 46),Z706,Z706⟩,(R u117 Z1903 117),(R u57 Z3013 57),Z4606⟩,⟨⟨(R u4 Z984 4),Z7250,(R u4 Z984 4),(R u4 Z984 4)⟩,(R Z2082 u112 112),Z3471,(R (R Z5039 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R (R Z5754 u48 48) u106 106) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1299,Z7806,Z1299,Z1299⟩,(R (R Z2661 u113 113) u123 123),Z3841⟩,⟨⟨(R u91 Z538 91),(R Z6775 u46 46),(R u91 Z538 91),(R u91 Z538 91)⟩,Z1659,(R u53 Z2810 53),(R (R Z4274 u90 90) u106 106)⟩,⟨⟨Z722,Z7058,Z722,Z722⟩,Z1955,(R (R Z3179 u46 46) u64 64),(R (R Z4668 u48 48) u112 112)⟩,⟨⟨(R u53 Z1038 53),(R Z7384 u46 46),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2224,Z3546,(R (R Z5174 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R (R Z5333 u48 48) u90 90) u93 93) u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1119,Z7455,Z1119,Z1119⟩,(R Z2320 u46 46),Z3674⟩,⟨⟨Z316,(R (R Z5822 u48 48) u112 112),Z316,Z316⟩,(R Z1470 u25 25),Z2716,Z3883⟩,⟨⟨Z599,Z6851,Z599,Z599⟩,Z1815,(R u128 Z2890 128),(R Z4414 u93 93)⟩,⟨⟨(R u96 Z790 96),Z7131,(R u96 Z790 96),(R u96 Z790 96)⟩,(R u47 Z1986 47),Z3331,(R (R (R (R Z4792 u48 48) u78 78) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R (R Z5525 u48 48) u93 93) u112 112),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1161,Z7525,Z1161,Z1161⟩,(R u47 Z2416 47),Z3741⟩,⟨⟨(R u4 Z351 4),Z6149,(R u4 Z351 4),(R u4 Z351 4)⟩,(R (R (R Z1551 u78 78) u90 90) u93 93),(R u117 Z2744 117),Z4090⟩,⟨⟨Z657,(R Z6913 u46 46),Z657,Z657⟩,(R u68 Z1854 68),(R u57 Z2949 57),(R (R (R Z4564 u48 48) u106 106) u112 112)⟩,⟨⟨Z940,Z7186,Z940,Z940⟩,Z2057,Z3386,(R Z4898 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5673 u48 48) u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1208 u32 32),Z7688,(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R (R Z2607 u113 113) u122 122),Z3823⟩,⟨⟨(R u1 Z398 1),Z6732,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u128 (R u96 Z1636 96) 128),(R u117 Z2782 117),(R Z4198 u93 93)⟩,⟨⟨Z710,(R Z6967 u46 46),Z710,Z710⟩,(R u117 Z1911 117),(R Z3074 u64 64),(R (R Z4624 u48 48) u112 112)⟩,⟨⟨(R u4 Z990 4),Z7255,(R u4 Z990 4),(R u4 Z990 4)⟩,Z2140,Z3495,Z5044⟩⟩,⟨⟨⟨Z225,(R (R (R Z5770 u48 48) u106 106) u112 112),Z225,Z225⟩,(R Z1311 u25 25),Z2668,Z3860⟩,⟨⟨(R u4 Z551 4),Z6787,(R u4 Z551 4),(R u4 Z551 4)⟩,Z1720,(R u53 Z2821 53),(R (R (R Z4288 u48 48) u90 90) u112 112)⟩,⟨⟨Z732,Z7072,Z732,Z732⟩,Z1963,(R u128 Z3199 128),(R (R Z4672 u48 48) u112 112)⟩,⟨⟨(R u117 Z1059 117),Z7401,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R (R Z2240 u111 111) u123 123),Z3563,Z5179⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R (R Z5375 u48 48) u90 90) u106 106) u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1125,Z7474,Z1125,Z1125⟩,(R (R Z2345 u111 111) u125 125),Z3696⟩,⟨⟨Z328,(R (R Z5842 u48 48) u112 112),Z328,Z328⟩,Z1500,(R u53 Z2724 53),(R (R Z3986 u78 78) u90 90)⟩,⟨⟨Z607,(R Z6874 u46 46),Z607,Z607⟩,(R u4 Z1825 4),(R u128 Z2902 128),(R (R Z4486 u48 48) u112 112)⟩,⟨⟨Z864,Z7137,Z864,Z864⟩,Z2010,Z3341,(R (R (R (R Z4861 u48 48) u78 78) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z5552 u48 48) u93 93) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1177,Z7568,Z1177,Z1177⟩,(R u47 Z2420 47),Z3778⟩,⟨⟨(R u68 Z365 68),Z6497,(R u68 Z365 68),(R u68 Z365 68)⟩,Z1569,Z2753,(R Z4126 u90 90)⟩,⟨⟨Z664,(R Z6928 u46 46),Z664,Z664⟩,(R u68 Z1862 68),(R u57 Z2954 57),(R Z4586 u106 106)⟩,⟨⟨(R u91 Z961 91),Z7200,(R u91 Z961 91),(R u91 Z961 91)⟩,Z2066,Z3422,(R (R (R Z4972 u48 48) u93 93) u112 112)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z5710 u48 48) u106 106) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1216 96),Z7736,(R u96 Z1216 96),(R u96 Z1216 96)⟩,(R (R Z2611 u113 113) u122 122),Z3829⟩,⟨⟨(R (R (R Z487 u73 73) u78 78) u90 90),Z6739,(R (R (R Z487 u73 73) u78 78) u90 90),(R (R (R Z487 u73 73) u78 78) u90 90)⟩,(R u128 (R u96 Z1645 96) 128),(R u117 Z2786 117),(R (R Z4227 u48 48) u112 112)⟩,⟨⟨(R u47 Z714 47),Z6982,(R u47 Z714 47),(R u47 Z714 47)⟩,Z1924,(R u128 Z3097 128),(R (R Z4650 u48 48) u112 112)⟩,⟨⟨(R u68 Z1008 68),Z7297,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R Z2158 u46 46),Z3530,(R (R (R Z5081 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨Z251,(R (R Z5789 u48 48) u112 112),Z251,Z251⟩,(R u91 (R u89 Z1381 89) 91),Z2692,Z3866⟩,⟨⟨(R u4 Z563 4),Z6800,(R u4 Z563 4),(R u4 Z563 4)⟩,Z1744,(R u117 Z2836 117),(R Z4306 u90 90)⟩,⟨⟨Z742,Z7085,Z742,Z742⟩,Z1967,(R Z3233 u64 64),Z4706⟩,⟨⟨Z1087,Z7414,Z1087,Z1087⟩,Z2246,Z3570,(R (R (R Z5228 u48 48) u93 93) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18355 ok18355)
