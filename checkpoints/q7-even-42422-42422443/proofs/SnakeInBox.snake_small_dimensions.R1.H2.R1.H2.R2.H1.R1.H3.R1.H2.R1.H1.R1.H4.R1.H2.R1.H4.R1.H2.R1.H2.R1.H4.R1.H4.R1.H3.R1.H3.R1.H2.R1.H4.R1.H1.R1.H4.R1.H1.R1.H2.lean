import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s29744 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162439) (lf 90117) (lf 90117)) (node (lf 56628003266595) (lf 125356003328046) (lf 56628003266595) (lf 56628003266595)) (node (lf 5973286981) (lf 9298167937122211463254) (lf 5973286981) (lf 5973286981)) (node (lf 893003) (lf 1153025967741452302) (lf 893003) (lf 893003))) (node (node (lf 1253509) (lf 3187075) (lf 1253509) (lf 1253509)) (node (lf 8707709976289488437388) (lf 139653278580836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966939791) (lf 124809334915092) (lf 14966939791) (lf 14966939791)) (node (lf 1657386792662171728) (lf 140752253534230) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 7674638256168252850316) (lf 1026915281966759980) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93091568025198314593337380) (lf 837765193840148526) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976631447) (lf 124809335062566) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056411) (lf 990895283255083046) (lf 2056411) (lf 2056411))) (node (node (lf 12684894363) (lf 138547391594580) (lf 12684894363) (lf 12684894363)) (node (lf 174830805049390) (lf 8412634134196832010298) (lf 174830805049390) (lf 174830805049390)) (node (lf 53332287299617) (lf 1130525566220091472) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178773) (lf 140752254009424) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1138823) (lf 3490133) (lf 1138823) (lf 1138823)) (node (lf 11342766245) (lf 112162668904506) (lf 11342766245) (lf 11342766245)) (node (lf 1679563) (lf 9298194964217533874272) (lf 1679563) (lf 1679563)) (node (lf 2056431) (lf 720657307998093332) (lf 2056431) (lf 2056431))) (node (node (lf 10403029131) (lf 98965106622469) (lf 10403029131) (lf 10403029131)) (node (lf 105015105904807) (lf 9297969755648862617644) (lf 105015105904807) (lf 105015105904807)) (node (lf 12396644407632368042000) (lf 140754333909014) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 974965) (lf 1153012774809681952) (lf 974965) (lf 974965))) (node (node (lf 46732801155093) (lf 918833288956182580) (lf 46732801155093) (lf 46732801155093)) (node (lf 12752142502) (lf 9298194936729743179822) (lf 12752142502) (lf 12752142502)) (node (lf 12691792317210304249880) (lf 140754334122032) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 69826975227967) (lf 1153030368069730352) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 14832607381) (lf 1135026961791287386) (lf 14832607381) (lf 14832607381)) (node (lf 17248526513) (lf 8412697184591615311930) (lf 17248526513) (lf 17248526513)) (node (lf 141302345474209) (lf 7674485122781442850828) (lf 141302345474209) (lf 141302345474209)) (lf 3178785))) (node (node (node (lf 1155205) (lf 3162463) (lf 1155205) (lf 1155205)) (node (lf 11611234443) (lf 131955086458956) (lf 11611234443) (lf 11611234443)) (node (lf 12249124497688531337228) (lf 846753702403866636) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315693613) (lf 1153024868632461332) (lf 7315693613) (lf 7315693613))) (node (node (lf 11611021453) (lf 14630838362) (lf 11611021453) (lf 11611021453)) (node (lf 97318524526737) (lf 1008900880974118956) (lf 97318524526737) (lf 97318524526737)) (node (lf 5839167571) (lf 124805307629600) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 1153030366995988512) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 1026922978548154426) (lf 1253401) (lf 1253401)) (node (lf 103916399648923) (lf 8486421107193269551156) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245066907) (lf 1130517868296405052) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249050849) (lf 140751984590904) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319057) (lf 1144039658604183652) (lf 1319057) (lf 1319057)) (node (lf 14161600707) (lf 8412697194487219961932) (lf 14161600707) (lf 14161600707)) (node (lf 13134604257418382426148) (lf 8191093036038052151308) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3457325))) (node (node (node (lf 335879) (lf 3391851) (lf 335879) (lf 335879)) (node (lf 97318390292621) (lf 138552827412566) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960629901) (lf 1022425976594284558) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584211047) (lf 8191102048734865047574) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731789) (lf 17046741118) (lf 2214731789) (lf 2214731789)) (node (lf 12550840499) (lf 9298167914032467279916) (lf 12550840499) (lf 12550840499)) (node (lf 12544308434414017740820) (lf 124805576065060) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443547829) (lf 7010609514903689986084) (lf 16443547829) (lf 16443547829))) (node (node (lf 14563942553) (lf 1035940073541779532) (lf 14563942553) (lf 14563942553)) (node (lf 12685107381) (lf 8412724202890844700724) (lf 12685107381) (lf 12685107381)) (node (lf 1826911) (lf 138003474792510) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 1153043563014766652) (lf 3227913) (lf 3227913))) (node (node (lf 88255274378863047984037892) (lf 11543412780) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027664485213765386246) (lf 1035945568885194836) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16175128805) (lf 140752253452300) (lf 16175128805) (lf 16175128805)) (lf 3359035)))) (node (node (node (node (lf 286727) (lf 3293511) (lf 286727) (lf 286727)) (node (lf 11745419427) (lf 139649654702126) (lf 11745419427) (lf 11745419427)) (node (lf 14564270279) (lf 9298194958719975735382) (lf 14564270279) (lf 14564270279)) (node (lf 909387) (lf 1153035863346249742) (lf 909387) (lf 909387))) (node (node (lf 1384593) (lf 3416479) (lf 1384593) (lf 1384593)) (node (lf 26941189316623) (lf 138554572243056) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071978771065159878) (lf 140754333892628) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1657386792661942320) (lf 120956614279194) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1812127763) (lf 1080958477495304236) (lf 1812127763) (lf 1812127763)) (node (lf 99517816152213) (lf 8043699246124900122670) (lf 99517816152213) (lf 99517816152213)) (node (lf 999917878962176150) (lf 140754334040102) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 14020088513050675347516) (lf 1153030367398641702) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14832328853) (lf 139647037456468) (lf 14832328853) (lf 14832328853)) (node (lf 1564847) (lf 981886979388637242) (lf 1564847) (lf 1564847)) (node (lf 1585320401054597152) (lf 138003475005528) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293461) (lf 1153043564893814872) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1204363) (lf 3178841) (lf 1204363) (lf 1204363)) (node (lf 1384613) (lf 123157785346106) (lf 1384613) (lf 1384613)) (node (lf 1663171) (lf 9298194966416557129828) (lf 1663171) (lf 1663171)) (node (lf 1859755) (lf 7231862348601457147924) (lf 1859755) (lf 1859755))) (node (node (lf 11476787339) (lf 11678031918) (lf 11476787339) (lf 11476787339)) (node (lf 131404458745999) (lf 7896044227642150830124) (lf 131404458745999) (lf 131404458745999)) (node (lf 15101206733) (lf 1022420479841370138) (lf 15101206733) (lf 15101206733)) (node (lf 974931) (lf 1153018272367902752) (lf 974931) (lf 974931))) (node (node (lf 10182981059645284720644) (lf 981883683739484212) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 104465551376534) (lf 9372080992216517935150) (lf 104465551376534) (lf 104465551376534)) (node (lf 15101272265) (lf 124808529051704) (lf 15101272265) (lf 15101272265)) (node (lf 14093884496544902398014) (lf 1153040263674527792) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 990895282853200020) (lf 1026943867054456839) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 140750240579760) (lf 8855446063959214129210) (lf 140750240579760) (lf 140750240579760)) (node (lf 9445746397715736690848) (lf 1153002877862707212) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3326241))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 12550758563) (lf 14630469716) (lf 12550758563) (lf 12550758563)) (node (lf 121509793849541) (lf 1022431474018287628) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177957) (lf 1153035863748902932) (lf 16175177957) (lf 16175177957))) (node (node (lf 1171471) (lf 15033491552) (lf 1171471) (lf 1171471)) (node (lf 16174686383) (lf 1144008871808499756) (lf 16174686383) (lf 16174686383)) (node (lf 6107586579) (lf 1022424878290599968) (lf 6107586579) (lf 6107586579)) (node (lf 2007157) (lf 990910676015448096) (lf 2007157) (lf 2007157))) (node (node (lf 5972893719) (lf 1144016568389681157) (lf 5972893719) (lf 5972893719)) (node (lf 9224227824150619963546) (lf 1026919677798547508) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029609626) (lf 120958896332860) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248952545) (lf 990899682778054716) (lf 17248952545) (lf 17248952545))) (node (node (lf 15100813457) (lf 1144040758115811430) (lf 15100813457) (lf 15100813457)) (node (lf 55531042086981) (lf 8412724216084984234060) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547845) (lf 8191147079233580695564) (lf 16443547845) (lf 16443547845)) (lf 3457327))) (node (node (node (lf 335889) (lf 3375473) (lf 335889) (lf 335889)) (node (lf 97318390243469) (lf 126458467762266) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 1022405086275698708) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927727) (lf 120956345843734) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436088337) (lf 810742499852582956) (lf 5436088337) (lf 5436088337)) (node (lf 1466531) (lf 9371972904725949218860) (lf 1466531) (lf 1466531)) (node (lf 52232775720983) (lf 1130511269615927332) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105589) (lf 1153024869706203172) (lf 2105589) (lf 2105589))) (node (node (lf 50031738707979) (lf 1144026464464650316) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685058221) (lf 9371954894725486215220) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451415) (lf 1022435875822960708) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178765) (lf 1153035866567475262) (lf 3178765) (lf 3178765))) (node (node (lf 99517413499043) (lf 125355869110316) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027736550504384708614) (lf 1080987063388209236) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175128777) (lf 1153006176531857422) (lf 16175128777) (lf 16175128777)) (lf 3506491)))) (node (node (node (node (lf 548875) (lf 3490125) (lf 548875) (lf 548875)) (node (lf 8486285992611741450374) (lf 117659824472116) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646789) (lf 8855446081551400173658) (lf 1646789) (lf 1646789)) (node (lf 614443) (lf 140752253468686) (lf 614443) (lf 614443))) (node (node (lf 1646761) (lf 3539325) (lf 1646761) (lf 1646761)) (node (lf 91277957943849737030778894) (lf 8486285994806401679404) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1071978771065127054) (lf 846759199962005526) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16175177937) (lf 1153035864151556122) (lf 16175177937) (lf 16175177937))) (node (node (lf 12013707411) (lf 810743599364210734) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675319574692) (lf 9298077843139431333934) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1777753) (lf 1022424879364341808) (lf 1777753) (lf 1777753)) (node (lf 1711436585663037500) (lf 140752253665318) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10805747853) (lf 1135024762902249558) (lf 10805747853) (lf 10805747853)) (node (lf 17114325167) (lf 1135009369000935482) (lf 17114325167) (lf 17114325167)) (node (lf 123710025179345) (lf 138003609256030) (lf 123710025179345) (lf 123710025179345)) (lf 3227927))) (node (node (node (lf 1597587) (lf 3293529) (lf 1597587) (lf 1597587)) (node (lf 3959791659) (lf 138550948364346) (lf 3959791659) (lf 3959791659)) (node (lf 14698504331) (lf 9372081021903331885156) (lf 14698504331) (lf 14698504331)) (node (lf 9224444023323630321834) (lf 1153011674492731412) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1155085) (lf 12483354682) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 9297996777246626889772) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16175079633) (lf 1022435873004388378) (lf 16175079633) (lf 16175079633)) (node (lf 111830139851395718072385586) (lf 7969840204539308245024) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 810731505810817156) (lf 1026919680013271092) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 171527639466008) (lf 8043618184630142189620) (lf 171527639466008) (lf 171527639466008)) (node (lf 52232909905995) (lf 138003608223800) (lf 52232909905995) (lf 52232909905995)) (node (lf 1153061709118554334) (lf 855787287454646328) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 158331889188880) (lf 1135030260326170720) (lf 158331889188880) (lf 158331889188880)) (node (lf 140750106263712) (lf 9298185936127558189114) (lf 140750106263712) (lf 140750106263712)) (node (lf 811075) (lf 1153006176397639692) (lf 811075) (lf 811075)) (lf 3260709))) (node (node (node (lf 581639) (lf 3424613) (lf 581639) (lf 581639)) (node (lf 33538124898317) (lf 16107044948) (lf 33538124898317) (lf 33538124898317)) (node (lf 130306155323589) (lf 1022439170599796748) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484325) (lf 6125039690877872898070) (lf 16980484325) (lf 16980484325))) (node (node (lf 11745239183) (lf 15436144742) (lf 11745239183) (lf 11745239183)) (node (lf 132503030833297) (lf 8855401020266358947884) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569923) (lf 1022435873407041568) (lf 14698569923) (lf 14698569923)) (node (lf 7852564565) (lf 1153043561135718432) (lf 7852564565) (lf 7852564565))) (node (node (lf 3825475609) (lf 963882479369502796) (lf 3825475609) (lf 3825475609)) (node (lf 33539064504365) (lf 1144013269855010868) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101305051) (lf 140750105632828) (lf 15101305051) (lf 15101305051)) (node (lf 3162371) (lf 990906279847919676) (lf 3162371) (lf 3162371))) (node (node (lf 12013838499) (lf 1144046255808168048) (lf 12013838499) (lf 12013838499)) (node (lf 97926681115943860034904068) (lf 8855464088253328293964) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1892455) (lf 8191201122429109239820) (lf 1892455) (lf 1892455)) (lf 3309873))) (node (node (node (lf 598057) (lf 3482023) (lf 598057) (lf 598057)) (node (lf 103915460010125) (lf 125359358771296) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027415695) (lf 846758100450377748) (lf 14027415695) (lf 14027415695)) (node (lf 16175194287) (lf 1153024868766679062) (lf 16175194287) (lf 16175194287))) (node (node (lf 11879456911) (lf 918828887084204039) (lf 11879456911) (lf 11879456911)) (node (lf 1482805) (lf 9372080991117006307372) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 124809335046180) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17181868248) (lf 1153029267752779812) (lf 17181868248) (lf 17181868248))) (node (node (lf 14698111123) (lf 123151745449991) (lf 14698111123) (lf 14698111123)) (node (lf 16980091053) (lf 9371972909123995729972) (lf 16980091053) (lf 16980091053)) (node (lf 17114603743) (lf 140754334285892) (lf 17114603743) (lf 17114603743)) (node (lf 3293453) (lf 1153043563148984382) (lf 3293453) (lf 3293453))) (node (node (lf 125905692598437) (lf 139649520484396) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023044291) (lf 1144039658134208596) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175112361) (lf 1153011674090078222) (lf 16175112361) (lf 16175112361)) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3260753) (lf 1138821) (lf 1138821)) (node (lf 3825541159) (lf 126455917625396) (lf 3825541159) (lf 3825541159)) (node (lf 1663051) (lf 9372081016405773746266) (lf 1663051) (lf 1663051)) (node (lf 2056429) (lf 8191029990041315360788) (lf 2056429) (lf 2056429))) (node (node (lf 1812045835) (lf 3441023) (lf 1812045835) (lf 1812045835)) (node (lf 97318524477583) (lf 810742496564248620) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192781) (lf 1130517865746268182) (lf 62128917192781) (lf 62128917192781)) (node (lf 17248952497) (lf 738678303577374752) (lf 17248952497) (lf 17248952497))) (node (node (lf 14161207443) (lf 1026916381478387758) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675319459988) (lf 9298140893534214635566) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 53332287332377) (lf 1130525564072607792) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445872513900345000124) (lf 1153024870511509552) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14832377997) (lf 1035947769988956250) (lf 14832377997) (lf 14832377997)) (node (lf 12819243169) (lf 8855401027962940342330) (lf 12819243169) (lf 12819243169)) (node (lf 141302345474265) (lf 140752723886174) (lf 141302345474265) (lf 141302345474265)) (lf 3162395))) (node (node (node (lf 106501) (lf 3440987) (lf 106501) (lf 106501)) (node (lf 3959775243) (lf 119860458373196) (lf 3959775243) (lf 3959775243)) (node (lf 12249124497688531386436) (lf 1022405085738827788) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584194637) (lf 120956211626004) (lf 7584194637) (lf 7584194637))) (node (node (lf 95117487743115) (lf 1106004) (lf 95117487743115) (lf 95117487743115)) (node (lf 62125695672337) (lf 8265060173910305767468) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353737) (lf 140752723329050) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007219) (lf 990896382364074016) (lf 2007219) (lf 2007219))) (node (node (lf 1252047977019793414) (lf 1144013270325116980) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 94905178124558541550665770) (lf 9297996781644673400884) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696389844702937114) (lf 1022424880169648188) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17249067249) (lf 140750642249784) (lf 17249067249) (lf 17249067249))) (node (node (lf 1297089471455625232) (lf 1144037459110920199) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 97322144410151951708749891) (lf 9372080998813587701818) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1859779) (lf 990879888347234316) (lf 1859779) (lf 1859779)) (lf 3309863))) (node (node (node (lf 1630343) (lf 3408231) (lf 1630343) (lf 1630343)) (node (lf 33538124849165) (lf 123159664394326) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323533) (lf 1022408384407977998) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484269) (lf 1153009475603660822) (lf 16980484269) (lf 16980484269))) (node (node (lf 1140973581) (lf 16912523388) (lf 1140973581) (lf 1140973581)) (node (lf 1466419) (lf 9298140892434703007788) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 1130525562998865952) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007269) (lf 855774093315080228) (lf 2007269) (lf 2007269))) (node (node (lf 10805780631) (lf 1008918473160097799) (lf 10805780631) (lf 10805780631)) (node (lf 12685107381) (lf 8265123228703135580212) (lf 12685107381) (lf 12685107381)) (node (lf 15101305037) (lf 1130517868430622782) (lf 15101305037) (lf 15101305037)) (node (lf 3514795) (lf 8191327249606954909756) (lf 3514795) (lf 3514795))) (node (node (lf 8338730055520019054755) (lf 95669054717996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026930679425286276) (lf 9371981929517390020684) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563297027211302) (lf 1153035863212032012) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211577))) (node (node (node (lf 1253511) (lf 3424627) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488486564) (lf 139653010145376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040845521) (lf 1130511268542185492) (lf 16040845521) (lf 16040845521)) (node (lf 17114718383) (lf 1153030366324899862) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940557) (lf 981879285692973100) (lf 14026940557) (lf 14026940557)) (node (lf 33538930286613) (lf 8412526041208705155118) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748119) (lf 846767996055027750) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007707) (lf 999920074561929252) (lf 1007707) (lf 1007707))) (node (node (lf 120409073868939) (lf 126452763508820) (lf 120409073868939) (lf 120409073868939)) (node (lf 16980091053) (lf 9372080995515052818484) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 1130522267685158992) (lf 1843297) (lf 1843297)) (node (lf 3244303) (lf 140752253911108) (lf 3244303) (lf 3244303))) (node (node (lf 8412526037914533249156) (lf 11677630510) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4899528773) (lf 1144052852273938516) (lf 4899528773) (lf 4899528773)) (node (lf 1974441) (lf 140747018272782) (lf 1974441) (lf 1974441)) (lf 3227973))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 155653) (lf 155653)) (node (lf 10847144904496058220550) (lf 126455514972206) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973352521) (lf 9371954913417183887446) (lf 5973352521) (lf 5973352521)) (node (lf 892971) (lf 1153029266276384782) (lf 892971) (lf 892971))) (node (node (lf 1384581) (lf 3219847) (lf 1384581) (lf 1384581)) (node (lf 1433647) (lf 131956831289446) (lf 1433647) (lf 1433647)) (node (lf 14966907023) (lf 1022439171136667668) (lf 14966907023) (lf 14966907023)) (node (lf 1657386792662171696) (lf 1153009475872096282) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1204243) (lf 1026915282100977708) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 8855274920576303972398) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 1022439172344627238) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056379) (lf 1153024869840420902) (lf 2056379) (lf 2056379))) (node (node (lf 14832378011) (lf 138547525812308) (lf 14832378011) (lf 14832378011)) (node (lf 1564859) (lf 8855355991966666555450) (lf 1564859) (lf 1564859)) (node (lf 1585320401457315920) (lf 140752723771472) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195157) (lf 1153043564356943952) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204359) (lf 3408215) (lf 1204359) (lf 1204359)) (node (lf 11879653543) (lf 12482936890) (lf 11879653543) (lf 11879653543)) (node (lf 13758980291) (lf 9371981940512506298464) (lf 13758980291) (lf 13758980291)) (node (lf 1958091) (lf 6936696429023057936404) (lf 1958091) (lf 1958091))) (node (node (lf 11476770955) (lf 139646903238663) (lf 11476770955) (lf 11476770955)) (node (lf 96218744414351) (lf 9371756731943835041836) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396716465226405969936) (lf 1022405086678351898) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 958547) (lf 7674638256163890004000) (lf 958547) (lf 958547))) (node (node (lf 10182836929063844724740) (lf 98964972666932) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12752142486) (lf 9371981913024715604014) (lf 12752142486) (lf 12752142486)) (node (lf 15101272279) (lf 103360737280056) (lf 15101272279) (lf 15101272279)) (node (lf 69826975096895) (lf 990906279042613296) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14832607373) (lf 1135026961925505114) (lf 14832607373) (lf 14832607373)) (node (lf 17248526497) (lf 8855419042361449857082) (lf 17248526497) (lf 17248526497)) (node (lf 123709622460577) (lf 1152999579327774732) (lf 123709622460577) (lf 123709622460577)) (lf 3211553))) (node (node (node (lf 1220741) (lf 3318163) (lf 1220741) (lf 1220741)) (node (lf 11745452195) (lf 138552156323916) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082885) (lf 1022420478901846028) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389501005) (lf 1153025968144105492) (lf 8389501005) (lf 8389501005))) (node (node (lf 13758505101) (lf 15033171973) (lf 13758505101) (lf 13758505101)) (node (lf 132503030849709) (lf 1035922479140995116) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107603027) (lf 846764697520144416) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 7969930276531855818784) (lf 1859763) (lf 1859763))) (node (node (lf 1677910037) (lf 1026922978682372154) (lf 1677910037) (lf 1677910037)) (node (lf 105015911211163) (lf 9298077846437966217268) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245001371) (lf 972880880249536572) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105597) (lf 122060555403320) (lf 2105597) (lf 2105597))) (node (node (lf 15100813457) (lf 1144039658738401380) (lf 15100813457) (lf 15100813457)) (node (lf 8338874188302428700867) (lf 8486484170782192386124) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 1153011673955860492) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522861))) (node (node (node (lf 598023) (lf 3441003) (lf 598023) (lf 598023)) (node (lf 95119232770189) (lf 139652339056726) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 1022431474152505358) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523751535) (lf 1153012774138593302) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288473613) (lf 17046683655) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 9371954890327439704108) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 846766896543399972) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 7231970443788607258660) (lf 8523800679) (lf 8523800679))) (node (node (lf 972865490711134356) (lf 1080976069681348684) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12685107373) (lf 8486511179185817124916) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034775) (lf 1130525565012131902) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260681) (lf 1153029269497610302) (lf 3260681) (lf 3260681))) (node (node (lf 88255274414891845003001860) (lf 117659287601196) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736542807803314182) (lf 1080983764853276756) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892581) (lf 1153002877996924942) (lf 1892581) (lf 1892581)) (lf 3391803)))) (node (node (node (node (lf 548871) (lf 3342663) (lf 548871) (lf 548871)) (node (lf 127005338427555) (lf 102266661453876) (lf 127005338427555) (lf 127005338427555)) (node (lf 1646791) (lf 9298239994716249522262) (lf 1646791) (lf 1646791)) (node (lf 909355) (lf 990910674807488526) (lf 909355) (lf 909355))) (node (node (lf 1646737) (lf 3441021) (lf 1646737) (lf 1646737)) (node (lf 34637770711055) (lf 139654083887216) (lf 34637770711055) (lf 34637770711055)) (node (lf 999913480043151502) (lf 1022405086409916438) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1657386792527724592) (lf 140747823579162) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 3422773267) (lf 1135001673023848492) (lf 3422773267) (lf 3422773267)) (node (lf 103915996881045) (lf 8265060175009817395246) (lf 103915996881045) (lf 103915996881045)) (node (lf 972895731106496662) (lf 124806381371440) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1711436586065756220) (lf 990906278371524646) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12684845197) (lf 981902375437156438) (lf 12684845197) (lf 12684845197)) (node (lf 2089151) (lf 1008908577555513402) (lf 2089151) (lf 2089151)) (node (lf 123710025212121) (lf 1022439175700070488) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326229) (lf 140752388325470) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335435) (lf 3211609) (lf 1335435) (lf 1335435)) (node (lf 1450153) (lf 125356808634426) (lf 1450153) (lf 1450153)) (node (lf 1794251) (lf 9371981942711529554020) (lf 1794251) (lf 1794251)) (node (lf 2056395) (lf 7674584206371291693076) (lf 2056395) (lf 2056395))) (node (node (lf 13624270987) (lf 11678048302) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651750) (lf 8043618180232095678508) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948557) (lf 1022424877887946778) (lf 16174948557) (lf 16174948557)) (node (lf 974899) (lf 846764694902865952) (lf 974899) (lf 974899))) (node (node (lf 10268876947) (lf 1008905281503756340) (lf 10268876947) (lf 10268876947)) (node (lf 1405154423310975000) (lf 7527109350565335220276) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 15101272217) (lf 138002668585016) (lf 15101272217) (lf 15101272217)) (node (lf 14093884496544365527102) (lf 999920075367235632) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 990895282853200012) (lf 1026943869403299936) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 140750240579744) (lf 9298167921729048674362) (lf 140750240579744) (lf 140750240579744)) (node (lf 9445746396616225063072) (lf 7010438364923710062604) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3178789))) (node (node (node (lf 122887) (lf 3514795) (lf 122887) (lf 122887)) (node (lf 12550758539) (lf 15033172052) (lf 12550758539) (lf 12550758539)) (node (lf 112713566560397) (lf 1130517865075179532) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980517101) (lf 999920073488187412) (lf 16980517101) (lf 16980517101))) (node (node (lf 1215980696489771014) (lf 15301910628) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 11879686313) (lf 8043744281021662281772) (lf 11879686313) (lf 11879686313)) (node (lf 14698602707) (lf 1022425977802244128) (lf 14698602707) (lf 14698602707)) (node (lf 8389566565) (lf 1153040262600785952) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214797333) (lf 1144016568389681159) (lf 2214797333) (lf 2214797333)) (node (lf 9224218816401005428890) (lf 1035926877187506228) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224362949183415074970) (lf 124809335242812) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105585) (lf 1153029269363392572) (lf 2105585) (lf 2105585))) (node (node (lf 2617548835) (lf 1135039056419192944) (lf 2617548835) (lf 2617548835)) (node (lf 97926090784102505085681668) (lf 8486511192379956658252) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547813) (lf 1153018271025725452) (lf 16443547813) (lf 16443547813)) (lf 3211569))) (node (node (node (lf 598033) (lf 3408241) (lf 598033) (lf 598033)) (node (lf 130304007577765) (lf 131956025983066) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 1022407285298987028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735087) (lf 999881586957025302) (lf 8523735087) (lf 8523735087))) (node (node (lf 5436219409) (lf 810742494416699399) (lf 5436219409) (lf 5436219409)) (node (lf 1466515) (lf 9298194935630231552044) (lf 1466515) (lf 1466515)) (node (lf 65426915254343) (lf 936838889090973732) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248985305) (lf 1153025969217847332) (lf 17248985305) (lf 17248985305))) (node (node (lf 1270046982567772170) (lf 1144026464598868044) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1548469) (lf 8486529193584326639668) (lf 1548469) (lf 1548469)) (node (lf 1576329145255452758) (lf 124809335308356) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3195149) (lf 990910678028714046) (lf 3195149) (lf 3195149))) (node (node (lf 125905692565667) (lf 126455380754476) (lf 125905692565667) (lf 125905692565667)) (node (lf 14430052551) (lf 1135030259721961556) (lf 14430052551) (lf 14430052551)) (node (lf 1892553) (lf 6493974567954688507918) (lf 1892553) (lf 1892553)) (lf 3522875)))) (node (node (node (node (lf 286739) (lf 3178833) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 119858847760436) (lf 1384489) (lf 1384489)) (node (lf 14564335817) (lf 9298167939321234718810) (lf 14564335817) (lf 14564335817)) (node (lf 109412288176133264657432618) (lf 1153043559927758862) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7379454317793767374980) (lf 3359103) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524510375) (lf 9297942734051098345516) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071978770662473870) (lf 1130507970141470742) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175177905) (lf 1153040262198132762) (lf 16175177905) (lf 16175177905))) (node (node (lf 14161191059) (lf 837765197128482862) (lf 14161191059) (lf 14161191059)) (node (lf 1098981675319574676) (lf 1080959575597416494) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53332287348821) (lf 1022431476434206768) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304224522429) (lf 140749299974192) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12684894357) (lf 1008926172224684122) (lf 12684894357) (lf 12684894357)) (node (lf 12819341489) (lf 1144016568389894202) (lf 12819341489) (lf 12819341489)) (node (lf 141302345490649) (lf 17181671523) (lf 141302345490649) (lf 141302345490649)) (lf 3277079))) (node (node (node (lf 1597603) (lf 3342681) (lf 1597603) (lf 1597603)) (node (lf 3959808043) (lf 139650460008506) (lf 3959808043) (lf 3959808043)) (node (lf 1679437) (lf 9298240003512342544486) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1153012774004375572) (lf 1941613) (lf 1941613))) (node (node (lf 9887652990688889487364) (lf 13691297868) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1450033) (lf 9371783753541599313964) (lf 1450033) (lf 1450033)) (node (lf 15101206673) (lf 1130522264061280282) (lf 15101206673) (lf 15101206673)) (node (lf 2056437) (lf 990895282852429856) (lf 2056437) (lf 2056437))) (node (node (lf 1237015) (lf 1026919680147488820) (lf 1237015) (lf 1237015)) (node (lf 1405154423310975000) (lf 8264979113515059462196) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 52232909905947) (lf 17181728824) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153061709118554302) (lf 120958896013368) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1297089471455625232) (lf 1135030259721961479) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1597507) (lf 9371972912422530613306) (lf 1597507) (lf 1597507)) (node (lf 811043) (lf 6051252709085342334988) (lf 811043) (lf 811043)) (lf 3309861))) (node (node (node (lf 1171591) (lf 3457381) (lf 1171591) (lf 1171591)) (node (lf 33538393350181) (lf 16912449620) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724033677) (lf 1130525561656688652) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 720658407509721110) (lf 15906676941) (lf 15906676941))) (node (node (lf 11745222795) (lf 16107217008) (lf 11745222795) (lf 11745222795)) (node (lf 16174686377) (lf 9371909854331165917228) (lf 16174686377) (lf 16174686377)) (node (lf 14698569875) (lf 1130522264463933472) (lf 14698569875) (lf 14698569875)) (node (lf 7852564533) (lf 1153012775078117412) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972959257) (lf 981896877879017548) (lf 5972959257) (lf 5972959257)) (node (lf 68723570860085) (lf 8043744285419708792884) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053766861) (lf 140752723607612) (lf 139103053766861) (lf 139103053766861)) (node (lf 3195139) (lf 8191291220809935880252) (lf 3195139) (lf 3195139))) (node (node (lf 11476983971) (lf 1144052852743716988) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 9298185946023162839116) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400242012121219142) (lf 1153024868095590412) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424565))) (node (node (node (lf 79791760605869320014184452) (lf 3506545) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130303739076749) (lf 126458870415456) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966988999) (lf 1022420479438716948) (lf 14966988999) (lf 14966988999)) (node (lf 1958119) (lf 1153025968278323222) (lf 1958119) (lf 1958119))) (node (node (lf 14026940559) (lf 94566926155820) (lf 14026940559) (lf 14026940559)) (node (lf 33538930286643) (lf 7527082325669036064814) (lf 33538930286643) (lf 33538930286643)) (node (lf 103367511432038939215151126) (lf 1022439172210409508) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 990906278237306916) (lf 2056315) (lf 2056315))) (node (node (lf 12550627467) (lf 123154362794068) (lf 12550627467) (lf 12550627467)) (node (lf 2072765) (lf 9371981916323250487348) (lf 2072765) (lf 2072765)) (node (lf 14967070935) (lf 1022435875957178438) (lf 14967070935) (lf 14967070935)) (node (lf 3326221) (lf 990906280384790596) (lf 3326221) (lf 3326221))) (node (node (lf 125906229502117) (lf 98967723868206) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503909063) (lf 1144040757645852756) (lf 15503909063) (lf 15503909063)) (node (lf 1876169) (lf 1153012773601722382) (lf 1876169) (lf 1876169)) (lf 3490115)))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 1204357) (lf 1204357)) (node (lf 3288670245) (lf 131953475846196) (lf 3288670245) (lf 3288670245)) (node (lf 6107537483) (lf 8486529217773582450784) (lf 6107537483) (lf 6107537483)) (node (lf 1941707) (lf 1153003977911222292) (lf 1941707) (lf 1941707))) (node (node (lf 1812062219) (lf 3473791) (lf 1812062219) (lf 1812062219)) (node (lf 131403519221927) (lf 8264952087519248678956) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843418129) (lf 1022435872735952918) (lf 62127843418129) (lf 62127843418129)) (node (lf 16174948529) (lf 6936714450018637217824) (lf 16174948529) (lf 16174948529))) (node (node (lf 7748434236364146507923) (lf 1080959577006932014) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819259543) (lf 8855446057362144362542) (lf 12819259543) (lf 12819259543)) (node (lf 103971162662587912732344344) (lf 140749300326448) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9445872513899808129212) (lf 1153025970023153712) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14832607393) (lf 1035947770123173978) (lf 14832607393) (lf 14832607393)) (node (lf 17248542897) (lf 9298122885732774887482) (lf 17248542897) (lf 17248542897)) (node (lf 123709890961569) (lf 140754334498910) (lf 123709890961569) (lf 123709890961569)) (lf 3195163))) (node (node (node (lf 172037) (lf 3473755) (lf 172037) (lf 172037)) (node (lf 11745468587) (lf 123158993305676) (lf 11745468587) (lf 11745468587)) (node (lf 12248998395249496195084) (lf 1022407284762116108) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7584194605) (lf 140747420925972) (lf 7584194605) (lf 7584194605))) (node (node (lf 11610988683) (lf 14362386518) (lf 11610988683) (lf 11610988683)) (node (lf 11215841098488869093392) (lf 8855355984270085161004) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132506252353681) (lf 140754333941786) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056419) (lf 7674728328156437577760) (lf 2056419) (lf 2056419))) (node (node (lf 14429659287) (lf 918836587491065914) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550600218) (lf 9371783757939645825076) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696388194831515674) (lf 891816086956720188) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2105599) (lf 120960238354488) (lf 2105599) (lf 2105599))) (node (node (lf 1297089471455625232) (lf 1080989263820882020) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13356277955) (lf 1008918473160163404) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 1153009474932572172) (lf 1859747) (lf 1859747)) (lf 3326247))) (node (node (node (lf 57349) (lf 3424615) (lf 57349) (lf 57349)) (node (lf 90673421238059478307651620) (lf 125358687682646) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306960629957) (lf 1022413881966198798) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906480301) (lf 8191093041535610290198) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731791) (lf 16912449543) (lf 2214731791) (lf 2214731791)) (node (lf 3959857203) (lf 9371927868729675431980) (lf 3959857203) (lf 3959857203)) (node (lf 64327403610133) (lf 140752723378208) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007221) (lf 972867685371543588) (lf 2007221) (lf 2007221))) (node (node (lf 14563877015) (lf 1008918475777507404) (lf 14563877015) (lf 14563877015)) (node (lf 12685107373) (lf 8855419039062914973748) (lf 12685107373) (lf 12685107373)) (node (lf 16980386013) (lf 1022435875420307518) (lf 16980386013) (lf 16980386013)) (node (lf 3383707) (lf 1153040264479834172) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 98967589650476) (lf 1351717) (lf 1351717)) (node (lf 1026932878448541828) (lf 9298239989218691383372) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911015) (lf 990910674673270796) (lf 16040911015) (lf 16040911015)) (lf 3227961))) (node (node (node (lf 1384583) (lf 3473779) (lf 1384583) (lf 1384583)) (node (lf 8707655931444491223180) (lf 126459138850916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966988943) (lf 1022431474555158548) (lf 14966988943) (lf 14966988943)) (node (lf 1958063) (lf 8191291199919214952470) (lf 1958063) (lf 1958063))) (node (node (lf 11879587985) (lf 981879285827190828) (lf 11879587985) (lf 11879587985)) (node (lf 31339638464533) (lf 8486313017503677579310) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881991) (lf 1022424878693253158) (lf 122610110881991) (lf 122610110881991)) (node (lf 1007675) (lf 140752253648932) (lf 1007675) (lf 1007675))) (node (node (lf 981886983751221386) (lf 126452897726548) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564735) (lf 918836584202731578) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 124809335406672) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260687) (lf 990910679236673616) (lf 3260687) (lf 3260687))) (node (node (lf 8412526040113556504708) (lf 117659421818926) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416071) (lf 8412697199984778100822) (lf 5436416071) (lf 5436416071)) (node (lf 1080990369708572840) (lf 990895281644470286) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3260741))))) (node (node (node (node (node (lf 90119) (lf 3227975) (lf 90119) (lf 90119)) (node (lf 11745435815) (lf 131953073193006) (lf 11745435815) (lf 11745435815)) (node (lf 13490512069) (lf 9298185951520720978006) (lf 13490512069) (lf 13490512069)) (node (lf 909411) (lf 1153030365788028942) (lf 909411) (lf 909411))) (node (node (lf 1646725) (lf 3375485) (lf 1646725) (lf 1646725)) (node (lf 26941189349391) (lf 138553901154406) (lf 26941189349391) (lf 26941189349391)) (node (lf 16040648847) (lf 1130525562193559572) (lf 16040648847) (lf 16040648847)) (node (lf 13577312605488510795824) (lf 1153011674895384602) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1543675923) (lf 1035922481221517356) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025196665124454420) (lf 9297996778346138517550) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976533143) (lf 140748629237798) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072701) (lf 1153025969352065062) (lf 2072701) (lf 2072701))) (node (node (lf 10403094669) (lf 139646903238740) (lf 10403094669) (lf 10403094669)) (node (lf 12819325103) (lf 9298077849736501100602) (lf 12819325103) (lf 12819325103)) (node (lf 12986944728738332016672) (lf 140754334384208) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3227925) (lf 999920078051590232) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 1384615) (lf 117660227125306) (lf 1384615) (lf 1384615)) (node (lf 14698520779) (lf 9372026976508780085344) (lf 14698520779) (lf 14698520779)) (node (lf 1958059) (lf 1153009475469443092) (lf 1958059) (lf 1958059))) (node (node (lf 13624254603) (lf 11543814188) (lf 13624254603) (lf 13624254603)) (node (lf 105015105904783) (lf 7527109346167288709164) (lf 105015105904783) (lf 105015105904783)) (node (lf 12396716473473078722576) (lf 1022413882771505178) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 958515) (lf 7969786161343779700768) (lf 958515) (lf 958515))) (node (node (lf 10182981044251920580612) (lf 98961684070407) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11946737814) (lf 9298239972726016966702) (lf 11946737814) (lf 11946737814)) (node (lf 14564384969) (lf 124807186710584) (lf 14564384969) (lf 14564384969)) (node (lf 14093884496544902529118) (lf 1153035865627951152) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 846764701211852940) (lf 1144034161046044762) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 17248428193) (lf 9298140900131284402234) (lf 17248428193) (lf 17248428193)) (node (lf 9445746397716005191840) (lf 6051198665889813790732) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3244321))) (node (node (node (lf 1351813) (lf 3375457) (lf 1351813) (lf 1351813)) (node (lf 12550791339) (lf 139651667968076) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301387) (lf 1022424876948422668) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389500973) (lf 1153029266679037972) (lf 8389500973) (lf 8389500973))) (node (node (lf 13758734477) (lf 15033475168) (lf 13758734477) (lf 13758734477)) (node (lf 11879702697) (lf 1080958476085788716) (lf 11879702697) (lf 11879702697)) (node (lf 6107619411) (lf 1022420480244023328) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 990906277968871456) (lf 1728691) (lf 1728691))) (node (node (lf 2214797335) (lf 1080966174076698682) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150620029098) (lf 9371864822732938641460) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675210) (lf 1022435875286089788) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050865) (lf 17181671480) (lf 17249050865) (lf 17249050865))) (node (node (lf 1843361) (lf 1135033558861054054) (lf 1843361) (lf 1843361)) (node (lf 1613893) (lf 8855419052257054507084) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1153012773467504652) (lf 15906676933) (lf 15906676933)) (lf 3359023))) (node (node (node (lf 335877) (lf 3457387) (lf 335877) (lf 335877)) (node (lf 103915460059277) (lf 123159932829786) (lf 103915460059277) (lf 103915460059277)) (node (lf 8117504253868195217548) (lf 140752723230734) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584210991) (lf 8191147084731138834454) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435957261) (lf 17046757502) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 8855464070661142249516) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 1022420480512458788) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800663) (lf 990895283120865316) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269787) (lf 1135019265209892940) (lf 1269787) (lf 1269787)) (node (lf 139100906021037) (lf 8855446060660679245876) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701915) (lf 1022425980218163268) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293449) (lf 1153030369009254462) (lf 3293449) (lf 3293449))) (node (node (lf 88255274414894044026257412) (lf 119858310889516) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821732469624815622) (lf 1026943867054456916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15504023753) (lf 8191029986742780477454) (lf 15504023753) (lf 15504023753)) (lf 3440955)))) (node (node (node (node (lf 155659) (lf 3375437) (lf 155659) (lf 155659)) (node (lf 15503515811) (lf 112162266251316) (lf 15503515811) (lf 15503515811)) (node (lf 14027399365) (lf 9372081014206750490710) (lf 14027399365) (lf 14027399365)) (node (lf 811083) (lf 1153040261392826382) (lf 811083) (lf 811083))) (node (node (lf 1384601) (lf 3473789) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 139654889193596) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071971074081079438) (lf 1022408384944848918) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16175194321) (lf 1153024869035114522) (lf 16175194321) (lf 16175194321))) (node (node (lf 10134659219) (lf 1144008872278605868) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 8486421103894734667822) (lf 134702322458773) (lf 134702322458773)) (node (lf 999917878962077846) (lf 846773493613166640) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1711436586065690684) (lf 1153035864956862502) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14832328845) (lf 1008923973201428566) (lf 14832328845) (lf 14832328845)) (node (lf 17114325167) (lf 1026922976333430842) (lf 17114325167) (lf 17114325167)) (node (lf 123710025212113) (lf 1130525566756962392) (lf 123710025212113) (lf 123710025212113)) (lf 3162391))) (node (node (node (lf 1597579) (lf 3227993) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 126456320278586) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 9298240002412830916708) (lf 1663115) (lf 1663115)) (node (lf 2056363) (lf 990882087907393556) (lf 2056363) (lf 2056363))) (node (node (lf 11476885643) (lf 12080685108) (lf 11476885643) (lf 11476885643)) (node (lf 8781442908838841073806) (lf 8264979109117012951084) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432081) (lf 1022431474957811738) (lf 14027432081) (lf 14027432081)) (node (lf 811059) (lf 140748226232352) (lf 811059) (lf 811059))) (node (node (lf 12147925139) (lf 1008905279020367879) (lf 12147925139) (lf 12147925139)) (node (lf 171527639564312) (lf 837768492375031860) (lf 171527639564312) (lf 171527639564312)) (node (lf 1008925627905540248) (lf 124809065988152) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 115457101795695841518534718) (lf 140752253747248) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 990895282853150860) (lf 1035951068523839584) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1153025970829394080) (lf 9371954898024021098554) (lf 1153025970829394080) (lf 1153025970829394080)) (node (lf 827491) (lf 8191029985643268849676) (lf 827491) (lf 827491)) (lf 3195173))) (node (node (node (lf 188423) (lf 3375461) (lf 188423) (lf 188423)) (node (lf 6862972516324592599178) (lf 15301640276) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793849485) (lf 1022435872064864268) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177933) (lf 140752253517844) (lf 16175177933) (lf 16175177933))) (node (node (lf 9961448974183116652550) (lf 15301927012) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879686289) (lf 8265105209906579554348) (lf 11879686289) (lf 11879686289)) (node (lf 14430134467) (lf 1022431475360464928) (lf 14430134467) (lf 14430134467)) (node (lf 8389566549) (lf 999920074293493792) (lf 8389566549) (lf 8389566549))) (node (node (lf 3825410069) (lf 112159112200268) (lf 3825410069) (lf 3825410069)) (node (lf 9224227823600260169882) (lf 1080962874132299828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956382669815962) (lf 999902478013808700) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105569) (lf 1153030368875036732) (lf 2105569) (lf 2105569))) (node (node (lf 11208532131) (lf 1135039056553410672) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 8855446073854818779212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 140746884055052) (lf 15369543845) (lf 15369543845)) (lf 3244337))) (node (node (node (lf 335897) (lf 3441009) (lf 335897) (lf 335897)) (node (lf 103915728511117) (lf 138553095848026) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898083468) (lf 1022413882368851988) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114734831) (lf 140747555143702) (lf 17114734831) (lf 17114734831))) (node (node (lf 9731956877) (lf 837764097616855084) (lf 9731956877) (lf 9731956877)) (node (lf 12550824099) (lf 9298239971626505338924) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 1022431475628900388) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007257) (lf 7674728330355460833316) (lf 2007257) (lf 2007257))) (node (node (lf 1270064574753816586) (lf 119855693643860) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 16980091061) (lf 8855464075059188760628) (lf 16980091061) (lf 16980091061)) (node (lf 15101321435) (lf 1022439174357893188) (lf 15101321435) (lf 15101321435)) (node (lf 3244301) (lf 999920076306759742) (lf 3244301) (lf 3244301))) (node (node (lf 125906229436579) (lf 131952938975276) (lf 125906229436579) (lf 125906229436579)) (node (lf 14430036163) (lf 1080989262411497556) (lf 14430036163) (lf 14430036163)) (node (lf 1892521) (lf 7674566188674247294990) (lf 1892521) (lf 1892521)) (lf 3309887)))) (node (node (node (node (lf 548883) (lf 3211601) (lf 548883) (lf 548883)) (node (lf 2751782949) (lf 123157382692916) (lf 2751782949) (lf 2751782949)) (node (lf 1712329) (lf 8855464095949909688410) (lf 1712329) (lf 1712329)) (node (lf 1958125) (lf 5903633724897170210836) (lf 1958125) (lf 1958125))) (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 97318524510351) (lf 9371729710346070769708) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712209) (lf 1022424877619511318) (lf 1712209) (lf 1712209)) (node (lf 141303419347153) (lf 999920073890840602) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10403111059) (lf 918829990421299246) (lf 10403111059) (lf 10403111059)) (node (lf 1098977826827436180) (lf 8855401021365870575662) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287348809) (lf 1022435874480783408) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445872513900345131228) (lf 990895283926171696) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14832378005) (lf 1026940570734198874) (lf 14832378005) (lf 14832378005)) (node (lf 12819341473) (lf 8043744288718243676218) (lf 12819341473) (lf 12819341473)) (node (lf 123710025179297) (lf 17181728988) (lf 123710025179297) (lf 123710025179297)) (lf 3293463))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154468875) (lf 13690896460) (lf 3154468875) (lf 3154468875)) (node (lf 42336231399437) (lf 9372081028500401651824) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194661) (lf 1153018271562596372) (lf 7584194661) (lf 7584194661))) (node (node (lf 9887797105876965343236) (lf 13691314252) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 62125695688749) (lf 918828887621337132) (lf 62125695688749) (lf 62125695688749)) (node (lf 16174948497) (lf 124809334964250) (lf 16174948497) (lf 16174948497)) (node (lf 2007267) (lf 8191201133424225517600) (lf 2007267) (lf 2007267))) (node (node (lf 1252013892092182534) (lf 1080962875541815348) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1531963) (lf 8412553066105004310580) (lf 1531963) (lf 1531963)) (node (lf 12765696389844703002698) (lf 17181925432) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1148555359906676926) (lf 140750105313336) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 158336117121048) (lf 1135030260460388448) (lf 158336117121048) (lf 158336117121048)) (node (lf 4765294659) (lf 9298239979323086733370) (lf 4765294659) (lf 4765294659)) (node (lf 1876195) (lf 6493974566855176880140) (lf 1876195) (lf 1876195)) (lf 3162407))) (node (node (node (lf 1237127) (lf 3506533) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 17046683732) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960662733) (lf 140752723214348) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906676909) (lf 990879889018322966) (lf 15906676909) (lf 15906676909))) (node (node (lf 783705509597364358) (lf 16107233392) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16174686353) (lf 8265123224305089069100) (lf 16174686353) (lf 16174686353)) (node (lf 981902380672499858) (lf 124809335013408) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852433461) (lf 8191147092427720228900) (lf 7852433461) (lf 7852433461))) (node (node (lf 5973155865) (lf 981896878013235276) (lf 5973155865) (lf 5973155865)) (node (lf 68723570860077) (lf 8265105214304626065460) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832853197) (lf 140754334220348) (lf 14832853197) (lf 14832853197)) (node (lf 3260675) (lf 1153035866433257532) (lf 3260675) (lf 3260675))) (node (node (lf 12013854883) (lf 1144052852273938439) (lf 12013854883) (lf 12013854883)) (node (lf 918844288368394372) (lf 9371972922318135263308) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13208400242012121219110) (lf 990896381021896716) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473717))) (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (node (lf 130304812884109) (lf 131956428636256) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040730823) (lf 1130507970007253012) (lf 16040730823) (lf 16040730823)) (node (lf 16040911023) (lf 8191237156723686408214) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715085) (lf 94567060373548) (lf 10805715085) (lf 10805715085)) (node (lf 33538661834773) (lf 810743596075876398) (lf 33538661834773) (lf 33538661834773)) (node (lf 122610110882003) (lf 140752723410980) (lf 122610110882003) (lf 122610110882003)) (node (lf 1024123) (lf 1153035864822644772) (lf 1024123) (lf 1024123))) (node (node (lf 14698111115) (lf 125353251864660) (lf 14698111115) (lf 14698111115)) (node (lf 12685058221) (lf 9298239976024551850036) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 140754334302278) (lf 17114587351) (lf 17114587351)) (node (lf 3162383) (lf 1153035866970128452) (lf 3162383) (lf 3162383))) (node (node (lf 6641602578041397330052) (lf 102266258800686) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466154191170060422) (lf 1135039055815114836) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876137) (lf 7674638246268285353998) (lf 1876137) (lf 1876137)) (lf 3178821)))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 1335429) (lf 1335429)) (node (lf 3825541157) (lf 138550545711156) (lf 3825541157) (lf 3825541157)) (node (lf 6107521091) (lf 8855464099248444571744) (lf 6107521091) (lf 6107521091)) (node (lf 1941675) (lf 990876590349172756) (lf 1941675) (lf 1941675))) (node (node (lf 5033287691) (lf 3506559) (lf 5033287691) (lf 5033287691)) (node (lf 105015240155279) (lf 8412526040109193527340) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192777) (lf 1022439171270885398) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419117745) (lf 1153011675298037792) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1220629) (lf 1135002772535476270) (lf 1220629) (lf 1220629)) (node (lf 12013854871) (lf 9298167915131978907694) (lf 12013854871) (lf 12013854871)) (node (lf 12691760790363645214744) (lf 140752723509296) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 9335178535360133824700) (lf 7969876242132420296752) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12684796045) (lf 1080983766262743130) (lf 12684796045) (lf 12684796045)) (node (lf 17248542881) (lf 9371909862027747311674) (lf 17248542881) (lf 17248542881)) (node (lf 141302345474257) (lf 5903597691702104670220) (lf 141302345474257) (lf 141302345474257)) (lf 3244315))) (node (node (node (lf 303109) (lf 3490139) (lf 303109) (lf 303109)) (node (lf 11611234467) (lf 125358016593996) (lf 11611234467) (lf 11611234467)) (node (lf 12249124497688531386380) (lf 1022413881831981068) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8389501029) (lf 7010609506107596963860) (lf 8389501029) (lf 8389501029))) (node (node (lf 13758472331) (lf 14362402902) (lf 13758472331) (lf 13758472331)) (node (lf 11216124826914660876304) (lf 9298077842039919706156) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8855446076609772716176) (lf 1022407286104293408) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2056403) (lf 7969876233336327274528) (lf 2056403) (lf 2056403))) (node (node (lf 14429642899) (lf 102263507550266) (lf 14429642899) (lf 14429642899)) (node (lf 94905178115550791936065562) (lf 8265060178308352278580) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610379350171) (lf 936852083230507068) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249067233) (lf 140751447654456) (lf 17249067233) (lf 17249067233))) (node (node (lf 1319065) (lf 1135032459349426276) (lf 1319065) (lf 1319065)) (node (lf 13624713411) (lf 9371909871923351961676) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 7231862344203410636812) (lf 1876069) (lf 1876069)) (lf 3375405))) (node (node (node (lf 139271) (lf 3457383) (lf 139271) (lf 139271)) (node (lf 90673421238057828838834188) (lf 126458199326806) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121509793800333) (lf 846754801915494414) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007367613317292) (lf 1153011674626949142) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3288473615) (lf 16912539772) (lf 3288473615) (lf 3288473615)) (node (lf 3557187619) (lf 8486511174787770613804) (lf 3557187619) (lf 3557187619)) (node (lf 12544308436063486623812) (lf 140754333990944) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16980549861) (lf 120957285367844) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780629) (lf 1026932874152804428) (lf 10805780629) (lf 10805780629)) (node (lf 1548475) (lf 9298140896832749518900) (lf 1548475) (lf 1548475)) (node (lf 16980353229) (lf 1130522266477199422) (lf 16980353229) (lf 16980353229)) (node (lf 3178761) (lf 999920076172542012) (lf 3178761) (lf 3178761))) (node (node (lf 55528894341157) (lf 102266124582956) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878649892996) (lf 9372026965513663807564) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15503777959) (lf 1153040261258608652) (lf 15503777959) (lf 15503777959)) (lf 3277113))) (node (node (node (lf 1646727) (lf 3252619) (lf 1646727) (lf 1646727)) (node (lf 8707709976289488486540) (lf 131956697071716) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040730767) (lf 1130517865612050452) (lf 16040730767) (lf 16040730767)) (node (lf 1974385) (lf 1153035863883120662) (lf 1974385) (lf 1974385))) (node (node (lf 14027071633) (lf 1008900883457245228) (lf 14027071633) (lf 14027071633)) (node (lf 64325255864341) (lf 9297969756748374245422) (lf 64325255864341) (lf 64325255864341)) (node (lf 122610110881943) (lf 1022425978204897318) (lf 122610110881943) (lf 122610110881943)) (node (lf 2072827) (lf 1153018272770555942) (lf 2072827) (lf 2072827))) (node (node (lf 10805797013) (lf 131950321729620) (lf 10805797013) (lf 10805797013)) (node (lf 69823216705583) (lf 8043699252721969889338) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018337) (lf 138003474939984) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293455) (lf 1153040265822011472) (lf 3293455) (lf 3293455))) (node (node (lf 8412526040113757855876) (lf 119858445107246) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973286983) (lf 9298140915524447191126) (lf 5973286983) (lf 5973286983)) (node (lf 909421) (lf 1153024868229808142) (lf 909421) (lf 909421)) (lf 3293509))))) (node (node (node (node (node (lf 155655) (lf 3260743) (lf 155655) (lf 155655)) (node (lf 15503532199) (lf 138550143057966) (lf 15503532199) (lf 15503532199)) (node (lf 14027399367) (lf 9371972927815693402198) (lf 14027399367) (lf 14027399367)) (node (lf 1007727) (lf 990906276760911886) (lf 1007727) (lf 1007727))) (node (node (lf 1253521) (lf 3391869) (lf 1253521) (lf 1253521)) (node (lf 34637904994343) (lf 139653412798566) (lf 34637904994343) (lf 34637904994343)) (node (lf 16040845455) (lf 140752723279892) (lf 16040845455) (lf 16040845455)) (node (lf 13577312605488510795824) (lf 1153018271965249562) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812111379) (lf 1035922479140667399) (lf 1812111379) (lf 1812111379)) (node (lf 103915996995749) (lf 9371783754641110941742) (lf 103915996995749) (lf 103915996995749)) (node (lf 999917878962176198) (lf 140752723427366) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1711436586065756268) (lf 1153029267886997542) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12684845205) (lf 139646433132551) (lf 12684845205) (lf 12684845205)) (node (lf 17114325179) (lf 9371864826031473524794) (lf 17114325179) (lf 17114325179)) (node (lf 1585320401457315872) (lf 124809335472216) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277077) (lf 140752254074968) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597575) (lf 3490135) (lf 1597575) (lf 1597575)) (node (lf 11879653541) (lf 119859250413626) (lf 11879653541) (lf 11879653541)) (node (lf 13758980235) (lf 9372081019704308629600) (lf 13758980235) (lf 13758980235)) (node (lf 1859787) (lf 7010501419716539875348) (lf 1859787) (lf 1859787))) (node (node (lf 10403045515) (lf 11543830572) (lf 10403045515) (lf 10403045515)) (node (lf 105015105872015) (lf 837764094328520748) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432137) (lf 846761398985261082) (lf 14027432137) (lf 14027432137)) (node (lf 974947) (lf 990888685782564896) (lf 974947) (lf 974947))) (node (node (lf 83418980840614172431630340) (lf 98965106884660) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12752044182) (lf 9372026949020989390894) (lf 12752044182) (lf 12752044182)) (node (lf 14564384921) (lf 124807723647032) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544902529086) (lf 990910677089189936) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 990879889287708812) (lf 1144034161180262490) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 104466222547104) (lf 8412724206189379584058) (lf 104466222547104) (lf 104466222547104)) (node (lf 9445746397716005126304) (lf 6493920523659648335884) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3277089))) (node (node (node (lf 1613957) (lf 3408225) (lf 1613957) (lf 1613957)) (node (lf 11745452171) (lf 14362001492) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082829) (lf 1130511268005314572) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 990906277163565076) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046280383705464964) (lf 15033171975) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702673) (lf 1135001672419541036) (lf 11879702673) (lf 11879702673)) (node (lf 6107586627) (lf 1022421579755667488) (lf 6107586627) (lf 6107586627)) (node (lf 1126034062429536434) (lf 1153035864554209312) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 3825410071) (lf 1135009369605242938) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150620029082) (lf 1008905279020630068) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 1130522266342981692) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050849) (lf 140752387293240) (lf 17249050849) (lf 17249050849))) (node (node (lf 15100813465) (lf 1135033558995271782) (lf 15100813465) (lf 15100813465)) (node (lf 55530505183301) (lf 9298140910026889052236) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676901) (lf 7674638245168773726220) (lf 15906676901) (lf 15906676901)) (lf 3408175))) (node (node (node (lf 204817) (lf 3285391) (lf 204817) (lf 204817)) (node (lf 103915728511141) (lf 125358956118106) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707800064226900869260) (lf 140754333843470) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735143) (lf 1153018271696814102) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288604689) (lf 783720902088310828) (lf 3288604689) (lf 3288604689)) (node (lf 1532083) (lf 9298185928430976794668) (lf 1532083) (lf 1532083)) (node (lf 65427317923927) (lf 1022424878559035428) (lf 65427317923927) (lf 65427317923927)) (node (lf 7986798679) (lf 8191201135623248773156) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738707987) (lf 1135019265344110668) (lf 50031738707987) (lf 50031738707987)) (node (lf 16980091067) (lf 9298167918430513791028) (lf 16980091067) (lf 16980091067)) (node (lf 69825498701911) (lf 1022431477776384068) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326217) (lf 990906279982137406) (lf 3326217) (lf 3326217))) (node (node (lf 88255274414894044227608580) (lf 123156845821996) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12027736550504451858438) (lf 1035951066443415636) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1974503) (lf 1153003977508569102) (lf 1974503) (lf 1974503)) (lf 3473723)))) (node (node (node (node (lf 286731) (lf 3457357) (lf 286731) (lf 286731)) (node (lf 15503581351) (lf 12080283700) (lf 15503581351) (lf 15503581351)) (node (lf 14564270277) (lf 8412724223781565628506) (lf 14564270277) (lf 14564270277)) (node (lf 811051) (lf 999920073085534222) (lf 811051) (lf 811051))) (node (node (lf 1646745) (lf 3506557) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169870) (lf 8043564137036567134252) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071978771065159822) (lf 1022413882503069718) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16175194289) (lf 1153025968546758682) (lf 16175194289) (lf 16175194289))) (node (node (lf 10403094675) (lf 1144008871808172039) (lf 10403094675) (lf 10403094675)) (node (lf 846776247694688404) (lf 8855355985369596788782) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 999917328870719638) (lf 1022420481317765168) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020088513050675347516) (lf 999920074696146982) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14832607387) (lf 1080981567239487574) (lf 14832607387) (lf 14832607387)) (node (lf 12819325103) (lf 1080966172667183162) (lf 12819325103) (lf 12819325103)) (node (lf 123710025212065) (lf 124809469722718) (lf 123710025212065) (lf 123710025212065)) (lf 3211543))) (node (node (node (lf 1335443) (lf 3277145) (lf 1335443) (lf 1335443)) (node (lf 3154485291) (lf 131953878499386) (lf 3154485291) (lf 3154485291)) (node (lf 14698504387) (lf 9372026978707803340900) (lf 14698504387) (lf 14698504387)) (node (lf 1663147) (lf 8191093040436098662420) (lf 1663147) (lf 1663147))) (node (node (lf 7453250302387237781643) (lf 12483338298) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 8855274919476792344620) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101206729) (lf 1130517866014703642) (lf 15101206729) (lf 15101206729)) (node (lf 679987) (lf 7674692299359418548256) (lf 679987) (lf 679987))) (node (node (lf 12147957909) (lf 1008905281637974068) (lf 12147957909) (lf 12147957909)) (node (lf 1405154423310975000) (lf 7896044232040197341236) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1794139) (lf 15235514424) (lf 1794139) (lf 1794139)) (node (lf 141304358756543) (lf 1153043562209460272) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1318945) (lf 1080987064931844192) (lf 1318945) (lf 1318945)) (node (lf 140750240481440) (lf 8855464078357723643962) (lf 140750240481440) (lf 140750240481440)) (node (lf 843875) (lf 1153003977374351372) (lf 843875) (lf 843875)) (lf 3227941))) (node (node (node (lf 319495) (lf 3391845) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 15435874388) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 124809334849548) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175177901) (lf 1153006177068728342) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731956875) (lf 15436128358) (lf 9731956875) (lf 9731956875)) (node (lf 16174686381) (lf 8486466138791496826924) (lf 16174686381) (lf 16174686381)) (node (lf 14430134419) (lf 1130517866417356832) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 140752253616160) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972893717) (lf 112159246417996) (lf 5972893717) (lf 5972893717)) (node (lf 1548349) (lf 1135006070466052148) (lf 1548349) (lf 1548349)) (node (lf 123709890977997) (lf 1130525564877914172) (lf 123709890977997) (lf 123709890977997)) (node (lf 17248952545) (lf 7969930291925018607676) (lf 17248952545) (lf 17248952545))) (node (node (lf 11476967587) (lf 1144046255673950320) (lf 11476967587) (lf 11476967587)) (node (lf 97926681115941660810297348) (lf 9298167931624653324364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074083391570215076) (lf 990895281510252556) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260721))) (node (node (node (lf 598041) (lf 3457393) (lf 598041) (lf 598041)) (node (lf 130304007577741) (lf 139652607492186) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966989003) (lf 124804502323220) (lf 14966989003) (lf 14966989003)) (node (lf 1974511) (lf 8191201127926667378710) (lf 1974511) (lf 1974511))) (node (node (lf 10805715087) (lf 918828890909671468) (lf 10805715087) (lf 10805715087)) (node (lf 12550824083) (lf 9372026947921477763116) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 1022435873675477028) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105561) (lf 990899681167441956) (lf 2105561) (lf 2105561))) (node (node (lf 12550627475) (lf 119855827861588) (lf 12550627475) (lf 12550627475)) (node (lf 1548461) (lf 9298185932829023305780) (lf 1548461) (lf 1548461)) (node (lf 15101321431) (lf 140752723673156) (lf 15101321431) (lf 15101321431)) (node (lf 3260685) (lf 140752253861950) (lf 3260685) (lf 3260685))) (node (node (lf 99517413531813) (lf 138550008840236) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503777987) (lf 1135032458745249876) (lf 15503777987) (lf 15503777987)) (node (lf 1974501) (lf 1153009475066789902) (lf 1974501) (lf 1974501)) (lf 3350935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 125356405981236) (lf 3288670247) (lf 3288670247)) (node (lf 1777865) (lf 9298185953719744233562) (lf 1777865) (lf 1777865)) (node (lf 1941731) (lf 675621311724306452) (lf 1941731) (lf 1941731))) (node (node (lf 1006739467) (lf 3408255) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155303) (lf 7527082324569524437036) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843418185) (lf 1022431474689376278) (lf 62127843418185) (lf 62127843418185)) (node (lf 17248952529) (lf 140752253567002) (lf 17248952529) (lf 17248952529))) (node (node (lf 12013723795) (lf 95666437783598) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 8412697177994545545262) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287332425) (lf 124809335144496) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445872513900345131196) (lf 8191201142220318539824) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12684894349) (lf 1026940570868416602) (lf 12684894349) (lf 12684894349)) (node (lf 17248542909) (lf 8265105217603160948794) (lf 17248542909) (lf 17248542909)) (node (lf 123709890961617) (lf 17181925596) (lf 123709890961617) (lf 123709890961617)) (lf 3326231))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 3959775267) (lf 117661435084876) (lf 3959775267) (lf 3959775267)) (node (lf 44535388872717) (lf 138001326563388) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389533805) (lf 855765297222058004) (lf 8389533805) (lf 8389533805))) (node (node (lf 9887797121270329483268) (lf 1089620) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 62125695672361) (lf 7896125292435443646508) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353741) (lf 1130525562596212762) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007251) (lf 1153024869437767712) (lf 2007251) (lf 2007251))) (node (node (lf 10256777027746147745798) (lf 1135006071070359604) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638710399003) (lf 8855274923874838855732) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696389844703002650) (lf 882808887701962812) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17249067261) (lf 140750239547448) (lf 17249067261) (lf 17249067261))) (node (node (lf 158336117121040) (lf 1144037459580928096) (lf 158336117121040) (lf 158336117121040)) (node (lf 5033746499) (lf 9372026955618059157562) (lf 5033746499) (lf 5033746499)) (node (lf 1892579) (lf 7674566187574735667212) (lf 1892579) (lf 1892579)) (lf 3211559))) (node (node (node (lf 1368199) (lf 3539301) (lf 1368199) (lf 1368199)) (node (lf 33538393350157) (lf 119861129461846) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510062301325) (lf 140754333827084) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484301) (lf 8191075027137100775446) (lf 16980484301) (lf 16980484301))) (node (node (lf 1187857) (lf 16912449541) (lf 1187857) (lf 1187857)) (node (lf 8855234388183685070992) (lf 8855419034664868462636) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48933972369429) (lf 1022439171941974048) (lf 48933972369429) (lf 48933972369429)) (node (lf 2072821) (lf 1153018272636338212) (lf 2072821) (lf 2072821))) (node (node (lf 10268893333) (lf 1008918475643289676) (lf 10268893333) (lf 10268893333)) (node (lf 68723570810925) (lf 9371909858729212428340) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980353243) (lf 1022431477373730878) (lf 16980353243) (lf 16980353243)) (node (lf 3416479) (lf 990910677894496316) (lf 3416479) (lf 3416479))) (node (node (lf 12013887651) (lf 1144052852877934716) (lf 12013887651) (lf 12013887651)) (node (lf 8412634141899923931268) (lf 9298194953222417596492) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13208364209366475784230) (lf 1153025967607234572) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3178809))) (node (node (node (lf 1187975) (lf 3391859) (lf 1187975) (lf 1187975)) (node (lf 6936768500368374268044) (lf 138553498501216) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027382927) (lf 1022424877485293588) (lf 14027382927) (lf 14027382927)) (node (lf 2089199) (lf 8191246163922941165590) (lf 2089199) (lf 2089199))) (node (node (lf 11879456909) (lf 963864887183458348) (lf 11879456909) (lf 11879456909)) (node (lf 33538930286629) (lf 8043591159733843034158) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441748167) (lf 140754334023716) (lf 119311441748167) (lf 119311441748167)) (node (lf 1040507) (lf 1153040262869221412) (lf 1040507) (lf 1040507))) (node (node (lf 14698373275) (lf 125353386082388) (lf 14698373275) (lf 14698373275)) (node (lf 16980091061) (lf 9372026952319524274228) (lf 16980091061) (lf 16980091061)) (node (lf 1144037465621479638) (lf 1022435876628267088) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3211535) (lf 999920076709412932) (lf 3211535) (lf 3211535))) (node (node (lf 8412490009117514285188) (lf 112161863598126) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 1144046255204073556) (lf 1646665) (lf 1646665)) (node (lf 1974473) (lf 1153018271159943182) (lf 1974473) (lf 1974473)) (lf 3195205)))) (node (node (node (node (lf 1597573) (lf 3473749) (lf 1597573) (lf 1597573)) (node (lf 3825606697) (lf 139650057355316) (lf 3825606697) (lf 3825606697)) (node (lf 6107521035) (lf 9298185957018279116896) (lf 6107521035) (lf 6107521035)) (node (lf 1958115) (lf 6051252713483388846100) (lf 1958115) (lf 1958115))) (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221903) (lf 8486313016404165951532) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192721) (lf 1130525562327777302) (lf 62128917192721) (lf 62128917192721)) (node (lf 9445818464107209818288) (lf 747685502832132128) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 46732801122323) (lf 837768495663366196) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819161239) (lf 8855473078959908634670) (lf 12819161239) (lf 12819161239)) (node (lf 12691792317210438467608) (lf 140749300523056) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2089087) (lf 1153029268558086192) (lf 2089087) (lf 2089087))) (node (node (lf 14832279693) (lf 1080983766396960858) (lf 14832279693) (lf 14832279693)) (node (lf 12685025441) (lf 8265123232001670463546) (lf 12685025441) (lf 12685025441)) (node (lf 123709890896033) (lf 6493893502061884063756) (lf 123709890896033) (lf 123709890896033)) (lf 3277083))) (node (node (node (lf 565253) (lf 3539291) (lf 565253) (lf 565253)) (node (lf 12550774955) (lf 126457528238156) (lf 12550774955) (lf 12550774955)) (node (lf 12249124496039062568972) (lf 124803965452300) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315693645) (lf 990895282047123476) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552835723) (lf 14630821978) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702701) (lf 9371864818334892130348) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 1022413883174158368) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 1153029267484344352) (lf 2056371) (lf 2056371))) (node (node (lf 963853893275631750) (lf 102263641767994) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124557991190806554) (lf 8412634130898297126964) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610245066955) (lf 1022431477239513148) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249050865) (lf 120960775290936) (lf 17249050865) (lf 17249050865))) (node (node (lf 15100813465) (lf 1135032459483644004) (lf 15100813465) (lf 15100813465)) (node (lf 14161584323) (lf 8265123241897275113548) (lf 14161584323) (lf 14161584323)) (node (lf 13134604257418382426180) (lf 7674584201973245181964) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3440941))) (node (node (node (lf 204807) (lf 3359083) (lf 204807) (lf 204807)) (node (lf 97318390292645) (lf 131955757547606) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 1022424877082640398) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 7305658333195195957270) (lf 1957999) (lf 1957999))) (node (node (lf 5435957263) (lf 17046683653) (lf 5435957263) (lf 5435957263)) (node (lf 1482931) (lf 8855446056262632734764) (lf 1482931) (lf 1482931)) (node (lf 12544308436063486623764) (lf 1022413883442593828) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980549813) (lf 140748494667812) (lf 16980549813) (lf 16980549813))) (node (node (lf 14563877013) (lf 1035940073407561804) (lf 14563877013) (lf 14563877013)) (node (lf 16980091067) (lf 9371927873127721943092) (lf 16980091067) (lf 16980091067)) (node (lf 1135030266232520908) (lf 124809335259198) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3211529) (lf 140752253845564) (lf 3211529) (lf 3211529))) (node (node (lf 88253503491431971867082756) (lf 112161729380396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 9372081008709192351820) (lf 1630279) (lf 1630279)) (node (lf 1071983720075411622) (lf 999920072951316492) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3309881))) (node (node (node (lf 1187973) (lf 3449251) (lf 1187973) (lf 1187973)) (node (lf 8707709974640019669132) (lf 138553766936676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13624729743) (lf 1022435872601735188) (lf 13624729743) (lf 13624729743)) (node (lf 62129722499121) (lf 999920073622405142) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14027202705) (lf 1008900880973791239) (lf 14027202705) (lf 14027202705)) (node (lf 33538661720085) (lf 9371756733043346669614) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 1022431475763118118) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089211) (lf 140748628885542) (lf 2089211) (lf 2089211))) (node (node (lf 10805797005) (lf 131950455947348) (lf 10805797005) (lf 10805797005)) (node (lf 174826577149998) (lf 8265060181606887161914) (lf 174826577149998) (lf 174826577149998)) (node (lf 53332689952801) (lf 1022439175163199568) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326223) (lf 999920077514719312) (lf 3326223) (lf 3326223))) (node (node (lf 1368103) (lf 123156980039726) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 8412724221582542372950) (lf 5436416069) (lf 5436416069)) (node (lf 893027) (lf 990896381156114446) (lf 893027) (lf 893027)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p29744 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x158484885691322421a848c5611346421e04980f1091d2ff634d85f90bee1c0431586212122304c4d190870ac2159c5fe848f0a4e03c404950918bce17dc8488c212126149c0ad8c010ad21b8c333870317560acc37986bf059e0b245708b1d04620df47fd81ff0649424e4da907ca1231a6c2fb862b0c422b9c83e85651b361c0437f908d8a4e15da843c5f71b361c0437f85770a4e41f2840c16101f6024a573c05300b2123254ec35506a623a2481c5ef1205250e07e80929207423484085f90bee240a499c1af0761240e69a8d551266240c1a8835305f22b9c54e8c889267188438189431282421c848809292071afc31686210d6624cc1898043120626fc049907d21231a7c07e83b092070d540218a9d1206024c83e81c107612a7631682cf0762064413e493392662dbc4988355012641f454e80c104f9423684086bf0e061acc2f78d550de234d40b0815f0626322417c8b6f166a0ec41aa82cf153942261bd83aea103420466e819b1b2d420635986f10bde1884844908d0d3e42042fb85f90c56188416a80931fa6014c246508f8ed6220c3c7508d8e02365c2cb84ab0abd2fee2b28bfaa1131acc2fb86f10bde1c0433e80810a56057c644803b2112422e255855f1b2d42266c280e91b2e3614380862b0abe063c21981a31976315c233809907b202d41dd876b1aea220c1fd8815094526564cb89950125421e4a1894120f91d8e3b1812510ce1e1a7f9c0731fe620ba842c76110fa205a841c2d1012542066c2862b008e01042338d7118ae10dc4ae47af90fa1eba83fc0f3012541f616a82d301250cee1188355067541ee7cd86cd0c021c1a83cd0630a9618c426984d1048241de11e8034904b21fc412507581fe024a839c7f10fd52176438885c9127224c3f087278dee1c9c3558338a0e33f14442506f8d060acc155506d898a158c29a506b84ae1a1a834c889108d0d261ae81770691419e1ae8348a0cb1b8c3338724a0c7189c360854aa0c310ac3184539906e14e282fc67b0c61417632587450e2d416e38182e707060d3282cc4ab0919415e2108462a04b10440494f918e063e441a58f9305da0bbc812479991021e6282ac7a720a73fcc0394f918e0618bc124824b1f2141463d287db90fa1f6a802c2e7200920c641887df90861f7a279c4c509e5413e3318834a09b198c392504b8ce21a7a824c8650c25411e3368730a08b193c821c42b2071408e38186c505da0bbc811854c8eaf1d5c44350138df2106c32190128eb71d6c820c8850e110d263818245070a0d2281fc2450c6140f68108630906b1be441b88350a7140ee32d903a86c708fc1b1903b818a09f241ac8350e4a1d6c35088850e0d407644a88348a731be429c85370c124072395c6f70e5521261f98f8c906f1bd444988970eb61d5c442883720751d663ac88489feb01cc7fa8332a07714e429b86010d461c1a817c645205e1c923e2cffd0f8940e63378630a06f10b42148034a06b1bdc383900b20671bdc37186670e4d17662d785d8a06316dc33983f30bbd1c4632186cd0e2140be805870ca05b16dc2dd821090bf1d6c42f8612a0571c3c814c613110a225442f483d8eb220f2813c889106d40962189023885e00d2810c427084600d280fd009113140763548724a03716e42dd8034901f21c440750198d06405e443888910d540567ca8868a00f18ec80386830f8a22544344fdf8cb63f7a809c8970eae20dc449875b110a1c1c3518534a023198c807c6f70e4d4036329863081930324246500b9ffa224a804c87f10b5401e11782b505193e767ce86129ff71cb47fd828ca00b189431083830689400e062827e8e4b1bdc3925001892a1a02406c835112a20327ffc8351ffb225444247c990e21f227fdc7c910e2226a7fcc10d02613fde19880731feb1f747f9c8670ec53fc617586c702320c8a2edc0570bb60a6c1084319808a08840e681f8861f0c3c35c83189fdf1e0c7f6c8830f453fae07081b08223044c08886c680cb01a4032809901653fa617083449fcf0b7c1914fe589ea1b1a7f1c1cd03ee07d437083129fc307340fb43438ca619342fd42a185420d0c0e9824c9fbf1c0c11f86309fbb19cc7edc4210c613f6610f832a9faf08ec32d84250c613f5634b84bc9fa7016420580928f5b220c3d64e1d833205fc0c88e1c90032204400438d8dfe19e41c687329fa31bf432886dd0e2d3f3e37e855b06e61b5c38c4fcd882a024a7e5c6cd0dee1b94260860f9f961c3c442875b0fc221d419c860f0d613f2e2ff86030d620ce443c887f0fc93f26043852c89e3130428984f09f8f19ec2494fc5912a1f827dbcfb70b053e3e7c7854c9f4b16b436986411f493f0e1bc86591f7d3f0628985829f7f1bf43a187169f7b1e4443e87789f6b0dcc7da4fbb8e0210942a54fb98dfa195c212871d0d6e152a7dbcf9510893ed636b86fd0e861c627d9c1ef01253ec638084cb0ae610ac2a24faf8e02132c2b9842b0a993eb6367864506ae1c227d5c6f70e521cac35085fd0e113ea644b87e391121f8a7d3c2db06713e960ee85c29f470d741a24fa18dee20d441b875b0eae221444b87070bfa1c927cfc7751102204a7cec88910c13e6e37c8f99898614d27cbc3bb080a1b641ec4f95912a224a7c9c54b0d8a0d2a7c8c54b1f1f134426980349f1b16dc33a820f0bbd) (ReplayFast.packedGroup 6 0x4c6021813083eb01140fa41fd808a07f20fcc04503f107ee02281fa87af011c1eb43d5808e0f521edc04707b50f6602383d887bb011c1ee43458e060d121a3c703068d0d2e381834a9f9f1d047e74fad8dea3eb22e7c5b50b9d1c7637e871c8e371bf438d47178dfa1c5a38ac6fd0e29240e02289029343193c4d050638e02418a816c0572059435e39d838c9f2f011c7cb50d584ae094c6e147518ea2005a055c0d5015202ac31843c187ea16e41e086c6a1a71b1c08d90caa1a318a412582490d8e433e26684cf0069433675b8f550b023d6a865c629219531e60a7803f18f1432e31380af203543260d681a90142031a863c6670ba90ab602980570559431632081dd04b5430e53b856514d9302637186e51811311e09d8c46a1831adc37850bf8cd6199c59050bb8b5642c629490b0a173056c3784fa38cde10842474c478a4e1432481c07b004a07e23f0c66f09561a7a187c0c9008a010c46c87e11206311c1a7830f2175311e021804513223e8a3f5c7eb0fe2311a3adc6f50eb53e8e7d188d90bde232c32286f50b5a1b2c45681dd217140ae7ca884c9f471f844d088a4920709141c282e71f451f8602180451322032446c902b0bde42ec3f0860f12062444498891f127218f485ec6cb215b08cc7fe490381921f8430788d9205642ec2f786cf120619148568919128227041178ffd86fa3ff2856c0c911b240ac85d87e1120622a4064860f215a42fc45750ad808a07747754903808201148568902a0d31624443d069110d42b6307902b215a42f485fc37d11c11f8646c902b21761f82481c90311cd42f60208045120623b285dc041008a0d3c85a8a9d123e0d5c47650b5859e0a023f0c37b205617bc85a86450fc22444498891f045e1b2c1c589391ffb19ac449c6f511253e9e0a68ff68fc30dec37a85ef1f4e24644a08d750fc222544428fac9f4f0dec37a8fa712260b6c11883390fc222548204fa783ba006403f807501aa00740418ffd008a37c47d383931da60a2476b50b58082011485a890311d142d61bd90ada056010402289030d9e1bd42f788e711da24046ba863d0eb5428e35b84f90de140ae03a8083003a40aa845c5ad109a1702820c6cb0c7a1bd482050858d9618f4384c6f50e1140ae173866d1ffb179c10847c190e21f027d3c043008a3e667748e4105f63cd2385c6f50e1535d61198fa69ae319bc258869e91271c247fe889299d315a4392475b8eb61f8263cc4d92159240e1678902988f227c81949c587120eba4d8c043008a0b841b0831690a70c043eac85310e21f524d0c041008a0b0c11d827a93230dac187497984b625b6428887f0f7d218e36d886292070dbc14048658ade16a2431c043008a0b7c18a480da14601ca387c073214602da379c045008e3bc2336c3830641184e1e48ef08c1f19b4399428f901a10e2064c99100820114481862d01921a6c13d84ab0bce16b438086ff0de61c0c307863f051e26844e98947138a242c20d82310cce184c4328871107612c420d89b10aca3e644c0428f8c7e16b438086ff0de61c0c365828f0e1d2186438885290b7348467b825518ad183e4b4895f1276259447789530dc6199c1aa87c70962255a064c9910082011c2f389030b5a1c0437f86f30c561884381869f08ce032431e86cb059e0b24307870e8f8f1594817470f927a23cc4a6898512f225b41aa82310cce106c815460f8d96010c02287010dfe1bcc35f87030d660a3c4b4895f127623bc4a989150dc60d54261837d0c1e0b6c18a8920851f1b2c31e80430082011402385ad0de61afc35983c90b7e311c63c8ce910a221fc445870f069e096417f831711d1032615985ad1342274c4a389c512ca1b8c33382cf059218fc20d890b123a08c41be861310c6218443f888910b61f1c2e9828f07be03223bac04b11021dd406545d38cce174a5fec7a909491d8643e876100e51ea640d81b30fde1ea2573d08500e5264635985f70bf21884845869f1206264457390b50bce16f437986bf1b0a33740748bfd1a6a054416a80930a4e056c0af8ca11912013401d8d711aea0fec85d82cf03fa33dc10e8ff6a1771b2c31e85ad062a0c4c0ed834f2173170438490b790a221fc4454d71991200ec07483f500660eec6b883ff059232840268d3502a2084468482191fed0a5e14b8210a16b420437850b390521e36440878ca16314ac0494877911221dc35847638ec601ca857c1b3212342443c850ada14a0494855c82b0f07220c3c150a986a62ab2853caa306a62aca852c4010a41428e843875ea1431e940dd508b89621c04845509f820a04da4c8c5f90bee18844c8869f0d661bc435f8701213a427c8454c01984e304c2b48c009fdb06c43b5cfed0ed5427e29584bb8976024a84ec05500ae0c9284dc05500ae0ca284cc6d310f321fc43c86b0905b21f441650978f4242564408774a12706cc416909190fa1e924c8c99117f942363718667091e12342b083df0e5a407c2e94bfd8d661bc24c8c5f90d3626442fb86ff13ae2ff461390910e020b548468092a1231bfc3808c190c5618846cd8563181a1224247852701e23f4a5fec5f70bf21bfc4c889d70d3618ac310852b012603c46cb858b091d264634d85f90bee1c04315862117fa14ac291899121212b9e315862115cd42466cd858b1b2d421e441876a9323)) (q (ReplayFast.packedGroup 6 0x4d28e6c0dd01b63a8a8e5c09b0195472607480df1bd53c7620183ff1e39471e3c88134a38b15542bb51c38dc640cc80f85d29ff710147fd51c18396077a5ffc26903ed2fee6038bfb17fd21de2608876a37f1c0c8c951bda0161c328ddd00b0e1546e626084dea36f19cc10685dea36b048c8d9c7830f1d46c63398630a35f19ac39643038fa60c0a1a3c2e707060d1a8d6c6cd21f545a631f9168a3571dbc3c351a9883610fa8d3d053105e14728d2d0d10689468e173838f069946863728728a33f083c194519d822a04fa8cdc6a90c1214d21a6c245069a44128ccc89d111e465e39587290bfa46563508706a3270b9c36351918cb20dc438b518b8daa462a441c66b1105462e8c58b4ca31f0b9c1c18344a31b077436985c0a3171b445b6518987060d741d551878e52182c355833ea30b0d4c433518385be43c28c0c38305ce1c0c1a2862922ff1ba4363514186b645028bec6cd0e1545ee36b86f08dbf1b7c1b68716a2f30ba4108517785be0c428bac23b04f945ce11d82aea2e31b84363516f81c202da8b6c38b22a52aee3218aba95cb18f43228ae4a2d7130c29b51698792170a7f4c2e121a23fa21a6c18f0699459e81b8630a2031b8488051658a4645728b1c421226b19cc89a460d8c1a14d28b0c6450e0d2c7e3358b1ea2670e14899515f857e0eb28aec6db0de12aee3228abaa2b720dc3945133848a44ca8acc6cf0e15455e062865b04760afc13e51558eca221282ad0550361454e33b8732a2a318bc13e514f8cee1cd28a6c0870979452e3c1875ca29307cc32a85cea28f1b348708fff1f1d4516212912ea2870dcc38e5141847e0d1289fc4250aaa152a573cae7094544f631e86cb0e0d44ee2ae871ca27308fc899513783d209e2894c4c3225144d61f98488a2670d647f45131870a4412897c65b018a11a27d0cfa10a6a1804304870720161c92896c6d510f144a6366887f1f4214d444b9128a2573e5429a91298c121c92893c83d0a6d44961b9871aa247402c384512186ae077488fc35d1dd144760e881f49f2305dc1ae8f90a237203c40f51198fe60f3288bc88f0e0d44560e285a8a2271b34870511187961fbc039510f838a16aa886c877112d442e1e4908aa213029c06a51078dae105c37847158dae1c52882c2450689440e0ee8d74a00f18fc803508ba1163e3a880c1f3062143fe44b90271f1d43f67ff8708a1f7191438450f987923de243fd0270eae21fa87bc02d01a943d61e4851309821b4426e50f38ea61dda878c6db062543be09b90ed8f1a1d52817c08d0a4e40bc37850eb8ab61c62874c3730e31439e16382c5012543962df90e389ba208442a50e18c861c1a86fcfff0e0d437632b87168e2b195c2ae8714a1b7106c29a45718cee15c439845758aea3f8a863c21f1fed42d611381fca13f08ac2fd508d859a0b2c049508b89ba207441c507b8ebe1f4415e50798c8640d2836c3730e2d4126115902f8db217ea803c3c90b7d400e119833e8917188c2454ffb87760fd27f1c6770e613e4e0a88ff69f1f106c7cd4d758da6422a44ac6f721191c3e01c870e91131c0483c48838dee3fea440c6f5205d02ae02980aa8f8f1bd43e3487f8dea41ea43ec2b5200d21ee3808f8e90eb01147f148718e063e4a437c5af218d219e37d8d7490a3013484f45d38b5e174a427c64f21690a5e02b82968cdb0b9c336433b8df60cea425c6f920d9210e32d90028baf16bc2eb45bf8b5a16fa091c03b0245079601e81e483c300f40f041e3807a078a0efc03d03bd0f3601f83cc879700fc1e543cf807e0f3a059c039016502d601c80b4816f00e405b4137809a04da09cc04d027104d60268134824f00ec09340cd80960332065c04b0195080e0278202825300ec09443d1807e0f420f3c03d03cd049601d812487c701441f143e580a20f921f0c05107c10fa602883e887cf01441f347298dee1ca240cc889109d1d9644a8764802f219c00b47fb90ce1fea3d8c8670f611dbe433876e8f9f219c3e7477b90ce1dea403c8671031201643388068ff321f43fc479190fa1e423c2c87d0f091fc643e88048f871fc43e143b990960ee2413c84b104d208642588209023212c408484190e24122419c87110dd1f4e43f87d2903b21fc40e47ff90fe21423f7c7ef0ffd206e3f7883290171fbc40d47f78fde202a3f6c8430fd91f4642187d08f73210c3dc47b390861eca3a9c8830ea51fce44187f68f37220c3cd475191021d423dac88110811d9e44087b48d6321ec358476590ea1ac21dcc7f3077101ce3b380728ebf1d94039475d8ebe01ca3aac75d00e5005e3aa80168ea71d4c00b50d98cc217562d785d486731bec19c433f8df60cfa19ec6fb06791c1e37a87068e1b1bd4386472d8dee1cb229ac6f90a6914de37c85368a771be429d45c18b5a17022e1c5ad0b85183e37f860e9f4712ac7d147e18c9a1f821b1c65b06c5032637e80c8a0bb1bf482e50478dfe411a2edc2230bb53fe60218ff89fd31c0c7f44fe184423f82150c0ad0541084602b821087eb01641fa47338dfe1cca398c6ff0e611cd637f873483ef01140fb45498e0215222a3c7010a8d0d36381834c8a9b1c042a645458e0215122a5c7010a953ee62a98fb88e331bf438c41d98b7607621e1c5b90785177e2db85de827f015409f40d580a60352063c041018d) (ReplayFast.packedGroup 6 0x47da051c0a3014a18c2993c4fd26394c96209815b09fa14b2991c5cd07ad480e2089202a527088494953218f4a06c298fc0890122031c01683d48ec700ec3b142d18c9e0b4298ec15b233903d602080f501254c6e238847d0c614c6624584210912486498bc67b25b94c561df83da88ff11fc2428630a6270a5414f8630888f03e422380a5018d4c4608382fb02454c3e10c832aa61b056c27e813ea6171f7c19553098f72080a983c033005e0f640478130a60b051408490af026942ae09290ab0a354c0e2808119027d4c0610e832a9f93022c7e452ff838a0e2c2bb92fd8856152a97dc21125f300ac06a52f7842a072c0f151f5828647d297ac1b31fde04927e6c0ff1f9947e601f840120a5313620691f8989331242c08c4c9ab705441964d579ab616046ab52f3814e406a8e9c0db23a532c6658858119594bbe31492eea5e3015402b91de98df34a42c08d2c98d731ac6708d2505fe31ba631c0db18c54bbe13f91d904f94bb6634814f19a13efe1bc86590d6a3efa975c43701ca02da974c2f9029a048a973c14325cb041409a52e38f5a1f64195526b873649aa970c2ff238131fe0a9814b18fd4b7e07692dd813e035296dc045008209fa96cc0e125af026405951d98b6a16ec8ec4c6ba5ae31cc17b8c6aa5af0be417d8ce4a56734fc2c08d449b1703840748c4898b3013c0258c589aff10249594cd79afe334466b857b199935fe6c58d770afa35fa6c5c5810afe362a96acc7f0b0231ea969c793026d4b460838c78a59f4ac43d152cd90821f9c19e52cb81c2026405992c98ed606ca963d2290f414b166948d27086e30fa961c145026d4b06360850b08e6142295fccd5257b35ec2c08d86868b16d42dd8344a1cb18fc1e490e4a57712641e48d66a573332426c8cd0a56f158c262853685a30b4434f52b58b6a16e41ec52b38b6e16e427d83f4a563421c05952a580864a92957c40d07b14ab617d8cf0a557103407c845309794aa62da85b700fa01ec2fd47eb86fa1fac433521b81f2486a953c31905554a9608780a120354a8e2da85b72543023c04685faa53f1b7438e529782ea05c401a4b978ad215945cb4b95972a159c5cf4ff3809a4a5c6f348319fe6146a28ec3311062147294dc75f0fbe3f6294bd2970db64a5c94d86ed1c194a6e94a8de31bf24a5c94f84d92536380a94fc04f1be6249417d8df1253b1b6418c529ba52e01447cb8e04a5330eec1ec5297809e37cc0288e0518ce1bc427f840900aa0c742ee83c0837306e43d1878302454a560ab8ff8a52707340fa529185ce0c8a1a2c22903f10bb6176824906894a3e11485ce9e2f194c1e985ce9dcf196c13f4dd19ba23b9c12a8f16a51b03dc07f8466a51703bc88450238d8a408a944c62f0492092c43d52878b52071c0e492858bee17e4049528387924982940c4250a8940ae0ed902a9f431b942628fa0a4ff448c392527d8dae417293dc159027d49e61c387338e761cca93bc88d10661a02811c54d0862408a674c6e519d149d61068324a1431d84850527385ee1702938c35f231d3f762db8fdca4df1b840f9926d86d20c42935c21106411f2e07182bb0166421c3e5526985ce0d12933c37b06711ac642086b0a4cb148c378526390c220ea930c5bf0872497e4088854a4bb08a40fe525b88220f7292cc2df0d8d495e33192558c721264340525384620ce2928c2b30d05493e254905690332064435524d85ca04b4189524b8ca6118c23580f90bea17cc0495249850209f40f48241006940ae81585c0a48f1b3c1a98708a48b132c89f4fe98e063fa2921c6cd0e0d045e08b815b027e13e418d923ca48317e41878092a47f12f40798492822f045c08c923d8dda1b1a91dc2fb03bd48e608c81170d8d48de1f0877f8fee1dfa91ac675055548ce30a862308cd11b62ef85fa88c311b430d8464889b118422686308f5303a43d484a0a463048c917c32b245b1f7c3c4522b902e12827edc3d907aa194c7ed52298f1a04d2913c61d0c5e11a2346c415097a1a44346863080db01c403680692126146a912c6e10b9d488e20585dd06863f6a248c7f70f2d122e24584909cef01440268e769f1316047c452218796487e3f78772a43b03fc25e521b88ae12f290bd217024945162aa9144a43318543118468a42f1fbc3c552158afa3d028ebc63723ad484e16f8320a423186c3178278a41f111c22c8630a41b13b409b520b884211a2904c4fb0a59481e02b8055064d481642e86b09e9f03b47a752038b9a0f62900c105024947d608291f4a3ff1b1c0e8c1d103f147f62cb852c861b08a40178111061a172e2e581f880df01bc035807103be1ecc3c487710246003405951fb863a1b1a8fcc44f07a947de0838124a3eb21448f9c78f23e31e0c09251ef801a02d28f6c7670f5547ae3d98788a3d3072c10151e787763fec2f183d8a3c3025c8f04777a10e1dda8d9c123236604da8f2c2eb0069478e1dd850ea3c3032c8f087768f3b04240b681370f221e728f0d08701691c9e7ca8fc50e4d477e36183248d5b1bec35688410fce226c39346ad8d4e1ab48eed00f23b73ea419c51d9844e07e28ebd0190e0d475681b91b0a2b715948ad51d3828a472c08487790f2204da812c04720493d662e683dc9e9f027c0634eb19eb23d3c2bf8eb08d571aac19c51d19a9e15ec6a051cf8212))) (q (q (ReplayFast.packedGroup 6 0x69aa1ac6d9251d50ce33d848ea863015c02c85dea85f18bc13d443d8c86106c21e542d839a0c92a15c1cd042150a684b81b2a6d302640709368a36b46d409a41b9820e052c0dc54279fde06caa12c03b007e138240bc8170ff20f32a07c5af281d4f7617493dca84710ac2b68548a843091c1218034a83f1b444309006a4bf10c421782e5006a07a418851778db645da8d4d25f2351507626586c6a83700cc1e9928ea8330b640b2833ca0c319ec8305417841e0c82a0ac67b0911504e3f68794a8232064340540f8dce21e2a06c10f0261502e20783d4a813186c317827e8e6b090c10581d88cf301140208276872319e41c88734a80f030c05e80d4a44b500c9125405877e500a8a4d149280710441ea54018c7218d45e953ff8952482a9fec03102f54a2607b80c6a0474a24811834a8897112c22f8630a7f7130c20d853aa7f3206434153f78eca21329fac40f07b14fce3328682a7e306b407b90c8a7df07b401a537f871e4dfa1dec3bd07a94fb60af8130a7d701641f88034a7d319ec15553e782b604fa91ac20f24694f96105925d03b14f8e261853aa7c30894108528f8b9e4a3c0fa417985ce419c0bc84d10642082401a53df859e193c34f5137847a44da837c67520dd4f76121820903b14f6e31e86cb0b814f669ea92970a8e1524269843100694f5e10681d8a7ab13442178544a7a71094062865b08d54f469e886c50a894f462a485450d6e134418881e9252d4b3637d92cca79f08bc86253cd8cea083c83753b9910a182c9dc53cb847e49a29e4c23b0c9e18c29e3c63f0c822ad29e2c357045e0ad47d690c522471f0c44844bba246403a25cc4b909754f0e92390712309494e16d835124a54a1e3a692868a3b055428e52418bee4902911c225244547562db91d4a34b1c0c8d248958b5e225297ac5b722fd48c60a592f4a1a3053491850af8e0643421e0c05907813c5e1ba8f16816f0ffc05b4fe58e063f925cbc109215d0bae81682ea972b2e5c5ca508b8986422a885c6d1221540be047902e90fb199443e4875844221d29d6c1492759250e02a8942a623053498853c181be472a9dfc0df019545c62da9170a41b052490652e1842a4b829d3c14b024948ee10e923aa3cf10448f3517b8e8645ea1dcc5b107714e5611493a68b9708a42e5533582ae4cd2992c59126494c8e20893229fab103c7ea51c1842a4702977c61725dd2ffe1138bfea39b037c8e651c981d6472255dc63715752b9631b8ae4a2af0dbc8ab51658e9a4592437c6e310dd21460a188508ba71b8c2e9429784460a5a98bc0ed262d3fce0258ff2a533101494c51498dc24522064c61901913f860228fe085cb0b949ca50ab829e42aa83bc0c50b6a1094444846b0c6205c40ba83d320ed4ef60ff8320a77741cc448870aa7733f1419c4f178dc207cc4218f17048208f401a82e5025a0c5a9dac4250aaa15221b8c371276a2f921b8c6330c6a190431f863d17d22b045dd8beb0e8a0dc42ae871aa76b4ed45f586330dba4ee41b8871d20ba2fa431c855d17754ee69da8beb0dba2b0431d8be9276f0dcc82e53b58c7a2f9431b85ef17d14ece2fe860323b949be16f926ea65f19cc1f985df040e46dc17387030b6e45fc2f58323099e1404867813b206e124c067932ea7630f5c01680c6a75f089c0fa521f880603ac3aa40b781ca10dc1e8921f016d4eb62768109026d4eae0e581e08a1b148c28653a98cf612327acc4111eb14e9e2e681f8a74b05543b053a3807e1fe43b0800b07954e8607891089f3f036404b857f01963e7c250539f8c4a18bc249476b8ed63faa9ced08726dd4e6e30a862504f11f3e3e787a69f9b08ac7e6539981fe08ac34d82d6a72f03f425e539585c600d29c9c03303ed1dd63ba81b2a7230eec626538f8cde10843268630a08f190c20d8438928705644a147398e72411a9c6c17302de406a9c5c64d08423e8c9c4d313270f03c40555017a02e1a1a936c2df24d9428e28690a30a0d4d668e5810926b14e1684a878d0196003409a529f8ca24a7a9c1c89f0e55450617383832281119623284690ca64a629c0c2e707060c8a9bfc2e7220916fe31a85bea6fb1ae4191537b8c6e491a8f9c10523e548060a19200a6f34c0c36353778a0a04fa9bac48b1ff64d3c2108673091d4dce22983d4a6e30cbc9728134a6df025c06c80b484c7098c318536d876a4d1a9b5c03f07fe414a9b4d2c901694d9e2048092a6570514995536588664d22405c773101612829b1c6eb24714d8604c934aa6bf10240b084fb0b2a14b2406c09901ca20349a5428185f60cca13bc2770c3a0a029aec80107c14d6e24883e4a6b33ef409a535782c203d2175c2eb0d8d4d561da83e0a6a710441ec535188160fd2963d2c703614cf699e8122a2e30b7c8b8534f877610141ea534d881e14b29a5c0e5086e02d29a4c09901694d1e1fd83e0a15f05148578136a68b0cc4972c7df0f2947ce0a191f325c9478606c91e0a687025c06c80caa68348e409f533f83624144198533d8f061e8c0d8533b86361b1a99cc7390c1d4cde27783e0a66b043409f533384523f4a3bac7750f41238647288e101253f9636d82e11fc94cc600d802301254cbe00c802101254cb60a682f91fb248b4094532b809a4152994c3bd07ad3f5622e83d48b3b10542ce8fd4896712cc85840a58296) (ReplayFast.packedGroup 6 0x7fc43e44bba76612ec9dc8708aa0b1b6c022804306291f3621095048f5f086c15d87cd0f5e1d84004c00903bd558e23983c2a44b489489e556186f63f9aaafc2f1065554062ac9500aabb1854244555b88c6068c2335555aaaa401aaacca3106fa281aaabc14724521f5c7ec5555a16e444aaa9ca490ad2291aa59d4b32751554612e80e304b54c2e9858794a2574074895488386fa220a5fec15301d22ff2aa7c3ed091155360a881bb20a3414419548838466220aaa5c66b0e49552631e9242a373144c8dc5547831a118aaa2c37d0e551aaea7083f3226a46dc09e90368c171cac394860b0d55501e25584210cde3e8c244940725325002aa1c4c307921382aa0cf8f283e20ea8d4c3c9235245a2a9fc7b10fb954f615f8276851f18d41e4841b1f1e1264147545f8dca517aa9dc6630e555216a429242aa73401c85b8708aa6f041ca9ac14b267954ce0b2952eaa6318dc9214887910e1c2aa97d3fb1ffe444aa96c6b9282d54ae3498630aa530daca6d55278e7a15c2931ca07056a27ba8cccbb122162e128adcf8f24c645a288bc48921bf10241fa50db8c861aa435090df21b520de80991990e5220f435494e28a7320dc29c915b0e5620f435085fd222d549608a9523814e05eaa80c1c52a0154862b386e52099042e08582dd083a107c00b551f84864182a8ec5652251546e2b295198e5621fc44b55178d8a0c8aa8ac433269d544e0d99511a1224b9aa87cf291c6a136478f4127829e041c093550da00e0f248d4550b8956118a00bc0170f3e05aa82fc24520bd4f6e9ed90b722793fbe7f78128aa1304143b1549188362102a3bc6c328ed40fe381903ea837194ca0d4fa18aca3e8291ac389246945a63689168a89b1b8ca4854018c9a5132803c6d1200d4f5e31b9400a4230ba49eb518d8c82463236fc64b0dbd21c62ab836702ee0d2c35c921110e1214e320918d03ba214a8afc36f22bd11a625b846908c2108c9a9550786de2bc2a82c4ab091117fe2ff9246aa070d4457855018952169a88dc227076110fe88d843ea21f12dc2ac910ea95f1574a5754ff8ca24fbaa49c6790e021554a4946df8e8a1b7aa6cc3dd0785484630d871c8ad71d1c2b547b58cc21a022b5c55b22490b0e3da856a855b193c9e4823b13420b0c156869f29b248428d9c105236553f6119833897c72f8c2b28be887af0eec1eb54fb8cde1232a7cc667108153de24c86390d0d53d63318680a9e718e455e4fd78e0216dc33a8fd6a9e3108423547cf8f9e06c28b3c66f22cd53be0b294ed88561532830c70120c153ae380842b20c2152c0b8901aa9d316b431f94e4a9cf188c23554e58df619ac1198840a2e7494c5ad50ffa1fe1cb2549c2311525452e33d9172824f452c093456d8aa215b2a71c56521b553861f9850e8adb15b42d354df810204bc9f854dd84be09ac31854db838a0ec2a6cc2290971535e08793ec9ae30b3c3278d70a9ab02f42138468a9a718b415754498ca64084a248034a84705dca1154d18aa23ec2a24c3d308c5489644691d710c20acca2493da8dc31924370922489774ecc25d54cf8cde5152a63c023298d53363ad8338a99704c404681f8a927524c83b5457847a4e529f5c55528ad177e9f585dea99318dc38354c780f204c289dc6572275531604382d6a9870b3c1b154c187da0f0aa5fc2551bc10c0e181888a8aa710942a994630d6e1512a57c373295d52f61b98fd08c1b0dac18941b79116221443c901d0c1906d60da8067036d082e121820aa977198c67454b985921f82a5bc2cf0fc152d67f0832492db18d415a918d0fab25b4862430583ba46343ea8304a9674a6423154638cae518a825c2c9209547761be866b0466477241cc879107214d2a58c6f70b5e199c35854af8c961d1438d54ad9f8a2132a55c1af075d0cee1aa833b235952a617394a786ba44c2a52d0910271528e7d881831f5d52862aa8fb0a93f189413e52818aaa4a02a4ec2090641526e36291e5085e1532a4cc88b103a137aa4bc3d3078552560ba84310a99524e312903aa923199c2ec4ffd86aa08c43228ffca91f15a452c545d86fa5172a46c17729170d741a3548985b608cc19e529b843e4a6a9e9c55527a5521e1aa91aca7770d4c9dd515585b64554923523584760afc91a54859ffe45aaa41c6351081520608390d0a8ff06a40d680a102f551f607d947b84460b5aa3ccae50e0d51de35a85b51fc20c42a3ac38b2671479617491e4867741c419d5225a7de4892a39c3070d8d51c62a2818f0a9951be0bb8fae862f01140218316a8db155c7d8546b82ca3ebaa34c16527f5519e41e8f8ea8cb28ec1e48a709ef339347c384d91ef1518e2a9871ca8c3409c306545f8ad244a2a2ec66b201d508683194210a954eee9dd8866a8b7063c0c58468a37746ec807503f8ce240faa2ccf5b1e96136472053c98ce24f22a2bc0c5035551569c587e09f730d9c0bb8fb8a8a710942aa913f20c6508626884d3284218c2a28c64d0956482aa27c16522d55136255944b8842119a8dac105028646d2a24c1db04ed511e16f812f0625511620783dca7df011c02285cea44b4fbc912544381de02aa885c4c32215510644683c9101e10e2a1fc6270d8d508e2a89422a87b0b94363543b8d9a1bd4837c4c1281d152621585488417082c83754398ca6119aa1bc0410086)) (q (ReplayFast.packedGroup 6 0x18340de874b05a3187c30b869f01fa490205cc0b905a22a545518bbd0c1a337c1a785b506ba2c8c1bd839724d656945d9526b8d9e191416d906d84625332591cb230c192ef6551860d05a2337c54a85b5186246344268fc506ba2ee4929837b16452a8e1688aa31779337e361839315d20c82551ca9515460b4261fcd0b19c2095461f4c07843a087c66f4ae98b6e16ec8364aa3a4d60dac3068aa3180e2bfa551c6c306420dac322834f0c1a0a0c8168aa305a62d142558ae8a4d70dac322834f0c1a187c30b8393072e1a7c55184ab16892a8e2da8b710d9654e45a84a9585a22a541b7836b15452a56168835d2a0e183436185b70b762a541bd83210e960ebc836c2d30592084254ac2d106de2a52574c61f0c2e1d2c34f4a9585a20d3c30685b515d22acc31e8c23152a08ccab94c238712301e1648b238e960eba168c0b90c1a1b0c35a831116460a5c16782d118462a8a168c6c30c1a2c8c16482d3205a0c841cd837b059e18a48c780b905a21ad405c86c306222de459d83551aa52c8e306874b07610b462da82d117722c8c60342d18b6a3eb41ab888519ca3f140ee9253176502e62da85bb068a55ac05c83750d6a511a05cc60d0d6a0b4437886990b6a16ecab585f7068a011497886c306ea0c4c09680b885a341b4306804525e2187c2da86170b761ad42fb85f92ad61bbc168869f012642e414b506d808a4bc4306908320da03f40b09284a1071ad434b86f0a0db18342da85bb0e960d1434d956b06d20ec27d9c5b50b760114113908303ed30ae2db85b909fe0fd205cd01b0c2e16e492480b91f65300e7d6924715652fce9c6834a852f1b0c2db85bb06460a5c8ef496da5663312306cbf305e2183454586c32b6a0d146018321071225b4611d29518d5301e1a88ce492db16d41a7836f06e62bc4618896d1651300e17883452b6a56cc95185b70b6a4bc43068a8b0c4e185cace82250e861d342fd90251862309c20a929518d62fe495d955b17bd2fce36185b50b6e1ad45f98c030456427c20b86f107360e8419095a328ed300e97886c32a0a18a42da86170b761ad41b58311249a55ac80d80bb04f92fce30686170d6a2de43a1906c977b0dac5bc4b73856a2ca2591cc3103ba2bc2306c5b50b6e183404280830bf51836935860d068a56d4ad992a30b6e16d4545861f0c4e1b0c2dc86b5177a1bc4ace841706420e249a98b2316e64d44296813f263a071401495a101aa0dbc06381a70b16124a5b9d2f10e0a1b0429184fd027a406ca4a8b730abe32049568d2e964716e42da926b177a4d4c2db8a8b0d865674190838916461ad437884170c1a0d14ada92a325e218dc313861717e604f480d80bd08ce12545b986cf18d60d3c93b870897e7185c2968559249d2f6617d90d0977b49ac3068345177a31ac50f4bbd8b6e16e4ada85bb25e2570c01a813d0b6a4d4c3a68a8b0c6e189c3618617069e0e5c19081ff044a17ec20a955b0e1a223442e8833180e2ef43308bf32aaa2f625dec681177a5714611849917b12ef660184991779301e2da85b71856301c33095c58dce1752ae1c5b90b6a4d4c935860d068a2a2c30f86290d862dcc63583a1072e0c84112902d01a60aba5b9c6370c4e16d430b85b716e22dcc5a895550cc2490c5a2888d017a119c41990008c1b1b0c35a860ca4d74bc431486c30b6a185c2db85bb0d6a010cada810d252a406c1b583112ad608a405d85fb04fa105c15f926b0de1570601e821d214156fe1149333082e11b2831c5bb0b72418a591c6650cc22c8aadec397064156d6361832323be0e24ada430185b60d4c18055bb85b61d92adccc6d09b23442adbc19908c5347667a8d1d04aa3152adac225205956ce2da85b72b63022c04485faa0c74a5c83155af86ce28b2ad6c6c3053a0a6419055ab8b6a16ec13395a9844e07daad3c1dd15dd56960ee8cf4a81f503c3f253a7801a4e9aad1c2bf205956862db85b50d6a0ec4acfc6f1082e427a979c11525e556762da85b70d6a0894378959b882e17eaaccc2f905f63b924b6c22f12d9565e36d83171fd156560709593829606c283fc41320fd407e832901f2899564674e8dbb04aa3aa2ac7cecf1f0215fc7c5558d9d9e3e1c2c08f80a97f01040228efb297e3cb2ac5d1e50d8d427681186c52139561e03e80790a594166337805900a6108482c51438ca21b748a1546f8812104c2445333808a4cca1c3ca2f28de0e1a811c05500b2143a1c3c387145e408cac3958994be159c53a5587a84628baac2d3352305408e2b089d1139e408a2a7c54f2b0712a423050f3a1e6032a1c3ca2f070e15848a74775812e1dd29b3c05926cd5606210845307761232811c17706ba408aabfcf491c7e13647ab557da01e226a41ac645106914864168520aaf70d54118837d2af319ac4495433884250caabbd41f113555d620383f4aae70b6c36794ccaae31a94384543d8db61c043138431287950fe380943f0a9955be371872ca25b130c89654838b5a520a39bc73720d940a62d6863d205242123adc75b067916768ce81a8888303e42ce443b8882180421d51dba22642dc8b4500f90c24632449c893201e1a948ed500fa01e1a84449556d8c6e1c22ab5c22903ed55a617386db06b20c42ab3c4330abd55960508034a83b1c04a0e53b987120aac873813b064d4ece09e832890fb) (ReplayFast.packedGroup 6 0x4b841279547018d04ae0748c6d192e30f41158c6300a6010404f901b01ae1b04361811b24521e343d081b50256067c0498417257948a66368c6300a6010404f901b0206019c09a4d1581d231b414b85bb187a16d45ff8ced18c6014c020809f2036040c1e2826d00ce1eac3d88787194a48a464b4ca59a7e01046b695a518f5325697192f6991f072c034930898db30f462dc415192930f607380e90d821b0c62d8c3d1a26014c04f8041203631b40998d17031a067c08d4c6d80a6010404f901b18da323c6158ca5299a345405287830f4606d268acc8f18561b0c35a86c108f650fc0298041013e406c636811d052e0f1468a8d1708ae165ca1354cd991e11ec61586c30d6a1b04a1f85791a2e115ca13cf4f1f7e157a9d3d0870f064e9c05a51aba3564d229dbc3fb20a54e96a138128a5e703c4ad351b3820e1d8a85ec5b50b6e420c2fd4d6d80aa35b261ec0e701c230f26b7c153028a326a67ec051009e33f26b5c1511a59318e0748c62852f0a5c2da85b926a535a62da85b72999359e17892949acb050c8d94d398c820d5485e4d2782865422664c61f0c4e123264ac5b50b6e3252655c3fd2749325634d909e98ef0d543844c4582b24672615c055022a540a3bbc09726861ddc059480b8c4e187c2474297852e35aa189c80b26dd0a5e189829718ee06546648c2b02a635a42cc8d6e98570a5c63b81951992067c6228189195606849798d3886270a5c63b8313276e138ca9c8d69192a14146b2805107fa35ac0c481a1032a067c6558d39199231140a9803901c230ac96c876d105a1d8428f85811ace5714693556581c22e5aa9cd3b7062613f464a53b7852e31dc99a8c95992a35ac14b8c770312065465593b719914b1e0a28109258d542e3c692b8a76f051414b8c770342067c69c8c4525e703846158fed25b1477e209852c9adb043480d4ce78c4e185ca854c5f821a4c32189cd6b06261bbc6b74313862635b414b8c771ad215f46734313852e31dc1898d69031206840ca819f195634e46648c4502a6317a688c053276d33ee2db85b92ae90c4e189829718ee1b04209815f0a5a408c673829718ee067c622815f082614b427181891956010c36186b501c22e5c64a810d252a432c0d0907f1a72349c1888151044e4b2c12b8d1086270c4c6b38d6d052e31dc2bf8ce686270a5c63b831319cf06546644313862605446934cdfa10e4b5a189c31319560a5c63b81a1033e34e46228c5fa59630ae127825904ae339c66f8d1086270a5c0c48c76852f0a5c693811d043e0874688950719cd0a5ead08d671a4e05341898c95020a317c6228cfb024630ac07582971a2133ee69385b50b760bc417d82f919ce34e413881fa98bf0c4c64a81052b42359c693814d0b6a0394615812305e20bec673831923bd30ae082804d1ace349c0a6803b0b6e16e43c087870f1a414c1fb83fb1aca0fd42718136862756846b38d27029a00ec02a953918561e1c67d92f318be012c3ae87ad0626339c17d9311024632ac081801303be540c62282592b4634e2a81c5bb0b720104ab243139a4e05346158787023a1b0c35a834505e20c4c09181072b4632aa979cc2b0f0e0154693814d2a06339c02292f31956041c09182f10689540e61587872a063444ad08d6719f654e402a8d27029a00ec17d9311024632ac003801325e61d7402087ad188a09540ef55039a4e0474a838ce7262232acad693a099f703ac0748d112b3e3322615d5a11ace1ec461580eb01be540c6888c5f19f640b61118299205930aead08d672a72349c0a6803b20a601446b2840b007656846b395391a4e0534829804b18be01446b28c2b090635a46b6857b009e33ec0038d27029a16d4ae1831919ce0becadc892d0376071466455c385e24342a9cc3f708060feca9c8d68ab43568465581071a4e570c17895c6ab87568465581071a4e570cae3d5c521a1570e69382fb068a339aad0d5a11992060c6b555a19a4e053408e95c301ce038406d8d11188a317ca8380410316014c23d92f318d635b464a95a12365570e693814d2b8606c2ae2c5b50b6e084c10f8d110d3610542fd55c39a4e56e4673834505e2349c08e95b919ce541c688821f0f4a1f6c0a6832aab731e943ed95b7829a0a0610e8280ab6b16d42dd956b06d20d12930c63f24c156ae04b80b2ab4f0a7488455a585fe048a136c6270c2e09b40d184631e9d568e0c78d6aaa07359c2da85bb01d6037c07280e91a22317c6228cc9032e2ffca818d3919ce093c97045918b2214b2ad0c4e30b6e16e427484ef1ad2437c6b2559f874a35ba007c00f016554e66158d64aa0f1b0c35a95ab06264762a81c6270c2e56dc7a754cd84561a642fd47cf82a2039c15dc7cf0575316e06d80e718b531b6647810d18d952b635a86f102be4a126abc66123ad331e6ab8cc6a8ef16d42db86b52b3d4ede02185bb0b72029c0878034a71b036c066c0cd2577425495cc7a103614ace5918bb92a062de2956c2550e1d49ae95c8c6895471b445514d15ab7234525f9cc2f2b4e2dda306c6290d862fca05cc60d01721ad49db50a7a31a52b49294cdf8b6a16ecad44c3b99da30ec21b8ce6977b32fc1298cc49647429c1ab835516752ba66218d39086e34fa551c63d2a712a5665e8cc105ee331205cc60d01722a543618ae907320c8254ac0b925e2)))) (q (q (q (ReplayFast.packedGroup 6 0x10161858863116e1b343228939110a3e5401b8863010201fc0418085115a017c0ee90650f96232a1b2c365080a07142a89436880b011402080431b4a011c714807f010a38c4716874b0aaa12f4715843711650d961b28043008a14f47164365808601144d28e2e86831934187430b91b20c2c28688ca86170d941af87430dae1c5c32b88b306ca0d7c3ea86d70a9e22dc3a1905d22660f2418588d3116e00dc38f840503ba24ac1a0828f1251101645b83c90de50c2e3a186d706be1c5c32b905d089a0cd447e830a86cb33fc1b28947090a247c20288ed03ba1d0c45b8045008e1c54309893a99ff33fc46c4d15913620cca7a4cff99fe19f436b850d0102020c042854f22f614b442485fa99ff0dcc20286d719fe41744848317116e011402386d70e861c5c82e8657126a258c1a881dd07923b8a67fc9bd0a1a1b5c82e89ba91fb23bc33e807f008e021447e84bd09323dd2652c045008e327632985ce93a7198c34149cf9f5a42dc7d249cb806e198c333899d0bce26624dec9bd0bde272a4e4c04d1a4d270636590e0936f198c31b927e934b020c040807f010a017a4c2c31712410c2e4a2830b121125a61e481dd1ddd24e67d6870906aa247a487c04d21dd24360ee93da920f1aa482648f1893249da467c5ad2131228e12b8ed4889b0d6c22648718c6e1c323f6ce9905fe3aaa01bd0d7006d0ac60c78fae806f00dc4318985080a24343a1850d138224e40ee82b11f6a273c28689c100fe011402380850aba156c4b484bd136e0f2424c8eec856314344e08045008e192c158855d0c2625a22abc5571f691f561228870806f2614431893913a600dc4e087d50c8a0d5c36a87090577403c44642b98082011c15d403792721f543228357049e1b5400e80470bde50d44e786530bc625a44e486610e1222344458833103a19144518041006e01148eb868105660adc15c84950932125c4db81c50e9a15b4ac889a52142130c0a5815309bd1f56486877186de11321c0c7710fda0e021b2c9410a1a251a185c36506151ebe322906c8e8f16b442f87bd21891cfe36890e48a9f156c3a390e88723255c2b28952868324e4495856512510ac639f9124854746341a887d480c3194c36c93ee80bf0184049856107224cc402f88e10dee19ec21588b7068204fc45d85670dca1304462854f11661ebc46588cf05620a8a467c01f0ac20fd424484b10bf50ac62d682b1041e401c426876505b20b6c194838f115d1ebe33d87af0f97178c46747af8a1a2364321801f0ba2199c1fa8489092a12c4469834da4ee444a1a0d46d11b23ebc0b28fb1099622dc2158041008a15841a088af294251c44598317222622b444282db06a63f1419e82312a7a22921a0d37f071e0d041a646dd8db60b7ca0e454f8082011c2a7469187923e92226c2bf0cf1017e2268561072201840498389117e017c020804711c223642b288c50d2222bc122906724d205940c788b72a5e560c4594691916e212446786e30b5e236437c84c30562196446986370e0e222c43c82d905b6541445646598e9e12c429191148b8f18dc81a444d8ac20e440308093117e017c4708565089a2312286c6dd29fd12161bb8316889b148c8bd440586f20c2a1ebc4b122290c5e36d82df062d0c2e11d865925b50aee254855908c10ac636a82a390c622b2030c56107220184470406380ae014c31786230561018602c805300aa15847e3842b00c223042b2850d1191018645e85691181017e47088bf0ad222ea003c04f1cee398415180070c9a194c02e405b81e251ea003c2a31cee001c32483d700c239ec0278e6100be0a8c00386491fc2396c02d8dad086e23c412a86931cc901861518691000f012c6f28e77090a018402f805b1b5a001c151804b1bca013c73082250b8a171c73a8e5b086e23c412a8e6501e20b5a030c04f1cc2017473b405f8546013c730805f1ced016e151804f1cc239dc02d805f8c9e195402ec225081617742fd405b80963794151861d0c2a327c64e8f4f089a39fa003c00700be36b2003c05d049e016c0258de5009e398414c8e65000e018412a8e5b25260bc41858e6b21a2386202fc05b034639fa02ec05b0546012c6f2805d1b5a03b404f8275120e031a02ec04b1bca013c73082991cca0a0c00280610f95016e0278e610096379414c8e65050600140308e6f080a016c3e58dac80b70aec72b804f1cc2012c6f282991cca101414182a300b6017402f8063120e3d3c13981911cb6386417f87ae920f013c730820f07220a8c028865b121e407c48342bb809e39840258de50532399415d84058546012c6f2804f1cc2093c12982571cb636b47f086531e9d0aee0258de5009e398414c8e650506017402f806105750f5e73a840507ad121623b8e7a8547012c6f282a301a212140258de51cee327c64e847e890b0a8c044804f1cc239dc0e985dd04210a8e73b82a3193e012c6f28c9d090a02aa151c04b1bca013c7308e77193e3274151847e98f748ec8f5931098db088c1cc832698c721849394c3d8c7e4a0a136d20d1995019e61e806718b6362a095d35b10a1019e61e80e900ce035c14b83c50b6a16ec0208bff18da318c1368ced00a6027c8168d3f203633fc0818d15245204ac6b68ca518f61e2417f87df261e34a2914c5bb0b6a2ffc6768297078a189c30b92a518f6) (ReplayFast.packedGroup 6 0x641a4886300fe00dc04182d70082011402188e90e863b5c6e58259062d010e03f8019006e020c16b8349008601143a18ed70a1b38d41b6c2fb1e250d6e1b98348861f01fc01b808305ae143402289bb120224c415a87431dae0c3c18bc3731e310c3e021804104b20bfc6d3407585ee0db200cc3170032218c49b80750cfa011402389bd0e9607741878ef10c9a25941e48980862f0c5c03a80410e8a0d6c33c825506e6374a33cc075062e1d141bcc35b008a0dcc774435b8082011486a4317862e0d6c1a4874506da010c022837785ee0be4718436d8086011476f82ff1c750d6e1a486df11590d2600c88d8862f19f400c82b9062e26f21a0c2db23b90c5e00c82b910c624dc00e8075045e4314185c7bf0ffe463215cc37324f908fe1b3927c80eb01d400c8041008a49f4427890a80eb006403a890b0c9e0d0203ac37906ee0d3c00e88e906be23b416d91dd0dc6179c482401d803a00dc00c891d06da0c5c00ec037122e00dc48880370032247400e88e700c31b5c7e1401d806e006448e850d1232011402381dd0e863bc41e487151229006601b806100ea08fc00c88e7057224447d6888d10c2007200cc061061600643318349056a475a1a4c06100ea08fc452407580c20c2c00c863706920d6c431867900ea23b233cc01900c20c2c331836f0cb618dc0208045008e09dca0482b308ce125480b94c886cb0d4c21a435b806e0d6c431891086b700dc00c891326f6223441980610692239c32d86370cc60104022804706b60acc343849508ce0dbca04435b86de19e21a4c037049e0d2448b8913290e223443088631222007600e918d12310076030801d008e194ca1a434980c20c2c00c86370cc60ad4431901912710c2e36486cd0d9632944ba423f8082011411f835b1dcd0186459830b00c222da185c03711520c2c00c8637008601041b28863115e0df421a93c3069e248c49581c506920694a998928886b0df44494365803218dc21a430b803218dc01b830b06ca245421ac93b06fa224c9e1834f13090d9601b88a910c6006431b866309320c2c1b29113111a20cc34382b50d9a0acc0208045086a23b41b78276886b006431b8041008a0df44498075069e09da1b2c0190c6e00dc48b893d06fa224c9e1834f062e248a185c8b7116601868898885203a0d9200fc6e50615006600c88ba80370d5c32185ad03ba006c7d28fad111a1f0400f884080371ffc4458fac803317bc0308037122e22fc03088f3117e0064030801b12ea018421a8357124510d6117866b0ee2018437b90852052223443086e1086a3e9449146e1a10a22343e08771045e19ac37b90290836190c12e81dd291a24a203aca9d2159007e21a825c8037018400d401980c222fc3b8843300320ae400dc037122e23cc4ba8d391279006603a801b0032007c37048bf808201141b7884e8ee301843b888bb80c225f2449c2332af11f561aa88928ee30104023940112990c2e2b3872480c31c1401b80450d9a01842f7874b061e1934431877112ba0c2c48a89211ffa0d5c0ee911f12751dc643187050e960c3c32780470bde010c3b888e91202476c1e48e4505f63ce23b8c5ef0e0a1d2c187861d0d9a00dcaaa89191ffa2504379c35d231d0d96a46835d068e51a445f406186ca22147e2888d10c200dc48d8863126a11344a2914112124634431893500c20d944428fc5006e246c22689452282242424289bb006e0074041866d0c27178c108444d86fa46121b2d113227a01821a4c043008207142a881ac86831d2c187430b8c9a193c47742b98db626c201bc863006e1dc44524037861600dc37186e506ca0ae44c6884913590ae615c861286170c2c4568613068210cc1a488b7006e1bdc040807f01060214379899d089a130c7d6888b110a233c80e82db128a017ca2790668de722b4041808100fe021418580370cc622dc366864506ae017c93f46138c2626941b2830b116e00dc894945f0dc6451c4ab895112be1d341c486f28f971b3432190fd1f1d184e4d2834912a60d244e5838906ca264c3a6830b116e00dc88988851f2a419439289990dca54b4932898a880b41341c8d00b29910d961a4830b0e0a00dc2bc8365080a15944ce83910682157a202c365006e0c2c1a488b70082011c2029401133a517ca8e898f0dc62124541440586ca00dc185857906921c1445b855f072254748a386e312c6179c4af439186ca0d244ce89a10e960b24a5f88f886830c2c382874b06810d9601b830b116e54c44428f952a42223441986370cc615e41a483650d0212641c8895120ca21244af436588420c2c45b9531111a2184020804706ca119c32d865310c622b4452918d11950d9601b830b116e54c444688330c6e1254a7a4349916e0c2c36680370c2653244428f9506ca0d2446294a12a4222ea1a4c771114a00dc4318349061622dc366861329920d94462807f010a19f425e888d0f8218dc33186f7008a011c20288ad116622bc1a88499046209747768ceb086a21021b2c365008201142bc874d038a154477d8de11d9e03840a581bb2b723d12379c5232a5a1bc2309c7710692234c3a582c90c2622940208045080a52fc6e18ed70336095c77446139846234a242c3c9139d1136030874b089901864dd806112c5113618587050bde0c3c326895c86cb0d243b88365114a)) (q (ReplayFast.packedGroup 6 0x2c9633591a3138f179c59242458aca227473a8e6b145a1c0c2bc852f1cee17f43318a8324fa157c73d90bf138e0914306938e9cf71594a424e778aca1caa73ac6672add39ae2b2889d0fd2461c7354e6f964252e42af4e6b8aca227439542f58b5a0bfc17a93f70b85399639d85749caf158472b838b229d395e2b28e57150d398619283111cb70884a154e578aca158c2b0842d14c539167de93428147028c0634e2f8912105491f4c47882a12f2216c673286240c41f9820d044a1aac4be842d226a124c20a80f3188e024a355d031044a08341f9867328621aac28394e1027a056c4a28d27092538ae7fd848c9c530ad49f94e198df252426d2c039007a00fc01d8e2d1b4a11747144e07838206f46754d6d8c6e46f4a90443f807200fc20d8639087e35b26f2c2ef128936fe07b82d69b5b1d34378411182224fb26d3c6cd0b8d362e36c874d24c935d61bd83a89adb130ca124d3f821205aa69cc0e7258d34a697082ff0f621e1c18b4019803252b2693c01920fd183600c860c99ff00648314ceb80324a12673c019287932ae00c9366994b0064ac54c7b80324ee2355c0190d5531de00c94ea980700648b345df8032177a5fec01928912fc600c91e4953b0064a4d49cb803250824dec01928a526ee00c925e82f300640bc49b180324fc24d6c01927b112e600c84b8934b00649e849438032250a4d0c019265d267600c8f1685cb00641724999803241da259c0190965264e00c8f90931f006494b498d80324a1a4c5c0192491261e00c924a930b00648ea4981803246924bec019219d25d600c90e692cb00648574963803243224afc01921a5257600c90ca92af00648464953803242ea4a8c0192161253600c9080911300644444947803241f24a2c019206d250600c9020927b006480d487b803221ea49dc0191fa500d600c803481270064049493984ae094c6df49379ba6095477449358032104c83a4931828e04d20f8c09108a64c7c0f883dc9257100c5fe48bf80a222fa494c6f92259248e07093a680371bd400d492180a232aa170c2e12b2d247e1a99572923b1bd481448378aca20da48dc70320bd246620a90bc854708c415143018d9e0c0248bc64518ed245636895428c7f18fca8649138c7e46a218bc143062d244608392e892170fe49aa405b8532016a484c4cd2981241636d944692031b6c93648fd8db64932188c6db0621001e02680068b971b6c2e548f98ca6524a234c64d08d106de37c81b691ef1b8ca5848f384864f92477c66f271523b695a8fda91d31b3c9dd48e78032105c115908091b34efc2bf9428862f04140914005886e4e8c3b680b5000a004418b48d3918a23362ee83c091974c0c8fd48c58db64a7245fc0e9276d22de21b87269167050c08284ef0ef64b4a352c61d0e2d180e3ab87e305b6491c301833886c3006436d8361288e49347f38fe9027d16fe029805909162394459857700b2014c215848d0cde197c9d488c9117a22ac46a86e52a42226c44b88330eae495445a88b711ba16fc36486a528c60d3c8ee8fb9116116fe215805300b222bc246865f0cde2354a90889b1066495445a8463078a218445f85bf119922fe02c80530856123433788d52a42225c3ab88b72286237245bd531117122ce472805300b222bc24585611f6222dc45a88c11166237486d901320ca1c94468865f28611c7636b871c916f01640298421091a19cc4578fb1116e239245dd06511a122de46488c111a222e4371951d11ba22ce3a19124915f185430d848c915b54c4805952091531f84255864d084219bc2dc85b7052e4d441e28489091a50049468ce725ba0a7430785592389229600c87e1045612ac33784211f461224a2a80f11fa61ad4360852721721422449c1cb18f50c5636d831490c7424c28f48578db64a52243c487270d214e00c8ff12079213e2778b968f7f03c4884842126251dee3bd8805019600441f0477187fe00fc07481510eb91d1e07080e91bb11d068a9857686ff04d4a09837e8e670c9c8bc83228e4f03849a4413984320cc49728138878f18ec11782b504b50c165f881dd0da61904178824f130e0cd416d823106a24634151830510a6213442b87ff029a087c7e287c311160cf4aa8825d020e47dc3b1878707ee1dbc9a48433078e0f74370837318062fe2370d25d1dc51b7e0a481471e7d1ab60c18181022a311494580a726fe3ec40bd4687829204da33cc27704fa073c0fc4669803208ac049442780323f32145ce0705163c2a1bcc6cd21fa4f8a1adc02d084e5354957846a869300e4070932a862f00fc21b83ff2221021630a862504fd020e317846681030ad49e7407f8d9e532200cc01900ea0214041808100fe2382187c38b0e6501d61c580478cee1cca022d25303ba3f146ba40438dea08bc334801a80833c646e582591dad00de3208746803b1b5c3a090ea80330d2403088630692006400e866b061e00dc0208043121218d43a18045008e0d7c476837d04660d0443387270d5a1b94371907310d2106447b8905113e54eca7a8561092a44d2023c6d7008e1c5c18b8f4a808b01141a48743003a0064431803700ea0102022c34900861d0c36b801d0032218c1878045008e3bc41ad8717062f195c47783c911e5010e00e801910c600dc0208349061e07743a18378808324d415a88e8806f) (ReplayFast.packedGroup 6 0x207c2d681dd15ea198c3f38b35079245a4489884d10be094492d86e0966b156c5c54af5971e156c5c1481f8d0a1a4432889c70e861b5c7e88b8d161e153c5d347e78aca55f4a9d4691938e0a3c92987e9107a1f9c11882db0ca21b5c3a187170c66186c30a8fd121ba0ae440f854f10c21c7c20d86f915ea1b542618f8f11ee15a4348856117f6306c1f98e2e95eb2f945f486632905207e9299073113e2c3c2b2953b008a2fb2342c6510d0a207c03087431fa22fcc4f4481f8dae15942a7806113cd1a1603089f100c21d0c7e889e90ca21b5c38b86150e621584aa0806113c10a3e5e8806113b630941af865117a2271c36b87430e2e18cc30a87191fa2437415c8061051e2d345b6855b16ca2c3c5ee87310ac25502147c65117a21d0c7e886d7051e1a142a78b608d0b2f4436b86850a9e2d1a342c4c30da20f24a0f881f09ba14448bd428f8ca22f444e386d70e861c5c30a8fd10d0a2cd45968b0f051e2cec2b087308d0b194420d86f917a2271c3a18fd104621a143318b0f0aca2d24a9d948311351a165e887431fa2285c3a186d70ca2126420d86f917a21c5c31986150d0a2bd486b8a1e95eb2bfc57a87310ac20a3a342c5ad04620ad4332885f10d21a12328c6d70a9e1b5c3a190dd17a2271c3288a0c9b930d7c1824c1595ae30548538ba2984b2f445094bf3aa8227825eecdbd184a2f746178bf31e2d2b362b48acc96ab186c30a805300b2124a5a9cb550aca159c5a94b5596b215a45aa4dc196d22d7c2b18b569b7b1b4436a8b709aeb523c53248a39ba2228c12982591b91228e4518dc097ab3e247c14bd1a2ee1d0c7e880610dae1c645e890f1032a3ce401983b1044e3f8447e85570e2e185c30a82b90dfa2f5491e841709aa13dc2364bd58e8645725e8c2e32ad52ebe045809105ad2e0e5d78ba323162ea45578b3717062b260ee8f16860b2d44564830517252f165e28a6f0ac6298a5e2c5670aca295a5e0c57f0afa3df24e3c7430dae0dec38b86151fa20ae46ba9107138e08aca1885fa8e6f00fc01e80391b7919460308651112e1f8c39b925313bd1cde030873706be2a9251ec1af0b0d1cde328889b10c21d0c1af918d297a2e02328cbc10ca20d7c03a8b868ca30ae45208fb924a63f145e0863b0ca2429c3a187368ca3440c51e86d70ca12f067dc82b917aa494c7e28bc1179a18ec5e2903317952f1688185e317912f069298fc50572155c5e08bc50aca39d454185e317a22f0e32091029783494c7e2863b2a7640cc2b28bc32206178c5e04bd58aae28ec15c835f17062df42b2953a8e6f52f45ea46518ca21cda7dcc06113bd3ed6048808d0a593cc644c8e749dc30a942388630915318043518534914b229445494ce9c7b3b8479882fb1c793e963a683aa9f47484c7f089909f230df447441c98dae44ea0e3c1c9038e33aa79fc21f2141339e2178ce69e73446c0fb49c78e86271c1d446a58cca217a1afc35f0e861b5c3524f178986106c1e4916922b63c5c42a857b102210e278bc3c921c645a2352c6a524e13c2e047914c87230e44a904ef186d643c2777c2db119d2c7e3338663163d3bb612a92d89dc710441df83d89dab152c08981309d5703849634bd9820e2f6274cc03901c6414a73dc04d275a0ff48764e778292147c8598686907303949a4460386a6180a355c4cb0ae61aaa302c6090c0a20e2737d34b086e48824c0c057039a26b21b0c5b50db21b1a170c6e31cde23441b082e115090d8617386d712ca49c2170c6e31cde0b848a089eb0cda0e0c46882e706ba0d844c08a1925261b641ab8ee103ba29ea737c6e50dc62972735c2450aca449a587c2450aca519a170c6e50dc60b9c1bd909b05c21b5c52e836713010b86390837b0dca1b8c3369141150a27ac1708a830bde1d2c53d8fe12ad2448450c42e185ce426c5428a5d161e28641ac82e0961f45044f582e7161e529c5014b0f9f5a22344198637056a1a0a581c565048a1ca4395883d23351c6e01d814b01ce1d52325c37d235d09162b2889d0e52159444e872b0aca1c6c44e8e752a76192c1228a830dca2c3a38dc565113a54ec32582450cd62812325c89d111e15948cb4245848a159444e8e750bce2a12122c7450c9609142b2889d1cea1fa438d834f0c16179cad749c78e861b5c37888e7075509162b2889d2a76271c15c824514a1271e2b2889d2a76223c5818e6b0e521cac35085fd0cd61c1c4e385e71092302a735c565113a4682581c565113a1cac44e888f0aca17f458191950e512c0e2b2889d1cea2a12122c565113a1cac3358e6b111e2c0c1228e750af214bc93e874b0bce39ba735c565113a1ca444e86e50aca54ec73a8a830e5619ac5028b0f9092297a581d51b0bfa490a122c88f069e45f412281650aca227473a87e90c161ca439586e516062c3c592c5e714592c3e2b2953b20ce2c941af90be960719ac2b2953b1cea2a0c73d8e77160509162b28e6b048a0d745874e7b8aca54ec3958b2586ce2c92587c89d1cea28b4a9d87290e561b9458785e71ced2c3e33585e716050916735889d048a1594a9d87290e561b942fe866b1cf62c3c74c8b9b10922c1274cce9924fa2c0a74cd27d1cef21245cc4b0f8cbe19ac592937f0e0650c42db8b0f0cae3f7493e824904961c0c58a86d712fa464a587c56524fa2c3caa085e31401))) (q (q (ReplayFast.packedGroup 6 0x314a6acd50b258532160a58c849a9f0514a5281b0929303ac4a44d479fd6425c9a14d41812e3fac06687a3056a4ac2698c21d05f604a2695c051009e397a68cc7ad03c5312e02b822301251fb63f682f905f63a6a5eac0db18952f065e08bd499a7039406c8e08999f03940748dba98eb03a463a4cb7829a052c0a18e5299670cdc78d468580a61a12657cdf723c2372a64fcc9f01c203a46e34c9f9b6a039475141c3838637ac06c8db49933326464f80e501be367264fcdb701b237b264cc0e101d2036c6d04c8582a2051470b4c7d80a603b40494c7581b63822629d1cd239237d2625c14b1fde06c2345cf270b023c8a0e1c0e101b6367a0dfc1bf0386024a344c68b0bfa1a22080d4f109790346068810096a70ec40b08c74929303746f648b781ba038c6ce4839a576032a3fdc14b27491e169b1813e8ee341440d846ff81f212f237ec7830ee11426084955682530534917812885fb41a48b0400b829602948d9878700161fec1e541258e021bf42bc8e6b16a6049417e857d0afe1e146bc8c7d033e0624204815f0abe14b46258caf0866138c27f872719321db40848791258504965a981251a6215fc695412596a615e409282fd0afe1e1437f81a3031e142237fc11d0e021bfc35f8d4121e20be44a445098afe312c07087010af21e1437e8caf0a12559c9a4450982963fb217ecb530a123df46c085810dde3632092cb53029639ac2718c851b0203a42c08d8d1b2213fc64f8105024a353c17c933c824b04140a581a3031e314c65b8099026e1e746b2878f05fa421c3c188b71072422c0924c8589c61c0437e85790afa15fc3c28d7909fe32645658d650f1e0be48438d410346063c6258caf0abe03849b24b538a123df466786ef19a525265a98dc08f0b15fc6be45098a121c0437f85790ca214246ac85791966324c4a48d8d086636440c181950332066c65b8c8518a6474408380e5013202d43b6878525d234c2659cd910e0218ac30c86fd0abe06642334c9382c24d324a4c7010dfa15e42af894898eb070404949499b2215ec6c445098a120dec315862109120f7c89a839d072a0e644a487011b3615948e18a6892931bfc35f862d0c321c0c37e8d971aaa06540cc90f1192514263158621091e12246ac86bf0a1225242bd8c7519660c8a649c27d256531d637f8703146525262848d5918ea34c46cd83a51a32087c07586ff0e06252c4a4874b176e12743778d8d02aa3fda63acd631b22366c1d18d4f066e060c65b45098c561884247848907be0fac89a86bd204635642848d6318ea0df407786bf192607fc80f8a03064608140ac809299271afc1904c758d7e1c0c51693bd203d142607786bd2046138c38087030dfa15e42bd8565218629a45138cb30a1205846558d47192640cc6b08897032a180c6b28c749a8f1c043818a270c5a18841be89fd040a31ea659c4ff1aba3624356819b19660cdc6a34d598e0218ac31087031b023edc2b28fb9144e12242478d85073a35f47c48d589f731afc7dc4fb78dfe1c0c7db8a329f733ee41914fb79f6e35647dcc39d1b093ede3158621091e12241bd86bf1afa0c8c7c4cd810e021bfc5e284ff1af21ab40cd8caf066e47427becd8519ba15fc6cd480d87fe203278bc6ff0e0215da77fc3ff076a39ba66cc6170c4e119a669ccd90af6334a76cd3c10efe242a735c6210c561222612d2950db63092717c6db06121b1a6f2c2692511374677f82171e25372617c82ff1db112460a895c087cf13b4906849107cd259617389649aeb130c735491b870a44c448d82ed1bc9349e0e685ce984b13e499d401598f2136400680151cdd24de0ca81930e3100161ff80048083010486a89368d4b08cc3524bfb881a12f25f9c5f30bea024a19cc35504621914ab8833890cb148c4324bed8d9e41e25eec23b0b6a19543184bd1a2d63ffc8d647d584621f5255cc36f15712e7e36d947297131914abd41e580a6349a007c3170f0e1dbc3d881e703ca01a40074b8387f64cda5b6c1cf03e92cd601480d495eb17349c9932295a701349c280cb00021d5240bc3ff102e12823b9c7f70ee52b360e685db00ae10442e68fe129ba25049944acb820a4b0a4e3d23924f5244e0b0852c90bf1bd48aa481f811a5312408c5132a42159c7db47e7942a28a44f390a714e11d0e38f8731159a2b52398c7310aca159c565473195b6158c56946e184aa224a348c5811d211a160788092808f011c2bb4651978a35d453c45579d5a3d042c08f3c8a9f173492e406186e6018221dc0ef01e20eba21cc4210ce612321afc37d13f10c3e1bd94aa85731b8c494428f80ae089404940618aae0182128c22b05ad018612887431fa2299c7e7830f04a20a3c3288bd1138e1b5c3a187170c660ae403081dd008a0d7c36b87170c661c647e890dd15ea2e245cf83c922d2126442a87ff102221b421c843b0c12496c8358f4a861f094403089e484a30d7c3a18fd1061e28ac34289c7051e494c3f4883d061e094432886d70e861c5c30a8fd115021cc42b08f8f14990c3e342828f138e1b5c3a187170c6601141288bd10dae1d0c38b86151fa201842a7830f1b91153e342828f03ba1b4c12886510dae1d0c38b86330c2a456c78b85610e62153c5d642518d0a194420d86f9051e2f444e386d70e861c5c31987191fa2437415c80610d22) (ReplayFast.packedGroup 6 0x1f9a15bd3a909f650ca007c5f50dde149c20b81170342068c0c7800f03ca10cc256809300aa033e642877e801f045c2ae81a30ca617d42de84330dda149c20b842108ce17341e9800f00aa13f427f80930912122c06786211de9003e08b818f034606843778c850efe0adc7128ead1b763a74ac8800f1cb10ade293841700a6024c06784f7082e149c0298093019e045c0d180d1193e063c0d086ed0dde138c2868e490cfe0adc27a862518ae32ec6448ea3194118960298ca4856f138c28683c50aea0d3c28884890a1e189431084bf24c62e7c1ae870d1c56222c367881d09ba406c15b89e089ef014c08b81a3193e063c37686ef09c613ec27b8ca5197604945cb8ca08eff070c6578e5f201d1dee428877b0f250ac6158855e81971dfc065502388ba4d3a80fc7a10f461e3484391ef026d39ae7d78e6a9e4705140848d589d475594428849920453a7e428908f26913a5e08492c2953b525454e4e399f6e0c025ecc4f909fe0f0c77a47eb856a2aca370cc2717562d9c3f58c20822f1bbc6ca8116872b3cb46f08e4d1d2e3bec7a286e11e21062eac78a3a822f1bbc2928527022e0ebc0c58055032606040e08093042608a45ec418b822e1bbc1d785270a4a0704751411786d60e540c586ef09c6365c7678f230dda045c0888e390f421e3472688511d0138a65f883229b37036c0d9400581ca001246cc0e911b10d6e05e835a86270fec189477582961dd2495c5811255112e16f844a99931594a474af58c7638a24e5c21523d1202e664880a921308a457a4853881a4dca3e6c2152755108e21194968ce319bc3e64429885224221c7d20710a5049e01d8126855b19c41564179871e05e24d2c3751349266632a899886270394189477581c21dd24dec701139526ee38089bc8c571b6c4dd418b83160a063778d948317149c33e8fb10dde062c31580f308fa0794748836b06ba4a54a9284331b2e3cb47a28e4d1d2e3a7c0a681971bc2038c9a4876d0fb60a041148efa8c57062c27f84fd0dde14943158d9a97b33d147268e9717b23bea6cdc67d1b36065c9cb84331ab9366e08b83ae83171bbc7d8852706d60d740c581e508f611dc28786b70d7a133c08895230452366a74fc0f3075e069c22c8ed282733a047a281470271062e37784e30316064c0cb901e831738447408e9f1d9e062c8e98e96a02f230445c88d10dc644a279ec6bf064536066c08a70930f261c012928e8a1b3b5c28690169deb015427c8ca49d3f070c74f4e499c923cf477a95b92b253c8e07380e91e4518ae310862b092540de2568092a06b1c343669498a05308a40ec5023a11e1c9a810d3f5253213342874b9f973e0c5436291e305c9407e6f08e4d1c22407c74041399e8a3a0409c8f10a03f39144284e9f9d9e3a7c796501b9a9e367c73650179cce359471a4e39ab2606c40a88e38a02b062c08040c7a416486430c80c69f6f087c6cf4e5f9cbe3edc0d8500f9bde47846dd4d9b9c9a3d147968e971b363bea6e3c0e5235518963128dc72ab93a8e14783269abb3a8c70845c1a82217023a1c7430e622b8a225cd5d22390aa653f8a8114560d9450042a5878a0a5c15482a508953ffe808901513a518966e3827b0c4a12227fec5b90b6e189c30f91169ff74a4c88e83209cd305440a28e689b67094c12b8db29c5b0d5c1a88b8488c310e42304dff9c7e38e417b8e2c9bab37fc8f08dd49fdf18d431d89e89c57287c4ed8a1d14162e244f944618842486471584609de73bcc7234fe981e644227eec1eb0b9d3f6e06f80eb1bed3f4e07080b49dc300b41ec4ed39dc202aa5cfcb9f077e480a45bc21d04323b4a0e1c8b703853f3e20d83789d3f3a7c7404fcd8296054471d4fc3945a2a7c54893c315d53cee06d80e11b453bce79d8d311de53ef61b781ac9f7327945098a27214e299a7dbc7a10f46425484391cb0e4e368a7c4ca1d13b60d5450542179d7e36ec7548e83042e203260fcbab008a307a4afc6b50d861b044af48b781ce22da7bec65b04f93c6e0a281511cd9314e30a94e69293314c4a44ea3a3c23782334c0f70cd13a7e0a28de11a82384274dc21f20a93a4620984bc9cd701842af4e5f9bd235046d84e53812e20e2728cec71cfa4b1c7484e2383e62642183c307223923b621584210abd031e23092270842103c47683bb0911028605080c6810718740414e218a7a157a70fc463033e336270bc2e903a60c82231c6170c4e118a6b1c6c30d82358a70ac23d10f535fe17290f0800f1274003422b84561a12664cd7f199137d6130826f0c6137b630d9150996f1854a4f4c85990a32da6f5c231259909ce4a2848c84c709cc1314dc78c3650ba6e0c9dd06a627ba3f6c7ed1c3e388417b8e229b6f0dbc4ab83a69b6b18dc31d94f29b4318dc93b86cf2ad9367e0a8933e9b3b47641138267223a1b1a6bec02b1af936261b783a6993f327c6c44d9b843e2f6265bccb71c2a051c7104d8d809e01347284c9f81ce327a6c4cc9f01d6038c6db400781d215fc00390549b0b00b49fe400f85f6003a6c0c9ff142a29dc9e289e69afb00bc0bd46399afa28ec50a8a2913fe29dc31c93c29afb12644fb8a21141a23a45214d79813620e210bc21f042e3a7a24bc49d092e28ea6b1c11b12793586247848b08520fd2695c04d1a55314e0738c529abb01ec5f849499292)) (q (ReplayFast.packedGroup 6 0x1c1a78511015e2d345628bf5171e1b3c16d864504621d6c21a870902ca2c4c447924507121d645f18a3d075d02be0c5835d06de0dac003834f0a2202bc8be8885111e3e547e287592942060414f837b075e06bc0cd81970b0e1584063429f960645cc56b418197461594581830f0b0d02be003811680370d741b7836b00c2149c1a78511092a02bc14f82b70a1a179c15884b5072a17bc0c082b9168e2b045dd8b8b17ca2f9c118866700350ae62ba82b9153627a456e8ad505b616b484286e31252222a15cc6f70c8a08c48d6888d1116203c15c8589181e306c20d85af29f1162624283c9208e2d6215ccb3d17922efc5e582db0b5a0ae20c0c1811e5a16244b78cea8b1345f444787590b12039c7db8f448b0b2cf45e490411f8a11346118b0a8aeb2dfc5998aad090a2e9a286c2b7015e0a7c24a835d06de0dac03085110bce0ac41ca85ef288a143455e8ac715c227a42ba8ad88a1b01842868b6718262f3c5f58bab18420b6c36a841b0986191c11888f68a1b018452980610936185428681af21861614423902714863e3c536461596862d745b785758aca442a286c23100c20b6c36a850d17a6305c61486470836130c47b450da1f201845e38bd72afa15948448e7489372e942b2919917490ade057829f00c2149c2928395056d11565c38b3b156612145d9439585623ec215bc49506ba0dbc1b5834f056e17bc1828395157e2b6c4f4864308365104842439586de0dac1ae8305069e46b4446880f072a29142428a80872b2d145af8b710792411a15bc06106de0dac5ef8b7918322fe46138af113ae191c36a84b5012617d45648c30853f12541ae836f06d601842928007069e144425e93970dfe035c1588fb10316045c55d829f056e30445b28be915be2f3436782db1f5a1f2c3d7888b0e46364c49442b783023cb46f08ecf0e1a2d6c56b825511161f4c71c429f974606045d4418b800e2a2a057c7e1015d06062b281810316211435186a12255062e44381818aca160a09cc231123d045e0308a88815f0dbc1b585270dda045c057854f24ba194c2108986815f045c2938525015e06040e0819703260a3c1ca40af822e0d741b7836b00c2149c003834f075e0dec09c80af0bea178c5418fb106f612b4812897f135e267c4e889cd0cce546a09cc6ed193a0dec003834f015f3ec405741178dda0d741b7836b00c2149c2928007069e1154227819b0aaa0ebc1bd80af0bea4a3c0129036815f02bc08b813915ca1c344428f95160630545ad4139976a30b45ba90a715d9045e5bb8c2f176e429c57740af97522d9456f90a71839001e00380af074219f4a3b40af86e6045c057836f0cfa001c02d83a107260e7c09c8f4f05623b3c7a28f111bc21d1c0a8804f043200e40c58f811d9e563c24b90a082730dbc33e800700b60e4c09c818b89fa0c9a09cc00707420e4c1b7867d00b610ec0298139018e4c6496f931708120a5463d41398cfa001c02d81a3064e108427f8489053e48cc5d782d701aa17d477040af815e045c003839f0742138c158813909fa3e047678e8101d2353a09cc2b11f62122c27f958f1f02062c53b8a4b14ca126c7678e81260a54ba057c36f000e19f408b8421056e207c5d7839f0742138c2ba84fd09f622bc246850d015e03dc0d18c4b027102be219920b201e068478d80ae8aeb0dbc003867d022e108415b8baf103e10cc1cf836b0742138c245848f00b213fc30a86210a1a556c7cb81110cd23214057455d899651c210bc0db258d02be64c80af042d1436311861528b513de31b901910e113d631b904e888b132c2129470822f001c1c98117082603fc19385271895045e003815b00aa109a003c6ef022e063c33e8117000e4a8c20b95b3051e16d430f95bf0342068c6998d0719ea32e46438d1d1125001e08b819b000d10e61fd812a87a7026c46c437581e63a42183c3b507f20f92154d091159502be05781b081a315fc0d940cf845209c418340af8f421e8c3c69087015e4dbc80f8de6815f36a44288dae800f045c0c78006801f3ebc2af4007800e39ac08b4007800e105c293800f015e015481b40af800e003c33e8417022e063c0d0921b0866149c0f286ef019d003e08b8007089e19f420b921b0342063c22284550dda1bbc1148225001e0aa427f84fd17b203449cf80ae8553342465d8c891a6a33dc42d889281a34c6c0548bd8801f1bbc33e8007022e105c90d81a1031e11542198c850efe0224377847b08fa11dc28786bd1da60eba003c00f082e19f400385fb01a213f48b140d1800e003c33e84170bf6045c0d18c9f031e068421986ef09c6085c8b180d109f610e210bce251b763a0c74f8e5881a3105c2938053012619f42fd81170aba068c0d086ef193e138c2ba903101a2085c2868e490cfe0dac1b7835d1c56498c15493db0436406a10bcfe106ea0c62003c00f022e068c044800709fa13fc2458421091248cc33d90f726a5001e3778117045206840038e251d5a396474e82fb2369001e112800709f634ac08b81a10dde08a40d18c9f031e39446428da50426003c1b5836f06ba0ebc82a837b093a1f9a003c6ef022e068c64f8225031e39440d08c85045236940079021000e363410b40078dde045c0d1800f204206841148c9f031e39446428da504261084aad865b06d60d741d7837b000e) (q (ReplayFast.packedGroup 6 0x30403083a7027e1c8c2a1899312d2442424681d3054f0fbc4c7823d2421074e884837b091a4d3c0e986391ef63dcc77984d91c8d07564d588951136225c51688330fc6400c92b8b0c83a7114444a8a82827f211409f93b503563eec26980bd09a200d436281a90e0211e499a920f03a60c9209fc84512d21c0409f847b01e611dc4d692812212129c23e86c522ae090c98d865303aa016c15383a683ab40a4236413f827e21140ea81ad266a0b8c37092810736545a171c1d5035a04fc07f8171108a25a423c84a708460b8c2a984250e02194c4cc86310262090c40f42e385c604bc18882270125154e2538033035a05c41ec813127a6207c85a93dc884721140ea843308463572228cb77185e30d45938bb70c7a4f0a211c9691326211409f81d508e615044c7842300c2129c2b081ad056610cc24a839b084e427c0978f8d1baa1144545868910d621cc3ab87590b062734126899f0c6e1c24921835316a111461ca95590cc6267c8eb42a185260c9a0ecd37d28c5075609f884512d24aac062845913a2547c9cc413f827e06b499a8845088a10944c989690e0207549ea85530fce26b494086c5074e0dec0ec846b18a61874249922308a107669a9920323ce178c188939f1f8e4acc0ec81ff1526228c4d5889b10ba21bc5758a830c6e3f0a0eac845027e06b40b8842512d21504150846b13a2194c99a8701076211440e681d525ea0c449508130947b2dd419f8bb488a30ba419242a188f2211409f8445084a1c042288631035a4cd40ba8993074e075e15081d6849b2e742898b9283af0e2412681d7064925fe35c8324827f211422289692556030c0c2845912fe26b409f81cf0aa61f9c4c992810d8a3bc49599061152627e209fd2810d6e11142e784a70aa61f9c4c992810d8a3bc495989ad02e204fc9508735147a2a4e2b38e2b13c60d5c5304a3d8fce27e67c28f2b1e86392c7bb89e989b24cb209fc13f051e0c924bfc84512d24aac380854108f2274490781d722fe0ec2222c17120764f4c06288f9047a10340d68277095a532c0978444908b25a4422897f0355275e06d883893a310ac4d6898f0a82558a4c3cf6b0afa3ae2422c969130e21124e6cbf90a2630320e1c1c31bb6382c7648d411e4d028607c80a0908b05c44228f0b027e0b7c8bb89cd1303260419249cd85be1b6c38085410d8d2116785884502621bfc0d6499f8d9a1b2c3678b48930f267c4c349ab963e1caa4cfc42b24de45dc4d281e90a8211cc4c783c329b1261e4b48f0b02e204c40d6897f882a1bfa203cbaf24390f0e2068407078525ce1aa83571659011632280448a970c443628ce70a952226337842b0c9e22224b4c74b2b1a1a5e34b869b0761256eaac88f714160d5c4ee48f786a60d544ed48e59ed63d9c2c08eb8867f0b6c8018a93067d22a659f83531701229e37d8eee90231264408488fab62311a443d585108d216e99a8fe6908f0b7ca5a9176908b022c047813112c5167699a859c86731f8c3ab83388dbf39a436f8e548fcf3d5c759857d1eb91dfe7ab8eb30b023d42391c77f0e4615f42bf8f7a8eff3b24766857b1d891c8e7bf85811f091b867678f870afa3e2a357c70120891a8606d8d788c4b2e545d646238c9e40e230dc61b0c461a7a00dc66f0956006c3f0461585f6095454b45898ca64a3a2c2c64504621d6a09cca77142a28a44f38645027115d66f382891cc5157633784928a1b25cc4d583c912b512d6a328a4a893710dc189444583de024a15bc5730ab9006e9c4848c800f1494293801b056e111415b800714e911568399382888b23244a3430f80a6016424542b994ce284c24289e4856f0d747328061056e006c293852505720b3c4a382c9116223744538b8911550ae615b801b0a4e14944728946856f018400d85270a4a001c15b834f000e1494293801b057215cc1a780070a4a149c00d830f05710e56517837d14090c3e222839485730ae446a897485732a24545917d110a3e545178a6b140a0df458142b797ee2fd45c7897f12ea255c5898b8915890ac638688a90e150a7e37787e08037399400d404396f62cb45538b8d145a010c58041979446283c51a89f90c864f0a0c5cb7d15562e842428b30818f3ea432540af8dc22c72022c63d13d1006e377835d06de0dac0308511003602bc2f785f903fa1f8492d8197075e0dec063804503160a7c5a38ac11716429c5f2429f86ba0dbc1b5834f0aea0ac414f8ab88563191411885851546247c5b0418b979e2d9c5708647183d01161d7837b0fc2179c2f7835d06de0dac0308511008a062c15882b7156a2a645f68ac2856f191411887d50cce247c5a542b196f62cb45f68a2c83171444030836b06de0d742f785e70fc20ebc1bd8045069e45f44428f951f8a40cc516860b0ac20ac4ac7404583162fbc5a78ac717224f1c022418b83160e5430a82b7157a2c3c56c42b7856e429c5878c16856f2f4c8538b4283170e5424d40c7869e0c14063845503162afc14fcaa313d1065e0cd85bf1c0d062e6de864504621ebc48f86af168a1cfc5b840c797be2de45788c31056225a2057c01b000e02bc0c58a75000e2944003811700c20d3c288917d111e1d6415883951f023cb407580c7035e161c0c0c56514d5031e2718ecf2b1e353c27e8e80815f006c0038a7503160d741b7836b00c2) (ReplayFast.packedGroup 6 0xcdc084837f258e0a0c06d92df1c1d076614580cd00b62f1474a8ecd061234e473f4163807e415208ac0e9258d033602d81d9019a0a2c3f3872302c62f1499a81ad022a111c2298459074e4e647258ecd1f0a36447a18f7726260be426c8bd51c1d058e39187e70866058c0c282e304a20e9c5e286df1d9a3d0c07082a11b3e096410c8ef91e1e0bcc949425185c61b841cd86df0612095c39882a11d99058e1288723074e058c21342518e4606b43f386e1073612ac1284115822a0e0ca3f43639b9e47846fd433f89da1dea179c12f084d0a9e9c292b8819b076402d828b0dc21f9c39180a1035a043c17182a702e62f1406680f308e203541c2910512360bb43628695006a0f0c25e40cd9d9a3e140a980e10e461b8470782f3012e095c066830905061a7420342a78516076439180a1035a043c02d9523054d0c267958f270afa3a9a153c28b03b21c8c05081ad021e016c15342f38e623b347c28e0f01c2054c04b92cf03610b8e6ef8ddb0afa36e2153cbc502f63b347c28ddf1c1e02540708153107107ce0a281b083b3016c0ec85770e45076602d81d9018a06b40f9828b0dc20e6c08780c50866093c5e282a70262050476682a11bbd0a9e32d9139133a0d6c0bd42a18ed645ba0f9c0c5035a043c32d8363207637b4120823d08d600d42bb952307764e7a0ecc1d91e16109c0f9428b80b615da0f9c1d900b615dc3708f0b082a311c37f80f3035a37b465b82770926043c09881f30612223c1f784d5131618648bf4251830a4aac5e289f883b3016c3a581d8849b0df480141d98aee1b820e1c9871ed904fe68a953a80b7018409f896900b64bf426884d30d8a10ac0d4933503561c8c2b0877f1326070c8a280c3017a00d40ec867b1376194c12683891fcd093676a88f3254107660ec8251074d076626886c50d6e4cd41bd805d1dc617348f38325236e152c0ff92b31356226c42e883310de2a0c51681d906aa2bd459041d995222a7c4748aea8387134426986c50d6e06a40d5940500ba10ac380867b137a070c2f985e317ba0fd47a788ae838726f4380865d0176098c01a854b0e6a4a8476a405da66a4b7c192805d0be6178c1fa93e1115e349a02ec42b00ba123433993e1254207342a58ed480b704fc391854102ea05c4380805b049a070c02d813f0e46150c4c989690e02076414586570f7e52ca145c1c312d2264c09f805b03b20b14ac6839b228a1dfc4438ffb25660a2c15088f7133e0a9c1ab8391165d0a9e1c88aa885431bdc4f782a116722e6c5d88b910dca5484260851303ba226446782f31db50a861a88a1c85172a2447b8aaf06ae2cda0ecd58d073623948a2877f103e46740ec82a68387016c09f87230a8205d40b88701038609365fe82e906c1070e1d38389074e0dec09f805b228a1c8c0b285610efe264c4b48061110e4acc0e18fef2a76226c44b88330fc60a84126828b06a22bd458242a18eae490c4b98a990c062a9a145caf515f90936550833f1561070e0e188970e521cac372866b1629070e3f18757147a2b94171405b827e1c8c2a185612b1a1dfc4c9896903860e6c126929f05160afc16389b1023a4cd421292b30bc6016c1504425a9be2fca02dc2bf1b6a198c15f82b3064e07fc02d89d3275221b443483df20123e542eb904d2a422b3c516835518110a865448abb14a21b34921888b103a46e4568835517310a2e94f958d0736239439185410a8615843bf870103a60a8414589b110b64aca145d58d0e4615841cd88e505420b2c14585e30e650a2e32a93a1253e56341cd88e505664cd40d68e2304c20d84318831d0cbe0a2c8eb86cf0d9a2d42145cb2917be126414542a1a53e556415985e30c6e274c43588690eae3e5492190652a422f82126c13f2b1a070c1cd87230a8205d44b48061049a0afc4d8865d266a0a8463b424d80c204fcac681c3073623943bf8993049a26c499a82a7854e3f9c959442386aa28ca153cfe712b509364b4813f2b1a070c1cd82cb27421c8c2a18701049a19cca6e82a70919093639992a10b390756107832683a70e5454541c3827e25a41d381d307124a7c1d3837b0e4615042a1817102ca15843bf89930e0245c41b085f30bc617d416c831b0846114432a8425035a32dc13e8131045a021c0a0910903aa070c4e6824d0c6e247c5a8851316ad1146959953b113620cc92b89df15ea38b4579442386f6059439185610efe2a0c2118425035a32dc09880872212225461a8b2716ee23a45db4425830a03040b1809288474acc4d588970fc61d5c51e8abb05c7490c4b98ac483a70e9c1c4806103a606141d3837b027e1c8c2a085612b1a1dfc4c9870108da0b8c9eb842304ee4acca9d889b1066154c212845113a5154e391856106f654ec44d883324ae2af455b899f0721108e236842285c71c0409f87230a820e9c4c9846d00c2074c2a185610efe25a4171446d8db64962171d33506f605d40b8813105c6021c3399109091a0fbc4c78bf124e910966ed82570849114649c85811b6510963458ea483a704fc391854302ea264c4b4870103a6258c0308087233a19741d395b10ce6075c31841d3a30604fc39185412b1a1c040e984238dd208a48ff42e388a22a0c4d58899112e20743ab82e3227a267c83c88a883a70e9c1c481d285c72f6c5fa8c0b21ea30b20e9d39b035a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fae35a8dac8fcf0a5c01f875d2142421c6668ca326c230e23f0c297078a33145748c4326d232a23dfcc7919011dfe14b8d4518e64b44654476b8ed60a5c01f9053214220bc668875f21491cd639a8c0704363382398cd6f0e611d0e3a18d6b19a1012e028804b18c11dee14b83ff080235da3b5cc7f25d9005614b8d871af6320400a8c4e8ebf0a5c1e2926a86670a5c01f875f0fbe0ccc6858c3f20f5110622b84408e8705540a98cc08e6b301c685473199a20524645472b809e0134646472980fa01dc25e47238d1e54aa37fc14702a2396234ecf170d391ba632495a887eb0fd46e846df81f60b5a34ed0430aed0d6e1ad8e928d2b00ac01080290482300a348c3f9080235ca346c5b70e0210ac8d8468b84ee515c13e41fd96da40340fe468986764a4a246ccb71bda123233cc3f30a15177649d90a28bab3cec1f78dba8ac71fac583434386863772177c5dd27c109d675885d50ac5099613282750c61046e177811a8cbf0a5c6408cb525a2361a32ec105121d095612a81e08caf195c76184011d75195e20183ff1d7918e62938525012518ae6e48e2705ee38da312c23d12f9187679995991c7d184e201851e8bab15f42bd8eae8b83196c33c425d83ba190412e459d8daa1304a0745639ea6160475a445586fa1154a7e41b7898a158c0db455387f62b9a2a5c74b296d15264a383a88a8718d42e044d58cd613522a0c66309a914fe0a2813489ab1b942b490fe896b1d3c82544a786d2255c1d8446b892a3682232c82d0a3d11860ff921288bf130421244598982229a228c64103ba1f841598979231910c644c889728c224a2217c431085e018c01a44479eb639c42748f60888b199c2ea84c124091096367885e818f0df40638866849b192c7d4824c880f481c71443f58432087c77e43ef9e7603646f741d98072087c12b81d88787073c2e5437194da289c1a98a1286c70a5c1e28cd885c7267ca3c40af815e0b8a1adc6911d050d0e6dd85811bb10cee5ee823b254d076607581d9093241ea057cbc1015d0b8e5e08eca852710341de428b8132026c6d1425180ba3e220f5c09f25be082401a41d981d6087c38741d792fe1bc209cc0ff0d36311a057ced10af63b1a050cde504d200ac9d7408b8e0210ac70a862280bb37041a883571461016e02d805d0ca215dc6c7405d99fe016e030805d1326016c0eb405d8116017405085490ca102860f580a08117022c02d8139015e0bc412886250e8630041aa8eb303b23cca128c0af03d70bc402e805b1d9a3d0c0ecc1b50f4a1f6c6ad41d7949629dc53c8a5928be29920b8c4e507fa147a09cc08b00b636146be80af0272031432d899d035a0d6c087803482733614328914914ca28ec525954114e102be04586510143017402d828b1eb9022e02e808b0856151436290f1266a10ac2a286c513020c42045c05b02ca05c402e81d905e64f540ba89ad0142022c329951f015e06140eb957e815f016c02e813902e226b40b2817501420bcc0ec808b0ca6547c215854509a606b4098881f074e178c1bd80af14520cec4f341d790a64b7c9ba408b935a10ac2a293d5011655fc269842b02620614047808d08d607f430e92110685022e94c83d90116129c98c417180ba075c0b8862b1349075e02d805d0856151435b89ad047a07ac14581d7262a12d47a441eb83d60a4c421940483af03149e99307035904e602e842b04a2151202ec0610aee075c02e899300b606a497e93350d8a04e48bb8fe7064a0e24152c221039a184c7f0413983524cd4191837b027101760eb870125fa14fc02e41d785c605d42a0899300b60d8c17980a11eae3acc7998a4b03ae06141b88e3f0cf60a9426c8f4883af05d40b881ad266a075c098437182a6061496f8e3f1bf6036c0dd87a50fb60cb426c95990a9e3d221b1c70108d902861798f571d66054c79980a11b9e03840dd87a50fb60cc410c821d1e024a4c77240a19d6606140508f4f251238fc4a48f511bf63c5401d84030096087c7c942e38a86264c380805b05c610cc062912f08f6111423c94dd12020a2c1b142e38a821c04236837107de05c44c9805b05c606b499a81310dbe021c785910919320a2c7598dfb1ca6373a171c05b07860b8a1f7c2bf07120e9a171c1851eae292c7998e3f142a1364acc82e31e910f0e02d899305150dfe37886d924b50dc61b8825125f90dc62a0837113261c0402d846d05e63acc7ab867d0d2e24ac7a843718cde1d2c34b93de852719547ee42518d6e1d2c378405da5fa134426986c503524cd40d5888927d6030405d8035047a017419141e983d245da02ec38925fa134436286b7280a1a3402e41d7a8a2021c046808f0a861c040eb83a7064e207c149820f068641820ebd45106f60e2453b910903ae0dc423c86310c66194c6c0825086e311942304309859e1d2c1d642f386120bcc1ab90a8854b1c0422f951f131e56043df82a5074d0c265b38b3306aa2a6a179cae106a22eaa171c0c51eb10a863a5915c83b32e2c560823103b10a2e5148a7706a62852128cba916ca4f0c58d41d986e22e2c5f58b4703b21b3c16d875a83b32fac5c58353168d033617c953480074e1456987550ef2000c8e340018002415202dc05b019a4cd40d441c385f254da02dc0cd00b606ac14586e10fce07641cd81c3178a1b7c74a8ecd1cfe) (ReplayFast.packedGroup 6 0x1ad437880050c520e746af8d871a9635ec6978d1713d232040c8817d189e09f465a8257086e0cdc552401980121b0c002819521e206641b186b50de20d1463592ef0306018400285a10c4e1b042da855f0a9a15843a5873b01720064171888d110a21847ca90650b6a16dc5a58b6b200e2d0200cc2970b6a2d3c5a183c916dd005636190f125de0d8c14b83c51a1e31cc6728c4315d218546924009800a00240b08007002a168c8ef40158012001c0028417122616547fe4009800a1ad41d186f0800b0014377801518b6002400280531015002600a8005082e51dc004804b00323652025c6c321e20c440af8fb28033005435a8c5b28ee002430b8717000a0a5c1e2862700964a3423380192482056c05e818d1ac5012e00a91d900ce1ad462d80090c2e1c5c00285b70b7616e4037852702be157c86f898f009501be00a8005082e251ca3b4067802a001420b94770a56251a007c597001d005600286ef0762002600286ef1b2a068400440078a46001a004c0050012165c003801500c2068c0c784130b2e0a5c1e286270d8201bc23d94712802157a00ac5970b6a16dc7da959a801300143778015031e002200ac61f0b6a185c2db950704521a7cacd4009800a1bbc00485b70b72005400390df0097012c033406f8d7614b4ac3815b12bd019e14b8cdb1b0633d46438cb91a66087437e9310802b002400286ef082e14ac2c5822b03460a5c66d8d831b32319462a83ff086e3e7a004c0050dde105c30f86170d3e1cd49518009000e14b2004d59d000a16dc2dc852321be33f40d18297007e336c6c18c87197231540a5880c800b0a5c1e285b50fd61d0c0028009021e344400a806f1232019c23192bf0a1a061449e8c99012a33546bd8c4f25924d2a037c6c3011a08a4188940c80cf00240c48004802b00240c380048013001435a86f10fd60a5c1e286170012005403392bf1232420c20a807b01120404615885e80cf005436190f1068a31ac00480050d6a1bc43a187eb0c5216d430b85b70b7616e403389192106316c220807b04260894447827910a610cc4c7860d074e1cec1bd80b9024601bc2b28fb880df340c6288c8319e6228c02781cb00de1c3a091c919044a084c62d84950b6a158423d847318b21a441998fef027d019e00480050fd60a5c1e286270c2e335c0c6846700c2388200ac009000a1fac14b83c50c2e063c00a92be80131fac361800921e20d146358a14801300143f5818f052e0f1430b8009002b2464841841501124052004c297078a1dec23187bf0029001635a86f10fd61b0c0028009123201ec1148067062221a403380050351019e13d8009800a1ad437885b50b761dec95f81231ad2102c025800903562ffc66a8d2f19e2019c24841238fd60a5c2da8005257e0f14231850d0e861ad437888390012361c66a8d7b0e7606ec02d87a509c620b4309400980120dac00292bf0e62069a004c005257e067432f40058e861ad43788297007e1b0c00281230012246462d8441011a084c112822910a60c4494a813125821cac0818cfb0d22414c3c98127191609b4668412782c60a5a004c6290d86048c1a580050d6a1bc414b83c50c4e16d430b85bb024e35a4205812d12da0c54233884303b255ac188839b198e00246668ca3152a10dc19b8b2a80130a5c1e286270c2e119c658885b00120cdc12c821d258a2a920ecc843052e1dec12781d919a233346518ccb25d602641da876d1cde1fc4289934683b3093c421874300ce3fb4422404b809640b467e412d8c521b0c091834b000a1d0c3f585b50b76067c096956b0622018417987e0825b00140918127033e1ad4378869925524bbc096895d205a1b0c1cd8320824f1dec31486c3024600143a185b50c2e16ec093896d062a09f4421956b06221cd40048ccd19822a5465e8bbd197e23ac0ec40098ef60d2494a8008862b067c0024127824620e43bd80050e861fac14b83c50c521b0c2da86170b76387c0cf827d2ad60c4439a87e711fe25644968c3f18760bdc574412383420012004cc970b02326a002c6b50de2001400484410349002609386c321e20d14635862906961ad437887eb001201841cd8315198e25b40918ca30ebe0cdc596412380ce0e82004c6b50de21a6415986c321e20d1463587430fd6093c7df86d1001231a43af8cc11a6232f2004c77b052e00fc03392d51962216c08381230f0e1e0c3d88009043a31ba004c0090eb91b462da85b716c22d8c5a38b6516ce1b446ab41278ef61b0c878834518d61fac41c8735024e1c4c496876a824f33446348ca30ebe049a389c83907434b54a9b8cb0862b18a4361834b05e61dfa002c00504f709ec48c4127924a049a13dc6b50de21b0c11295bc800b1ad43788713034656d41d086c3062a1d0c14b86290c2e20e413d8735110e210c4398ccd0ebe0012439c297078a21cc96a8cb110b64b1421b93111a261e1c3b78eec910f20e414b83c50c4e185c233877b0fd616d43b5897111fe26cc4d48959090a24b2439c7350ef60a5c96a8cb110b6002c26c8d2d10d74c4491695b690d34a5442fc73b2582016a398d2950e620a5c66a8d7b196a313c21b936890b733bc2c08cec90a7019c65f80e318711efe14b85b50a1a540c08187bf1b0d211614b92d725d632b2421cc49187120e60338ccd01d632fa348c691052d)) (q (ReplayFast.packedGroup 6 0x3aa407481450af2544c71a46bba39637da154c1b5055238d2357c4771bed1a9e0e28ea88d2b480c019939487bb38d407081bb0ff61e8cadc950f210e1e0c76b92e9001a02d42198f58877b063c1d8426588da4a52131c2f9031e3c6211ec1511e25028e229840d077a114c20683dd1a4203e4229840d0146185411e82631dae099478c8467049e16f42f085f127c23bf43e687ab212a1a548128c7d00aa37dc7338d291c6a06440c28ea91d0e1a5e06d91ca8d2b348407c8453081a028c0de8d2104ca1a5a051c0a30c924ec2238d2df08e2119c7a7467785f246d232cc56f0cb1187e4cb899b12de55dc73a45f9937e260c4d1954112cd16664b58989134e55044e144698e92443c23485f920b2030c4a844698bde156423445878ab2254a2b8c06b0365152619b8d3e89ab026c0b544af8c3e4a22253d0b905c50f0636d896507810f5ea0f888c87830d648c7435f8cee49e2196c19104ed0c161b5874b22ba17e448285f7128e2d4a181c513107a1d6441392b70b0e160c08a84f285731d2c29280070a4e1522150c2db0d9e0d4c181937a84db0a842938cea83f70dac8c1418b87564bcc1d84037831607ac2cc85290a560ae42c58fe30a46165c2bc85590aa21abc1368a550af2062c0f585990b16165c29185290a563f8c15c85590aa21abc1368a330d9a062c0f585990a5214ac2c58fe3057215642a886af0af2165c291826d151618dc37a8a0914de291453186650466106c0fd86a7143e0dec1a982db075e36dc38882b313e2222c01b943b04ae2a020fdc2b914120dac253917713e2076c1aa81fb122d09b61af8663060a554c7688f831e8e03a40a881bb0f4a1f6c19683310d9e09b2182c6cd299222147ca8305144a1b34a6488851f2a0c14446863714ae28dc4fd841b095d0d7e0e98a5114d6297c50284d514810c16a2f86e513fa40441be8a26857325d44e242578bc62a1a0fdd123078d062e2f3818a832f1ae4190418b8572162c29585290a46165c4a386ed0e920ec41a783af06f617bc30d85590aa254a41ae836f0e721d240648c23032e267c0228709110a3f14337848907be0f0416c81fb031653f434a41fb933e0114384888d10ba095c18286a703f50c162e9856914b9095e382825685731d24a3a83d703d6156415c8c230ae217bc357828100860c141af8196857315bc15c46a794124f0c50f428186de0a0215cc58d03d615442ac855b0ac2308c2b885ef0cde4f7c35782b904af09443e5825685730ae451c469d928a553c01a41fb83f62e1a34acb09162e2a3c2428af68ae31d248ae44af86fa5394353901083d707ac39e857103d7156c2a881eb14da1d340f585510ab2156c3578a49147245741b886f115461b64533434d87da141a0f5c74d0aa215642ad81eb069a290c1a68a5322ba287437886d50db21aec53f434d869a29043318637146a1b34a2f8707111a20cc51b856f200244521a6c4af0d9a451c2b08569222a12541a68a5f1b161aec53e434d8c86198c1a644af94a204fc2b09553222a12bc528866322ba1a746c58a4f133e427c371869483d7156c54686af0ab2156c519915d143e1bc41a986d903d51aee20d83c92a8249842b0849522291ad61b58fa48d5f0d741c18fa48d3f198ca8c469d87e6428a34cd5651b951a561d883af069e0dec8dd4691924620aa002c0050d29197e002872283fb00140fe4631800a1a72314c005288509960028264811700140454627800a4cea311c0051c5d006e002801a8c3f00146fa4617800a1aba30ac0050c4511b6002846c8c2700147694263800a098a306c0051849181e002891a8c0b00143c245bb800a271a2dcc0051599028e00280a28223001408845b7800a232a243c005090d0e3e002838e8b6b0014a6e45a1800a1b72286c0051949134e002941c855b00141564491800a40fa23fc00520c1119e00293c888c700149c74461800a23ba22fc0051fc9115600293128887001423f4441800a4c6a1f7c00526f10f9e002923c861b001418643a3800a46fa055c00501550e860028ff086c700147ef434b800a18c21a4c0050d8d0d164428f95111a2174819886f06f61182199d00b2a750c5633184f685eb198c3338c3285c700149a042d1aa7e56da14bc42b28290a4e530856914d9095e52289f7141a288451a8a3706fa095a140c2cf076109ee501837d145909e6372845e84db087c8eb425785b63f2a129c6b90de107ee5d98aa3172507ae5228a5515022a8c54641e98cd611520ecc05303d5069e3628a9c833b02c41f7418781b21dda0bcc147261d058e1b481e88293110c149413fa026436c826412d8da60bd2093c15310c5048e01d880c8203181c30240bd829239ea05cc40b11a5025610f87ce811b134c0bc406f81ce3eda033c3fd07cd006632287d4802b068c1d84005a5e20012004c3550f5d001600c86ef00ce0024002801902c2005407e84130126168c30b871d052e0f1421382d1044a08a4080819102fe352c68b8d2f1a0233c46408cb504a6224a033c0190dde00140ca80090d8643c40cc92ef0c1a185c35a871704a2354a00cc005002a1b0c35a86f1123208941ce8320802b00541408018802b002430680050032239c0028199032a18a436185b50c2e16ec13e90f103f60054025c06104a1006600480050d6a1bc400c860d074a0a5c1e284630c2e) (ReplayFast.packedGroup 6 0x51c0c9817d1bfa37a41458109026e1e543c787df0f363f640524025804a01ec17880a31be207d4066827104d237f417c8de303220ec2066c07b05e200940518df103ea021c02b80551be608646f3814700b238147f98da3019a378c42882f90f2637f4133800b1d320fe49ca8e02819b0bc4a6340a58a92002c1cc8e0081470bec17b8de31bfa06847084087810e02941788027298e378c17d80a31be2480c70140a5810e382402c8e0507f6015402b83271bce37cc10c81471fe605e419287dd05be228405290528147382402a8057064e379c02c8e051be608640a38ff3007e028c0bc87dd26d6029645f8fdb073237ba051c03f00b2381470483fb00aa379c02b832505be37cc10c81470042009c7f980a305ee37c47fb844b19a63f6c1348da28147016470283b5007e0fec36286b900ae37cc10c80551bce051c03d8c671fe637f40518df103a2367406785bd1fb6368c3ae84372231028e17d94c71bc5021e02c8e0500aa379c2768e0d00fa01e427184ef0b22384a02fc0571be6085402a8de7028e017c6f194c705e2325202fc2fb1ac9005642b81a480173cb40058ea9032a38d40cd8f191e26096c33b8e6680173cb478980151b9603840518e87031238d40058e67020a017c0668f1880bf028c0c78e868017002c79480a31d0e062471a805f1e4a021c6909327263a3cbc27c857f08da098c50a405f81463a1c0058f29014a399c0ad805f1e5a062471a80151b96038411e95930f461e9484387db26de37dc0f28f1304260cc2052c0a31d0e3cb40c4852081135444ac9405f81463a1c79681891c6a00546e580e1047a02946fb847b08ee3cbc790805f1cce04142778d5880bf028c74380a51bee029c23b8f2108f63cbc0058f29086603cc06a8413002a372c0708039047a056c02f80890f4e06c2052c0151b9608f46a340a381463cb40cf8e3503463c4c05281c31e31028e690800b1e520ef40b68e670212372c11e80a302690ef671a823d014a0ef47339321020e471a1dec16500163ca40d7808702b60ef400584171e510ef62968007034902960058f29010e348407480e101b63c946e58df708260294796416da66a4a5427c846c81471e3405140a588ae11c490d400b801624ca051c7a11fd5002e26a8dcb01c210f4743800b1e5a068471a80a30b023c940b680a50f02425423d86ba82db1444a8785130a2e113c9a7847b081a3c846fb83d50766040691b91ca814738d4083809901c2002c2b08511047a347c68d9231037206cc9b492cb0b1a136c26b87a10f4a191c7908799105a0ff40b5816d0a3e08c416d841b09d60404358400b8016138c79784e91cce4cd42728f210afa14440d780a31b96163474383bd1e59028e797857d047a002c27184e51e42028c0d987a30f0613a473393351c6a14441ee8e87014a543c8118f2c87bb063479640a381d2036c3578f2480173cbc2be823d00163c841fe81270a3e03a407088291e4a372c40080a312163c7a005c5111e5e15f40438a591e5a08f42ad83f51cce140c2b88e3500163a1c0c6818f1b963c6478982f907b9002e0438a59047a156c1fa8e670a0615c471a8511020e16346e5800b00d603a48558f250146543a005c511010e296411e855b07ea399c28185710b1a372c71a8107024e48c4038950f00164d3a2c6ce35020e08f40709369246210cc9a7950e8ae3021c69081a10312215c1d186271e323a1c6598a2887eb1a641fa455b8f2e1e3440d87a10ae2147a290ce351e260414973878f0f1a1e0c3d092e92b2a3c646e584d583463cb221ec18f1e590fd64288e3487a7052c350436d828a473a048c0071f69002e219845708ba067c7928f1f2a1e38d40748f1d00150226028821301120244043905307fa0fe41fd8f291e3e3c94a2285f10979005679681af0029028e04392ab0cde028a19dd1f110050ab63788f972145096e156825b1c6a3c4c78c836d1d0e24443c487df029a0d3c19d436d83063cb219dc2f907520cac18f83f4855b066c79642a984ee32dc6f6833a84b7065479640c1882a0a3a043c0871e5902ee0d985210f49021e353857901763a1c0c681891b9638d404387751bed021e05d8e87035e15441548e67014e5494043919d23463fa44324087810e468c06a40bb847a06bc2ad85510ab20aa473385791a42096c9658dcb033e38d41b680c1017610f46fb80d504760ab40ad81eb0962186c30a42ad847a15e412d92cb1b9610f46fb85590aa2156c0cf8e3506da030405d80d503463c640d78d21055a07ac2cb8f2501d20f4a21ec23d0af2096c9658dcb033e38d40d18f1901b60f4e0dc82f91e250db66e589e113ca27bc4ef8f4f2226451c6fb888d07a6203c21e425b8552399c12d8e352a524a5212dc559049e135411e857903720db412d44d581c2036c6e58f4f1bed096e083824f03661e843cc825b1b96068c7a78f191bee0d4426a425b83661e843cc8107023a05940d780b101324da40d2816b0c8e0d3c16d823104b61ef47e29267075d0f4e0a583d28553071479686c11e4a165c794858d1e5e13a4754857905521a660c4819f0d323a1a360c6c11e5a067c6e586c1038a3aa407481451e5a15e40d987a10f461e3484386c7269602d478f8433269e3c843688f2f109e1b0a368cf2d0312162c74393ad1e511b1e79680990d87062474346c1838a))) (q (q (ReplayFast.packedGroup 6 0x235445888b91f8e15ac34688ab11ba23441be8da6804b028c00180230ace0004012849511a2419444e87591f8222e2013c6350f69008e45e8021a13a008c0108063004e52840bd835d039200042b7804908f211bc013806300425284011817b06c6015c81881650ac2000c24a805900aa22ec44b889d204e1d5c3ac80770a1612fc29b89a304b625ba03bc5610a22117c2c1892f136a01fc4d74049800212ac013c56f00021ca4013804911b9009e3a2802680c7000403b807d0ade018c36b837320ba44ec25e40638ac2000c38f805711ba01249228239202d01262b0800300ae22d42b9903104c62302013c0010e2a1b5c1b9905d0e5100963399430800701d41204001804e23549038001071222aa000d207047a01d4187856100a6009403c807700b2015c03d807d0002000c7848f0d11c2037c1fd8d050cca0dec37b953b1136225c3e4885d0092002c142867f10de3e741db809d01960f8a024c37b05660e641468ea1046a018a001c001047a014c01280590512002c1cc80491d823b1c75683fb0432051c0014049847a014c0128c75028a0a9a000c23d00a6009402c80570092015473e8e631cf215d406f83fb00160e6472c8e6d1e36086400089d680c705144eb401d86ce0072013c267004e4ce402c805329f618bc37988b100a60164a7d8063042a0df44554027847a099c3078027042b014c02c94fb0856416418785610bde1662013c2670cfa08f402c802700a601f40128f691eca0fec10a8e4305ca10cc14f83d51ec5085614582f104ce08f47b480591eca0fec029802501be015c78280551ce609c433e807900ee012403d807d007622cc0a183171ee21e043c39095100e414c8e584a50946085474788371ede4f6c29e85ef13290a2e133823d1ed209c433e85ef05150b9606f84a31026205484a908723964dbc74781851bad0a2e013807d12063bac14583d91ec50a2e02b8f05042a00f402c8f6500a6009402a8e7300920ed414594c71c850a7e21b8f6f033e375a145c3fb01be050c4e480730aa61b343fb907907c509c613388dd00ae01541b9905d0d720ca2133c05900a6099c2b0848a84cf099c029805929f610ac82c85ef07161662133d05900b2179c1bd805329f617bc21580610bf2099c4b08955129e199ca8c42678c3e098e809914720ca25ea12dc7570d9a21fc8b088fa847b1cec11e824180f201dc03d807d11c108f63a6823f0e960c3c46a856100ae090411e82390c6e096c38388851f2a22ea12dc6cd117109062b0824104b654ec1bd920684b7225c3ab8027299201fc89e88710d9a25dc493893f22920d5447a424180aa4e0211fc06111b908f62aa85be847340c42bb4237885615140c194ec8417132c380836083eb118414f41d18356535c0d641c386d645da0d3d26315110676210819c83471b6c1728348833b196c1a5419b8cb60d2c120862483271b54837408b914e2262002c64f0e020014045418f918a0d220bcc5651076226c483853482ef183499a413582a2039c79f40cd8b7e09ca052c4a7108d028e03081350712435c53c8a7714961b340528a290df603344f39157057e0dbc91a8a3b074e0ea4539911301461d2c2d786e31116221453a8f95209a15840bc817710f105e625f84c314ca151c2a681991bd905de09a80cd13ce435c53c8a7722ae28ec525923514e6444c0528a2905b60d1450a40cd826a0e2486b8a7914ee292c36680a514520d5487d80cd05b20b6c1908a15041e0d1453940cd94ee0294514835514961b3487d88851f2a222c3228231026a0e2486b8a790df61d6c0668a1524263f9c0fd820f266a29cc2d085af0dc64194532853310f103360528a29046229dc52586cd06aa19143ad816521f6223443080cd231a29c2066c8851f2a222c09a90d714f2292c53b88c90db2178c2f78a7314ea4194a1d80cd0ac229640d384d2826b01d40528a2913fe29dc53c837d026a23a450a413594f227fc0528a2906fa04d4538836b14ee45dc0b9c1db27b504d653b8a4b0d9a178c2f78a730b8e29d2066ca65014a28a41a982db0c6e1bec46388c3119229e4331924706ca223444289ff10ba20cc7ca8389297629640678a730b5e1b8c83284250992131c29885330cf621046f5822d047208dc4f3875322ae0afc40182ab019a07fc1f0944c819f4f341078f8d0cea082c12383f10bbe2fc409e919e819b125c6d040a586be29e40668a7500c20292066c23f14ee522c0bb8a6502ca292c381874b019a033c51d94c313ce2f442b088a4819f190c7e740cd819a28541ab914113cd03364648304814b29dc464838306ba522ca4682ed014605940b7817314ca00d41d584f5199213348c040a3830605f40308a77230628540518a290cda45044f3929306ae1872051c17d2306292c0c1817f0146018453b9183142a0d4c7af40a380c229dc50a835305b61b340b283a50e961cec53a8a790c6e0d943ad89ff045a184411893e906f2279c5328ded04ee32dc38086888007013406f8002810f10242c5920880bf17347718622804b37e402a8de7010e009402f8d651bc5017e012808700ae01546f982191bce051c02f8191030a37bc6f4930b1d2d017e6d18039010e016470280270146067405283f91c06480c9a98df10b7a017a052c02500ae01546f982191bce051c7f98ff48147009404380551bce) (ReplayFast.packedGroup 6 0x34dc2dc917719c64a5401e8c710eba0bec68c40b98106350c1fe8051024a16c42d6803f23f201cc3ee87ef079e13641978d6718e100d6691821d19c602e408c8c37043e34342dc8d37039a176c034831d0106350c07b80350b6903de0e6822510ea07dc0ab85f30b6216b403d80031a7a03ec07b8cc31882160421b88168107056c041811b039e33e46919183043a087c6718d0d082e0a3c18c9293039a0b042f193e0839f046c10c8d228237099c0e785b30b5e046c67c82030ece1edc027808318e200ec2d8931d194e041c3a9809905863102068c0e901a10b0e98e8cc318e200ec0ad812527ce00c40d48fd51a6e09d469e80e907fe1d5213ac41323f9099e2d985af023633e410187bb0fee16c413341cf8b6616bc08d8cf904061eec3fb85b1039e099e27184ff07d234ea0e7c5b30b5e046c67c82030f6e013c0418c71007616c46228ca7020e1d4c04c8c41031f06646a4411b863a046c66181cf186e063c35b85ba839f0c7427c818f986e0f9a08dc15b0236367c691411b81d2039c69e8d0d044609c205ccc370432087467c8ce3063a063a019c40f04c64e542a782290066073c1338f7d2645020e05c80830236330a05ccd2302b630dc109821f043208746868cf919c609c418e929500be105c3118d3d1a6e000c34284f901ee3f2462e80b9188215e424d8d3a81074a54691815b024a30dc178846d09f20cac3ed87a5036a06c42bc80e9010614b2092c12519860544691425d813209260c88c4083eb026c0b5c17d194d0496691814d18e2046e0ca8d488107104c69e4081840633e2031d2fd008d007602981eb00a9006e3a686f1045214ac0df80570761005e2de8017003a193400d84b70ab210849ff924f253253ec25a92de8037005c00e864d0956006c062836f059e1a2ca25401b802e007429785bd003652bc13a84ab14aa4acc040888d110a21843e0901d00c61584041812503e9018e26185350c22018c1e294010162287c12e89f080c7130c29a86010b7a36f40b585c2803710843268491280e15dc00d870308c6092c12480630956193494c83ed0a0a415ca008021033e063408d401b8e061934210874b003509d65b48c27175a152c3a58b2315c608c42284083895619bc210864d091e19c409284432532020c82b955b033209d2090c1210a32137a0b5ca1f03ba27c2040d2b3210a2a3200ec061010200748a08bb702d62ee2040c9f10102018416182dd16e630d216ec01d01020b0c16e835d13e2287c1ab801d01020b0c16e81dd06a23b94185818329150d462de83190cd90c2e1598383074d0b762b18bb68587287c4f886410102007452a82c306ae3eb444687c1218a08b4308822f06f227d40b2905a8587018450f89f10c82020461a8b290cca4fe48c6416b86de020400e801722822c1c33280c514aa16f46de92248103018450f801d002e52a45dc9157121a2aca00eca1f02d600745778061121a30d200ec16b066a295400b843300c24acc4f8830b17863f14929823103ba18d412e80812aa20e0400e416b802e295406280610b7a36f450f8a8b151a455c1b78a090cca0d4c31a8709111a20cc9ed863503b6494413b414f883a107c3a8412d86a6410200ec0b506a2026420f845e802f29140b58a1f0da616b437c841b14aa130c21f83c90c7e55048038c3d0e7e039442688550932100c80e882127f624540a78099023e04b416184e509ce0ee43b282db05ba005c4dc89d5003a252a161ca55143e05ac26195410e7e1b4c20d8c3d0932100c80388551042053c28f82c3105104b61e48635090a2a8c96b812d0eda139c232416b94aa29142618a1f0da616b437c841b0c7e5504803873f187a213442a84030af6407441093fb122a053c04c811f08c220bc3cf851f09ce56ec0b5446181ca201c252414f89860f2448a814f09b9117e261823105b60cf43f4883d0a75060622581811821112e2b280a2887b04740fd40bf8ace22147ca9065164901e605f8078884f1584216865087eb1aa429a43f18db60b8a0f7c1ef22ed0f761f6809287b303cc30943c1806e16aa1acc359078103d60de80f487831b6c381838306c624141718fe6877b1d341dbc3b7270246240ac866d070645041ae81c126fe0ea45d78c4a876f0a148c4437382b618121b3c66b2a89068e2c78036800300040d1419b8002066a002c0010009033e00080ce86cb00042c3436380020f02182c00106090ae600082b884db0004136435f80021a7201bc001006d09ce00082728653000431c405b8002016a187c0011afd0b960008668854f00046db429f8002181a0dfc001037d0a2e0008b52838f00040e342858002381a138c0011269099e000935684c70004473425b800233aa120c0010a1908fe0008c7a847b000447c423980022fc211ac00112c90236000808c842b000425c41c9800226820bdc001133903d600080f481970004259409d8002264a049c001131d01f6000898c80f7000421340798002262a03bc0011309018e000897c80b300044ba40578002255a02ac00112a5014e0008950809300044a6403580022512012c0011281008e000887a8043000401a400381260006012823f0006000424a86370042008c3728d1520990096012800109622352010c021000601242b488bc809323042b080250006000402c80530962508c2158b55273e)) (q (ReplayFast.packedGroup 6 0x167c7af4071a42e0f42035cdd3039a07e42de9293049e02da033cdc723ed017e88d8310809f0ed41fc83ca809310542568002808f10cc484403f844e012201ec4130b46244a01ac035192200fc63881050106350c01e8d37008e16bc033805e807f00f469b8047081a16cc2d6803f02be026c0278c4108a603e4038800319c64c7c12781e123da0202027c03f02be011c027807b1a19017e69d93911a91013e04d803f02be00f469b8047081a16cc2d6804f0efa017c001808104521edc67187ad04a9013e05c806b013600f469b803f008e103401a8c910f72020407e8cc3009e1e840f9405f8182011a027c047007a34dc206809b007e1ee404080f318ba025c02780351922013461b85b30b621d44081805f27d902e604d803f007a34dc023840d017242543b38081018303cc9a18c5c8173026c01f804f006a324402681250eaa03840718cc304c6343204dc03f02be011c1098271023500fe023803d1a6e00d46488d43013635249c88d3b07fa00fc0ca87f719861e5c74b80c08143480c01885b88137011c01a8c9109d213b46a684731a7501c607c840d02be07c40014047808e013e01d8039014231c2023cd3d0172330c074803d1a6e00d464881250b62011c6a6857f009e31c40d987a10f4620043d68b8300e1013e0b58114808f04ac08a80b9009e350c02385930315011e09581151a7a35246a881890a7a31c407b8047009e350c69e80351922138c27d809a81ef00d4648872f0aee120c271809b813634ea038cd3b07764d3c21987a900e2480c07b412b822a34f401a8c9118ba05ac63881050256025c620818d1a9105ae0c48d48822b329c05c8cc3006a324408a8d3c817300f469b804f1a86103c69e80351922013409285b30b62058405c8ca70212063c620803901ca02643a987510ed205ac62e80ef0006084c3ae83fb2692545469d416b806a3244084812a817300f469b804f1a86103c01a8c9102d6138c489859b0b2a353427780b882d700d4648803d1a6e05f46388d3d0306026c05ccd3b25324d3c329817f2415026e2d885af0871013e05c8cc31a7a013c63880351922026c084816a813734f405c8cc3009e31c404d8c5d0322073c0be825d194d064601a8c9109d206446a641cf806a324402685b30b621a1c3c781cf0ea5026e69e80b91986013c638809b0256073e01c82488257037c01a8c91009a04aa04dc04f03ea31c2027c0351922013401d8105039e3534027819118ba037c0958097013631040bf8ca6825716cc2d890f2809f073c6a680351922041401d8403009a16cc2d885af10a204ac3c78d3b0ea635240cc8c41012e013a0e7c0351922041420184e90af639da0c8c035192213b42418d3a817334f42c080e9080600f469b8035192204940d987a1100200fc69d934f08661ea201fc5b10b5e13b41f2403d8b6216b401f80831a86100401e83cd18e202e401f80831a8600f46388d49032a330c01a8c910312329c08485af00ce34ec23b847318ba353427491d281ef348c07b8ce28183062465340b99a7a10dc050cc41033e3522041c6ef1aa102062d985af02be0a3c040403f807e330c3fa878d006a32440508c710172020c1b68ca6817300fc66187f30f4600d40f98c90814300fc66187f30f46564c01f8cc30fde1e2c3fe87b3006a324403480e701c203a46868c411a7a0c5c69182f11a9203dc22b80a119c5020e07081851881013e2418c5c807f1fd401f80830172350c26c804f18e102e63fe87b901821fbc01f80351922013409280b901ae03ec039811b9a1a087c69140b9823634f40b087fd0f7203043fa8801007e16c42d780b90fde1ff401a8c91009a04942d784091956084c03980eb1a1a312c1138cf9191e338a08dc1610ffa1ee43fa88010b5e03f420985a31226138c1838d3b051e046a060c5af08020ffc1fc8d431a7a34ec0b080fd0182046e9998cf91396338a041c7ef0f1600d46488083240231c2041c7f5007e013e01a8c91009a16cc2d8819102fa3104653809902121d4201ac03519f2020c6a185b30b5e348c10c82030f6e1fcc0278c71023634dc01ec4010079046e691803519f208642d985af04061edc3d6804f18e203dc67191830d2903de2d985ad05f6078a027cd23006a33e410c8c37009e34dc94a805f80be45da027c5b30b5e00d467c82030ece013c0418d43024a00fc20087551a9206540cf8cc301c2310205cc3e31a7500f62d885ad09b20f3a01acd23063a30dc2d985ad006a07dc18e8c370d6e046c0e780f71a1a00d41128d230106350c092805107fa076469e80eb017234dc1df920322ee338c94a803d18e20bec94d41d98106350c1fe8051024a10544a18cc301ce02e469b9405077e480c219845319c64ab4620411b81ee343401a82251a46020c6a181250b6216bc27185031a7601441fe83e5101220043ef8fd905e24a54638803b0e36487c6618d3d082a250a07bc11b027a04ec03d8d3d04ce140c2668d3b01ee037c0728c5d03b23102133c0351a460c7461b85b30b5a07da08dc0351a460c7461b85b30b5a046c0fbc34908da231494a8ce318e20bec16881e282370c7461b86b70232046c07b81cf9a76102c466411b986e046c69e80e90b76330a08dc225082a250c66180e101b6310462e829925bd03de0418d4307fa014401a8d23024a30dc2d985ad0172) (q (ReplayFast.packedGroup 6 0x6cc78c87a104560b9484a80f31ba501ae074806b1ea9018e0278eb702a6144400880411ec202dca2c8f5f23ce3d341fe84e502e220a44178801100e0f841d98c4d01a23d52008c0e71e9600447aa80411ec2013c75b80631eb615f407484e30802049a008c0631eb6013c75b815309c601047b0857d01ce3d2c200851f105a1e940088f4d08ee366c6fe40f3a68637f2073c04100c60ab2008c04f1d6e018c7ad815300823d842be84e307fa147c414882b1002421c48583e11e960ecc00880e71eaa10341ea8eb70866114c7e98dd281cf138c0318f5b07fa013c75b815300823d842be851f105220041f083b312163d2c417880701a303a42508433280503064858f4a814303840608dd280c7013c75b80411ec2018c2bf8f551e6a056c0278eb700f601bc00540638146013c75b80631c82052c02080a10b5213fc7a68f550af2138c1fd804f1d6e01047b080d10f521e84219880126da4d1c7a583b32815018e0508041009e018c2d440a1809e010405080e38b4a12c40f540a18b2e3d7a035c0e701c2036c78c8dd31bfa12a4079404f80e2013c050804100d6038c05e8e8c81c73d6c72084e31eaa100c7b0857b020e42ac15694588143013c7ad8f5f02b2065472080bd1d1a03f403584e31e6a02844358ee90452250c1fb840d28b2147205bd15d2529020623b8f4c80d7071493d8119188a01047b08fe329da1942028d4590292113c5fd934f0ab9013e0e280f700c6390405e8e8d009e3d5420989431e6a21ac1148ee8809f02f47468dd30132013c27f8f4d09c601447a5890b0ee64d2a028c04f09fe3d346e980631c820fec02880e500723cd40368fa680c735540b6404fa4f605640208f6102320434720804f00c603bc59a838d046e1942031cdd31bfa4d0c6e98dfd01b23fcc3bc80631e69013e08c8041009e3d82031c03b029a01ac3b083f70a59013e6228fe30332151c3284041808205649818f3502363a34027859509fa317c9868e41029a4d7c7a68051264a3d5403580811ba6066497f806280d73cd410c821f043a01b47818f191dd201ac7a540818246324c7a5404f809e02dc0408dd281bf037c07140ed88f63d52027c04f1ba602de07b8040809f3cd47ad815502363a340208159009e3d3428280ed26ee4cd40818e4108e63d5408a8067086e3d2c05b806d0ec5045601c8f351eb60554a2c80b7090601b49a78dfd0eba10cc9ce404f82363a3404c80391e6a3d6c0aa804102b24c0c6aa805107fa013c49090530eda1e1c05a8433022a0994720945926223d6477441159e6a3d6c0aa83fd0072014402790530f0e046c74691f71c824cd42718124809f046c74680991e6a01040ac821f022a01b478c804f00f63d52092cf5b07fa014401c8f3502aa469a08dc041017b060c7af40a184261054001404f9e96516477f404182363cd475b804f0af202848668f5b1ebe02f40a9804101064cd472081a5007611ec22b8ff30255046e0278f5f0af2010429e8741071615da050c04f0af2010475b808302b64c9c0508c5f09064c349818f4d006200a479a80511d6e39040a5803b1aaa06a40d28fd5262e4b7c7a58481071a0fe42bb8e9b227e12bc78c40a1a64e3a3475b8dfd18be0f4c720404f81423d3424180a11e9a046c7ad80ed1d6e01040418ff3266a013a08dceb71e6a05440508f4d01064c9c74681b30f42425424191cb1bf902ee2418dfc81433cd405093271d1a317c7208eb7029600ec0ad8051010606e40d98f990f4242549928f55082e08a41fd93c100063a6c6fe80f11e31028602093351eb60ff475b80510106013e720803b1d6e3d6c0a9804f28b24284036cf35043a0282027ceb702a602ea020ceb70106138c27e85051eb63d340a9805107fa046c720803b1e6a04946e98041026a3c647af804f02ba01b4418415d86fe5162050c0a11dd1013e7208f5b07fa3554219804f28b2113c22d84491eaa0c4c6fe8455090d013e0a986910a3501062bc90cd1ebe010423d81391bfa10cc227936f1e9651643b687f9009d0106866847b0081049679a811b1c8200ec27e8f5b0a0a3d341fe80511d6e054c04181250af243347af845702573a6c09c8f18824b39047ad83fd09c63d7c092945908ba0dfa092d0ab020e0634746411b8a023554132411582ae355410c821d1e063ba446285b681db100c071c4731ea901066fe8eb71e6a025c058800b043e054407381b1271a1e8c3d28289210e1f6c78180b3049e0104aaf9292817b0ff42be8f4d08e63d8204fc0fd097a3cd423b8f4d08f63d842778109026e1e4c402890b1e961e543e8867d012a04e46e980390016038c10f8509057a02f4178804100663d6a04ac0ed013e025406a40f983d6169204ac0951d6e03de0cc8f5e812b03cc7a7824f0506002c04a8f3481e73d3c6aa80f28183355407480e701b63d5478c8dfd01823d3c079c26104de1102060c0e91eaa115c7af40b9804a50e2050cf351aaa086410f8f0301423c6205bc0511fe6120c7a6408181ca0364040409b8b163d7a041c0e901b602067aa847b1bf901c60ca8f5e80d701c40358f3480e3098c7ad80fb118a089c6aa815d021a043c089933300f639c474682eb1e9a3d5414c84ed1db237f2035c2631eb605542008103005200c40e683c5044e39041879459252607e413485bd00d63d5403884330272) (ReplayFast.packedGroup 6 0x31c5884065802e2a02007c3a522da02040328399073e4a441d2800f00d60afc025406b810601c4040806518da03ec0de8399073e4a449be83a5001e0acc0358251059e0264036929103a6021c050409980060c9c18c85e51cb5020e038808100ca0e641cf929126fa0e9400781830e3202641284071810206f41cc839f00ca31b494883271e7a4df41d2800f126e04c4089807105d502061cc80651fcd01de79b82f71dd501c615f825080cb05641cf80fb073201940389177044e484c001807705ae17a472d4077873201c41cf918324260a6c14c9177039a056407d8227038a23f40ca807b12760332038c065074a0e7c0414065857e0e7c1cc83a500ca23f48bb82df2306058c12f826b0642065472d8d9700ed019616782bf01020e941cf800f00c201c41cc82b3049e01940e9809f0143287c51983531519027e0328087810e556433186cf23ad019679b8f6f1d1e06540cc8e431bae244417c94810f0e1dbc032409b86521bc2040c3a5073e003c038839902fa060c8c1808101330afc7b780951c9a0be47a24095943e021e505837d13e5020e007806100e20942040c3a5073e003c030807102fa460c128407182b20e7c07d839905da4dfc9e582e70642088c625947d0bd20842036ce431e6e3bac4358e8e80d70e7c1d2919120ba1b7a033c62b1c79018e5f78b91169e0a8c5634051a8ea018c51286591452014403382cf0e96179c516834f0d9a28cca5b86e31442547483c8a2706f6528c1d6406380a2019c3a580631ae2028a028ca0b13ba01ac51294750c8a28cc02880a308d2288424285ef145501ae382825113ba1d2c5058011000e17bc92e8a2b03ba273c77d8ef709b20684718406786de1d2c00840638e0a09443a59475146652dc05f91131441014605f9242809f11f41ec4041800e1bc201fc417051d004601f800f01423ada007c0331eb60044738800f088e13b47a680bb00663d6c0088e71001e13b47a6844701be00fa007c03f00660044738800f1c82050c8fa8f5f28b2060c0cc8e8d1ba6039406c8f551bfa167c2068062807f00cc7ad80111ce2003c720810500d601046fe804f219a3d7c01f85130332374c7228686809f01046fe80331eb60044738800f1c82013c028833f1e990146020806b0af200cc7ad80111ce2003c72084731ec2111c2be8eb71ebe03f402891f4809f01ac0198f5b001e39040088e710a2a145c8fa404180d600cc7ad80411ec215ec7aa804f07fa0202027c0331eb601ac0208f610af63d547af8011088e39c40078e41028600ec026804f28b2113c626806d269e0ecc3aa935d1e99013e0198f5b00d601047b0857b1eaa00442238e71001e390408281430076013423b8f4d00ce242c7a5806d009d019e0088e71001e39040828143067501060198f5b008201ac01984831e9a11ec7aa90cd1ebe060c0198f5b002239c4276800f1c82050c01d8e8d0332374c033806d0cb9019e01980111ce2003c72081431e96516421b806680d700cc7ad80711e9a0ff40078e4100d6004473881051ced01c60198f5b001e01ac0388f5f28b24d3c219844f1eaa100c91580111ce2003c720879110a101c60088e71001e47d4720406b802239c40078e4123e600cc7ad80111ce213b47a684e3001e479ca2c4033806601c475b806b0af20044738800f1c82050ca894071838a00ca037d2df034900fe0088e71001e47cc7204033882e01bc7aa80111ce2003c7208105028601c448984e3026e1e4c6b282f1002239c40078e410286013479a8f99007e002c075821f26d600cc7a5407180de3d5475b80e900e101be0088e71001e39040a1806f1d1a020c04381af034a115c04a86a11bf9021e0088e710826003c7208eb7007a138c0828143026e1e543ef816101fa000c10983311e69020e037800f0352104c07e81610006084c0088e71001e39040a18f35268a4b9a037c0bd00de138c0088e71001e39040828143026e1e343d08eb7010656546e94083831a3d7a037c06f0dae49f486e8fc91d2101be037803d1d6e020c038c0111ce2003c0448e4080df3d7c0c68dd31ec2060c0388f4d1d6e003c72080111ce235547da8f3500de46d4476847500160bc47cc85b503fa04e2038ceb7002239c40078e41020a13bc961878d0f425652031c44f013d013e3aa878d0d0d003e038800e8083100c076400f9d6e003c02780411d1a3d7c0cf8dd300c63d6c86680111ce2021c27684731e99021e07080111e4639c2031c0e100224c14738404f801e026c7af815f01a23adc0088e7103123a34007815f010e3d340a284e31d2e1e3c3c9819f210e20146e980990e4e1e74219852f0abe3f44a2280c0801f3adc0088e711ec2013c2bc857f0afa3d547af8f5b082606240af852d1d1a138c8e98e97033e37f43c78dd3210e1c9c219837524fa003a027ceb71ebe004473881891d1a067c6e980e1260901060c48f5e802301040278063002202dc07185a91495038e05b804f0082038c0088063149502de0088063016e14a452540b7809e3adc79a815100de3c640ad804f1d6e01047b0807b04560b947aa8dfd1ba6025c46c40118022013c75b8041016e3d82031c011009e3adc0208f6100c602de2bf857d1eaa3d7c7ad815b04e9018e00880631eb6056c05b80d1882e14b205bc0631eb6013c75b806b02b614a479a815100de))))) (q (q (q (ReplayFast.packedGroup 6 0x1584a76806080ef01d40818077024a1b8c04f837b033e094c37886d9013205340048321022e40bcad881ff040a436403690090ac222648264099813e0dec04c41a1898206a20cfc13522ba048c129809f06f601d40818077024a1b8c2d786f7076e1bc4190812702561b240ff82db088902fe37b856703263cc204fc0bf0bee17cc08a8415082201d40818077024a1b8c1db915d0de2049c091812b0d92429c08d81170c6a01d4081836f00e20e2405e809f033e40ac808419f801e0dbc196819e813f045c03a8103013e069c051419f86de003c13b81991ef102fe03b8009076e4574378812702461b6408a85fb213e429c11482250236075c94a836f04ee0ec40cc80be833b064c0954083a4a6049a03bc3b70bc604548ae812300ea040c09386f100ee046c853837b2a5a053203bc12b22ba048c09382db0bc6045436985e7022e18d42d6807502061bdc91a80bd033e01dc0909007109a1ffc041876510da106c3729257025a04d4a6880a280ef179c08b85e3022a04ac91a80bd00ea040c0a68127033e1bc435990c122ba048c16d86d30b5a17ac2f68673033a0f0c0d080a3035204d421686792062158418f807703d106a637b86e5221a54820d3c2db0da618d405785570ac254ec0f48c63113506860df84a9013d067e26084c3026a1aac096419b8bda17ac0de81c10005065606285c082e70dacac280d18b4245941b18009014603445178a6b14a20604a8e887f0dc6225c541836701ce2812068d16506c60b7c2d081731fce484c09d836b0386043407180d1032a2934515953106fa0d14500884914f506560e685e30be64f84001805903820e9a0b9d1650b420dec071c66301460b7c1b5810d01c62c0ca8d88971446293419c910113c1038e38f8a490d9a05cc2e380e28323105c129418f907e22441584173866654c206fc701120a037a012c4cf004a0202086c1730385006e0e281c303f60dac3a6916500363ce499a810c80371b6c1b4890122ba14a400d40798cb644dc03c802083170da4038418391e243820bec603112e0d4c30590711f5505c61c98397001505be8138757056105ae02c83ae82c70ebc3788415209105862b28404814b00c4014813d080d018603080a4816f018405b405580c201520afc061034d0576030829282b3018417a415580c20dc20a6c0612ab1052e03082f282930184931414580c238aa02ec06100b9050e03090c28273018446d413780c2235a09ac06114c104b60308a6c82570184529412780c228c2092c0611509048e0308a1c82430184521411b80c227ba08ac06114fd028603080a0822728944568a2282233fe40d2410d85d250b2083c2db0dea226444b88790eae17fa05fc0bf1bfd04162d282710b4d040e0308a8c81fb208c41290271132212c304801e81f7056c17140f790fa40c2079d521113a1b942b2830281db401c40c802681d739b475693051d1503a606683a1071e091c01040a786ba52a48c7948b200a0bb4317824b02de029c01083ed0925039e16f8389282d03961348dbe81c7109c53440df8b420fc206cc62129a5017e10a874f00bd03461108310811b02341d140cd85d25272064c23b04fa186415440bfab323b7417f8f32814f029c7f4954f004102eeac48a8a816f00dc2ac8a4314c22a345368a530a822a22052c2931519027e0f585aa808b00dc2d340098e960022021d335233a0692004c061002e17bc182804306f6002405b81c708d20ec41a78a1d142e28345518a0e8087005c05d8417075e0ae40e3891280130edc02185ef00c202dc32c85e7001227bc51886fb05b6429c9298bef185216746024043850a0a02004c305014a027c2f783b7008627d416d86cf00122762021c0452786028c234804281770c142f78017076e018414283af05020dec05b80bf017627bc53f90a7146102fe0308a1d017712c41e040b7814a027c05140a5850a308a04fc061076e51d405b83051c56179c04f80bb016e0edc03080a50bde51d4546955914620d3c43387e520e6227c53f8579017e1b8c73a88a70ac2430c25f842b28e102fe8538aea813f02ec2f780b7008a0edc18280a5069e02fc21a809e817f17bc05b947513e201464868a808087014402140bb8176179c05f40bb8bde0c1405d837b019a0dbc06440cd8bce51d40308afd15fe2be457d86cb20f252dc57940c9817a0edc4fa8353002102fe1db89f5060a27cc0308a0706a600442f78a010bde011418289f3076e27d4a3a80be818316b436782db0df613043b2812c817f16b4367834f1412280c4ec86670dc608c448e87c724fe109420c89fd0ac212fca3840bd80c2281a05dc36f00e102ae33780aa816f0dbc052c74b002e0a141d8409f80a2288a00bd475002d02661ae8070810f1b5409040838df61a92040c6bd033501f60e286b480e30ea400783aa80db0ca42ee406b898610c2031c6eb022101560d28e210359005e167874b076e005c1c982d500aa0b3c3a5806104a2004202ac5ef0e96032436d826d0149005e3a5800f07560dac3a5800f07560d3c2f783b701920b4c16482cf05aa0184159868f04b61a6c34985f70bce1ccc85c813b02b6065c97d93e11c2e197c20c806d07820d9403e80550aa2018c2b080172ab242fc604806b0e5a43fc44d8b19174a53a460b40179862005c60c406d8c623582035cb43170a) (ReplayFast.packedGroup 6 0x1bfc72c8daf01c206c43d1908701664b6404b8e4f25e6379a014c39b005232841c48013044e00e46f380f105ae0354055802b0dd100e61cd800f0052396401d8daf007a1bfc6a340298712004c152803d007208640348029071200ec009839b1b8a4e64786804d1be607cc04b87a3210e4d2c05a80471e0d01361c48013044e03c402b403980520e24007839b007a1bfc00982270726004401c82d701ae07cc3d287db009a0caa01cc029071200ec007839b007a1bfc01c85d50ee20e4c1cd8011009b0e0c02e403985aa004c01e839b25e600e419582f125f24eba01cc7d70fb61e343d2836d1fd636c2014c3890076003c1cd803d0dfe004c1138cdd007203c497982d71d060424014804d0c9202aa026d0b505e24dc2014c21900523f847504039801e0e6c66e8013007a0e4c02c803904323a840e6929305de176c8c1830d04e500e6007839b1b76175402c8ec71bde025c0268013007a00e41fd83ff1d823afc1dd9202807300e43ae8ff5210e0bc49a5854f1d7d0166009822701fe015e00b82d680770e24009802d802e0162014c2191d42178472d40138736004c1c98011070645dc02540138706093c01e839307360044007802d0052396474e814705ee087419587d70fb21e343d681df002624c2014c02d00524bcc167824f007a0e4c1cd80110716003c0a8803b021e24040c2813127da50240428f3b0312023c02b81bb0f461e9484387db00be0bdc980405f9be256ac6e140578af21b84ac6805b243a11cc040850a807700b401492f3049e00f41c9839b0022054401d82f7043a0cac3eb87d90f1a1eb40ef801321a224c470d403b9cba37c471880db011100b61cd802925e63fcc127803d072600440078901063e4a5445b802d02a2017c6f88e3101b600ec17c81291fea55341fb851700ae056c77b405f85ee0cac3ec87830f5a01da016ce9d1d4238943f682d1238100a648082cf059a0afc127803d07260e6c008838b06f6003c159806100be4b7c06a802d005202a4773827f0caa0f6c39b806f02624fb40d5808f028207ac90e80831cb23a747638657009a08746678ff681071d1c04182f7043a0cacaa687d90686337c1ad40839cba4b1c7424061a52a0c7c030815106ee22dc19587d90f061eb403b8e3112223a1203bc1df2382004c9748e3280c33894741886b1d39017e050805f05ee08740918a0f143627cc50586630466018472c8e83028e04249b84061843a054419587d90f5a079c8e095490f8a0a3202fce9d1cba37c410b8e84807b0e6c0078ead00ee00f46e6805f1bf2036c0d887a1212a1a5c745818d1e89017e14e92de807b017c1cd800f1d5a01dc0708d35072600447f587a3210e018412780831cda0e0c025846d03f62414981816d0079020e1cd800f1d5a03840448eab1c760264745405f8736003c756807701c202c41c9801103761e8c8438061049e096476f805f070603ac041809983123d1202fc39b072600440078ead01c201dc0dd87a3210e018412c8edf049e02c469a83830132020c02f915d0295017e1cd8d3502ae0c6c1c98011001e3ab4070806104b23b7c11380b1013e06ac088801503d6017c1f79114813f4cd469a81570312041428082648107460c0a593af0106069204cc15b02ee460c0a593af0222020e0d685511af901de69a81531f9a3c6c0bb8f4080c34b5c0598e8b012e4bcc6fc4059844e0392020ca33143e27c4367800a807f065c1938041094d00f690a8f4680670604545401b80ea040a005c3550b09001e5058a2b121a2772000c07700160bc4000800700660edc02540078012006c05180750206045c0038135007a0484408812a807b001c03b80010036045c00580a300ea040c09a82f1025603cc062812d0aaa451401e81d0800f006c03b85270a4a015c005812b0daa00fc08b800101460ec414585f5000e125424c8121018a40ec32d8cb700b218b43144007822a04ac03a8103022e198c0038121018a09dc0ed8542800f10cc1e49397288a3dd2000c00b0036000403b800706de04d4004811b01460dec03a8103022e54840b8889702be1f8c1c2808280b337b465b848f26be1232005c123007e0c1403b836b00b2002c0af841703de0a2a02cc123060a045c0958077003601d4051800106f6040c159805905960b3419481350dca2044090817b022a18d47ff40598566006c03a803f017a0c1408b800106f601dc081811b103e2ebc31d852d1ffe1b8c07b8124807f0e24000401b80ee14a4295801b00ae536c1b7801a80630454017c5e30249006e0e280770a4604d4095807502061b94000837b0036178c2fa85ef02b2014c065856d025a057405b90ff0242030c32993fe80370edc093811b00020dec08a90a70036048a000c3b7024e01dc03a810300e20d3c00381350dca000435c86bf05b2064407d8327044a00bc8ee80bc805f07fc03b8071000e04d4004811700ea040c107812510de402444c9521014614ac0df816a800301dc038800706420c8c0ad93e702324cd4018802f00520184091800103163e8c20b803f0c4218b42f193e100b210ec157406180ea040c03b8071000e0c8c98e93e7023201840ad832103fe04d4372834f00120b6c06380bd041e081404c81150be60d840b58059000603bc06c4099824a01d408186e5022e1bdc2d686d321b2216443b812a80c3)) (q (ReplayFast.packedGroup 6 0x12a013c0a3000200ac0178a170c7a4214446888510ba20cc7ca803114260e2400486632a4228440678a19004e41942e984950ac20f7c14b40318002028c0178a17210a22147ca86cb0056112c7d090651422212450c402f814600ac000806f0db2198c2f18a190dc600bc5059141011a276c3e38a12805f028c2f18a190dc600040378663005e276c3e38a13046218dc6b6870d1102221450885611f8a132c105941929d900be01583890bea19542f982bf06de362407a9174805700044f980090c6e10d4505914113b60ad418a402580021b3c3668a0e8037000437a8a8714c6064c52a401385b6017419e400da46a012a000c01b0dee01240068009007a0dac1b780a30246046c16d8001026a548444c957d022a178c0ce8124800300341b58123004a00041cb80a5069e01ec05e80cd085e0ada006c0250026048c06f82df064a07fc00d85a1026a1b947f3812b0e0211b426888fd0092002401e8389001a028c05e85671022220c09080790291004e024833500360bc4009837b029a00ac19b805d00520afc06483a70332387417c8e888057006c024803d0146002416d8035005604d409586d5034100ae00d8049002600f4004837b066a05340668025014a3ebc2b994a1294619ec0ba8093074e0d7c21482c700bd004e17880250e02004c000802f05d200ac01880630a4a149c03394a3074e0a9c9d7403185d21b140128faf0ae60d34049402b8092006c0048663007a028c09a801f11320b6c095802b017e00c2017c03d0012000400982f1004a1c04191832102564a5403383190db2082c2dd805a802700940008389073a02f4009813529420484024803d01460024012801b025601ac08a80770dc600ba03bc00928ba01dc44d4013807a028c004804905b60cd4012801b0dca159c0098341049a226c02e816510664fac92b812080d71264076806a80b7028c012870100ea006c09a837300b620442aa812080f70124012801b06821b8c035c6ab02490126012948d024d0096096801b007a050c03d807d025600f4051801b001200940798134804b130c0938121007a028c00d80090cc601240358125004a0c9c0ea83231fce07fc0a680bd05b2048ca9d82451aea08cc0f4889b104201743e48087018a0a4414680dd23c24d646d54025801200041bd8389017a40c407b867307e6083408d86ef004a142a035c001003617443719065010201ac1c4839702460b7c730404989c6130c093803d0146006c0048663027204dc024837b063e0e24a9d82451aea02f444d883d02d2059c11987c90a6a180420e9031024a345424e849f238604049a38291100608043a94049824e0204092813d0276002400d88490ce640c42f583f3040e08340a680bd051e012413980f701de0a9c08d408180361b8c832889b10ba01ac091921303fe21ba035c2db00d501f600d803d0286028c000812d270219b41c1813303fe04ac03e813503920494832889b10ba21ba03ec6e50a2603f4279407b803600f40518009025a106c0bc801b00ef20cc92b403d8e9a0002016c67d0079007633e801c802f005c0164009801200b2038c30500590016002802c80df17bc016406d8c2e00b2034c61500590186184802c80bf19f45fd405988ce00b202bc5e7005901562f0802c80a71d2c016404f8cde00b2026c6490059011e3678106801f196400740438aca45640b78885112e40741fa8724807b1d3438081c5003900b60168a50806710f48dc402d8066045c366802d22fa245c89e835313da29f49378a1a805b01d45458033022e22147e2802d0dca1b8c52f8a8301a2286c2268849140900b64428f951116209403a8a8b005a00cc08b951d28ba29ac502803d20ca2a0c7c686ab07be13c452f403d80ea00b40198579022e1b342b080bb0b42132c50d94ed06a60b6c0b28585005227b2019ca2f00ea2a2c01685790066045c8a0835913da286c7d6888d110a21847ca90651506178c8c68a7c80670e1c019401d80760e241d7803f058a0b1c107801d00a6058a00ac74d002900ee1d8800d00e100b605183bd145e1d3400a8a1b05b6045c1a981c50076297c03a8a8b1f960dec1ca915f005a27b201dc74d001d00b608b86f50dca030416d8a7d005a222c0c985e3150500b608b86cf06a643ea015c6e508b100a61c4836f057e03240bf83a6802b54a4006807c80271b942b3864a801f148c2b780f8801b0e2c1c9839b06f6003c0088013001a0e0c00a9585266a012c05082cd059e09a402181a51f7a023c0ad816503d6028c000802902aa2f1429c402983d614f42aa84bd015d00561c48013005a003409d831b0706004c1138393073600441c5800f0056012c16682cf013601ec036801d252a1acc00a8055228a00a2015c38307260e6c008838b005600e40688000807327c4211801a80571b6c009822707360b3404d40299afa15dc2e58501069100360158013005209a4127800f073600f437f80390baa00346dd81871bdd0036134824f03e61e8400693851b4500e6009802904d609a41cd8039007603843a38c57009d00ee1cd8013005209a40078039199e097c1358cdd08823b1a01cd2f30056004c0148269049e00f41cd800f007236ec741810925ae423c498403980724b1c6d8403983e600363d190870f421e34059800d126100ae009802904d2093c007839b007a) (ReplayFast.packedGroup 6 0x4e03a800514c6028c0008a1f14de01fc46f888d1066238c445881d0cc218dc367818323ae1a04522849d093e295403284c30db2194c04390c7002628cc11a86f2802701fc445881d0986021c31b8661111a20cc340849f093a1b3c8eb8885203a1f4c42e82a10602047c0ed821b0b9e01cc3aa83c50fee13742bd8f9b083a053c1f081cb0bad002e0008a2506a62842003c06514dd001600380050b42028c0008009002e22b4331800b06d6037c00c8a5b24de004c4f14019821a000200bc00b000a000400b835513c249bc0868a4c802f001c00b85a10009005e0518001001235b45234013aac20062006c00110e201c2005c0a3000a00041ac8009022600140688000800f00141ac8001001205ccab080e2800b000400686cf004e001c002800b02aa289c3858f91111a27f4430923513ca46342f18a6680170014013800d0146004c0058009000235b43558a251f2200bc4fd400b800200340518013000a002c7c8801f1ada1aac00b401f80ae001200bd23513f5002e000800d0d9e028c0028027002e002c5104017804e000400686cf0146004c38588851f2a00147eb89f50cd6007c3558a24802700140138001001a1b3c051834f00ba0d4c0058a2100260e44a508a248027031432d93d3002e1a2a005c701000243844428f9508561aac5129521003e016433589f4800b009c002804b00561b8c3338001001a1b3c051870b111a22143e0885d10663e548329033003e15841bd80210e0210ac009802309963ebc0b2800b13ba27d40218031007a0f7c1f680ad0bb209040ff8196808722344198af5009d00f64fa822f069600c41ef85d9050e4314515804d0ca653dc510403189263fa4244400b80021b3c16d91dd00162762011ca25068227ea009c0a30056000400686cf004e0014025870b110a3e54832802108561c042b08667003e1b8c2d7867b00260d2c3198023144a278c16d8425001612fca7740238146000400680270056001402586670d9e1c2c4428f95003e4194010801308561584446885d0dc6132c018401388560004367870b110a3e5483285611f8a08b41218247004605940098a2507ba0004367870b110a3e5483285610856090c123802320660dec9cf8295099610ac28786ad28e20e9a010c0a30056000400686cf004e0014025870b110a3e54832903306f61584446885d11161b8c33385af000e1c7c37a8a2713ca2f1416d91dd0c8a08c443c89fd108212fc33d84190062090c1238021007a1222010c3df07da176411c802103fe4eca01ec4950cce1b8c0188001001a1b3c0518507273e143c288815b052a0bf40f281af01220e9a018c67b0062141c249850f0912056ca3781e5040a08fa018c67b07be0fac2ec81ff047d001601586e30cce16bc00380270002003436780a30e3e1bd40028155144e0b6c8ee84bb13fa0dec15f823b0e162234445888510ba21e47ca84bf20ca15845e2867b22960aac06981ff040a08242ec83df0a0e143c0ad813d03ca0d7a002c02b0dc6009c000800d0d9e00148328405112e005c3ab90e122b244f41a78353145608f4510400580561b8c2d78027001a028c00085610ace10ac01880051f5e153431b8a25097e1092018c0a308561584380802b0dc6199c2d78001001a1b3c37a816500620d4c16d91dd09761c2c1bd888d1116221441988791f8a12fc19e8237250208b40348d8905660afca7b89f680630dbc05185670056009c000800d0d9e2894a5094a3144243845f6888d06f620cc0309257014500ae00380270002003436780a314d228b416d802b0ace29747d7816500163e444f58029140500ae013800d000228b40be827b000e29a4367802b13d608ec01886e514ba00a47d7403180021014036402b800200343678027145a001c534802b080a0022015c0010d9e0b6c00581650dca3ebc52e4007804e000400686cf0146112c7d0802b00961c2c0b78897160641941bd80070cf600bc52e89eb057629ec01885c50b92153c9ee803d21b61c8451f8009283613dc05280e90566008406980d8807b00043678161001100c600080310002436c51f86d9019a1622018d51d149d00be00086cf00961c2c44688610bc621244f1918d14b5001e00086cf00961c2c446886104f6001c7c889d90bc6463450040078002178c003402b81460034013844b005e0004367802b0e0e22147ca8b0306f641941b7801100a6198c09f8031006b004402984f70566066c1d3403184f6455c51f402f80021b3c0158707110a3e54832888d10663e841a78353144a28b481882250bc6015c331813f0d0628841598194805700042fe86010c7a18dc021835300de28aa013d141291a0034051800106ba00ac4f2838326fe0d5c7d689fd002222143358f95003e295c05385610392009a015c44b0002522c0b284f50011009e8328a0305c2552a006c02b001a5234509400d805600344f9866b004e0d3c000844b22820d1c4ed8165106900ae00689f30cd6009c05180010e3e025401581552a36283a015c00d0e3e02540518025001200041c885c714221aac50c400d804e00ac50c800d004e0d3c9bf402b804e028c000802b112e409c3ab802f009608ec8ab8a0d21c227043518a1729c6195423f8a12805f009c1a78001053e18cc9218a0e8057199c013834f0146419400f844b1422284c7d7937f0052))) (q (q (ReplayFast.packedGroup 4 0xd3c00080090cc611ac2b6400380ea001452a8075000a004c1ac8a33002e2a0493789f104620004322800d150e16bc3669243111a222c40e801914de130c00486611c3229142f985f506d607ec0e188fd025e04740f6800309c212b406183c50171006600080a3000a01d40098017150249bc4f886452486222c40e86cd0b4200cc531401780020434009400d80ea00140098001001a0434540400d80ea001400980e714120d6416f86db0146000493789f10072191400c8a6f0e0216841a48a6314aa003425f8513111a40d43e0811d002e264200cc01306b201d4002926f007227c40738a090ba2028c0008e57031e1f0c0e1801783b60f1c02a401380ea001400b8a6f00ca004c12b401780ea001400b948d1465005e0008075000a287c00b89f100262a1c2f18050802f00040048075000a287c1a986cf2ada22147e28013150e48d45048665230a0dec03a800500262a1c000836f0069004e03a8005002e028451980130002287c36780092ada22147e28019003e3ebc0b294890052282200fc075000a287c0098017014200640008a3305b651ac020401980020024367956d111601d40028a3305b6174400d4017a91a004e00480a30002001403a8a6f0b5e287c36788df11c618dc03f8885203a004c26286e7036e212c95b84250215) (ReplayFast.packedGroup 3 0x1e00183bd00060054009800d0002002431b8017000e007c00c800a803f00045338a271492295c2d6827880170094001800100121d3400f800b14b6291cab683d72a0228da00fc66300021b94a2f84c519d2288c0458a4c803315840128001001200640aa8a570dca26da00cc0010012198c00c8a4714461b94262804719d10066001800103461584004874d2252517c34f86e3001628941bd837d1b2e2974008803f041e27ea00bc001143e283c508945f1425004e001874d038a003a006c003000200243a68015038a1544012809d005a00ec1a7836f2ada05144468833000a282457a89f0800b000c3a681c50076)) (q (ReplayFast.packedGroup 2 0x4001874d0af2287c0508a3314de004416d836f008207140b380371d9e365c0da87a10f1a003c253853f1d010016012800b000e000c000800929a2001450f80a1146655b416d888b0bc6006a002c003038a001438080030e9a282c006834f007500360008003001218dc3a68435003a27ca005c3bd0005) (q (ReplayFast.packedGroup 1 0x5a000c0030e9a00041a781c50075000600081c50005000600680050016001c0018d8b0002000c00486630e9a00642358044801b001400580070db2) (ReplayFast.packedGroup 0 0x6549c0018015000e000c00280011b16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29744 : (runProg 6 (evenMask 217) (s29744,get4 s29744 0) p29744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h46 h64 h78 h79 h91 h96 h103 h106 h116 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u124 (R u96 (R u91 Z1427 91) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29744 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z930,(R (R Z4931 u15 15) u79 79),Z930,Z930⟩,⟨(R u4 Z1833 4),Z5800,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2724 53),(R Z7008 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z165 68),Z3866,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1128,(R (R Z5046 u15 15) u79 79),Z1128,Z1128⟩,⟨(R u103 Z2018 103),(R Z6154 u46 46),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R (R Z2880 u52 52) u64 64),(R (R Z7289 u46 46) u64 64),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨Z384,Z4166,Z384,Z384⟩,⟨Z1310,(R Z5225 u106 106),Z1310,Z1310⟩,⟨Z2228,(R Z6434 u46 46),Z2228,Z2228⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7593 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4582 u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),Z5526,(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨Z2472,Z6664,Z2472,Z2472⟩,⟨Z3412,(R (R Z7839 u46 46) u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3713,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z999 68),(R (R Z4967 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5845,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2743 117),(R Z7071 u92 92),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3910,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1166,Z5086,Z1166,Z1166⟩,⟨(R Z2052 u39 39),(R Z6232 u64 64),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2914 57),(R Z7422 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z456,Z4266,Z456,Z456⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z5305,(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩,⟨(R Z2268 u60 60),(R Z6492 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3229,(R Z7672 u64 64),Z3229,Z3229⟩⟩,⟨⟨(R u78 Z697 78),Z4642,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u96 Z1647 96),Z5560,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2496,Z6725,Z2496,Z2496⟩,Z3469⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3750,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z4998 u15 15) u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1950 u46 46),Z5989,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2760 53),(R Z7136 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4092 u15 15) u79 79),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1211,(R Z5150 u106 106),Z1211,Z1211⟩,⟨(R u57 Z2086 57),(R Z6306 u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2942 121),(R Z7473 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z546,Z4398,Z546,Z546⟩,⟨Z1479,Z5358,Z1479,Z1479⟩,⟨Z2334,Z6548,Z2334,Z2334⟩,⟨(R u124 Z3302 124),(R (R Z7726 u64 64) u92 92),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4690,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u65 Z1700 65),Z5681,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2582 u52 52),Z6803,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3803,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1105,(R (R Z5027 u15 15) u79 79),Z1105,Z1105⟩,⟨Z1970,Z6074,Z1970,Z1970⟩,⟨(R u53 Z2807 53),Z7224,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4118 u15 15) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1268 121),Z5176,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2161 u46 46),(R Z6358 u92 92),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2981 121),Z7522,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4496,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u78 Z1532 78),Z5397,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2401,(R Z6588 u46 46),Z2401,Z2401⟩,⟨Z3353,(R Z7767 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z887,(R (R (R Z4911 u15 15) u79 79) u106 106),Z887,Z887⟩,⟨(R Z1787 u39 39),(R Z5756 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u116 Z2693 116),(R (R Z6880 u46 46) u64 64),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3649,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z954 91),(R (R Z4936 u15 15) u79 79),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1853 68),Z5809,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2728 53),(R Z7026 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z169 68),Z3875,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1135,(R (R Z5052 u15 15) u79 79),Z1135,Z1135⟩,⟨(R u103 Z2024 103),(R Z6168 u64 64),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R (R Z2884 u52 52) u64 64),(R (R Z7349 u46 46) u92 92),(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4174,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1322,Z5250,Z1322,Z1322⟩,⟨(R Z2238 u123 123),(R Z6448 u64 64),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R Z3180 u64 64),(R Z7617 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4588 u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5543 u106 106),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6676 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3418,(R Z7847 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3725,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R (R Z4972 u15 15) u79 79),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5855,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2748 117),Z7087,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4054 u15 15) u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1175,Z5106,Z1175,Z1175⟩,⟨(R u103 Z2058 103),Z6254,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u57 Z2921 57),(R Z7433 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z466 u14 14),Z4282,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5312,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u124 Z2285 124),(R Z6510 u92 92),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z3234 u64 64),(R Z7681 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z701 78),Z4651,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u96 (R Z1654 u92 92) 96),Z5568,(R u96 (R Z1654 u92 92) 96),(R u96 (R Z1654 u92 92) 96)⟩,⟨Z2505,(R Z6747 u64 64),Z2505,Z2505⟩,Z3475⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨(R u117 Z1067 117),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1955,Z6006,Z1955,Z1955⟩,⟨(R u117 Z2780 117),(R Z7162 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z281,(R (R Z4096 u15 15) u79 79),Z281,Z281⟩,⟨(R u96 Z1217 96),(R Z5156 u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2102 57),Z6318,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2946,(R Z7479 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z555 4),Z4417,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1497,(R Z5376 u106 106),Z1497,Z1497⟩,⟨Z2345,(R Z6553 u46 46),Z2345,Z2345⟩,⟨(R u124 Z3307 124),(R Z7744 u46 46),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u96 Z804 96),Z4706,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1729,Z5687,Z1729,Z1729⟩,⟨(R u116 Z2600 116),Z6826,(R u116 Z2600 116),(R u116 Z2600 116)⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3826,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1114,(R (R Z5031 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1974,Z6110,Z1974,Z1974⟩,⟨(R u53 Z2819 53),(R (R Z7244 u46 46) u92 92),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4126,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5182,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2196,Z6372,Z2196,Z2196⟩,⟨(R u124 (R u116 Z3089 116) 124),(R Z7530 u64 64),(R u124 (R u116 Z3089 116) 124),(R u124 (R u116 Z3089 116) 124)⟩⟩,⟨⟨Z619,Z4510,Z619,Z619⟩,⟨(R u96 Z1537 96),Z5402,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2413,Z6610,Z2413,Z2413⟩,⟨Z3372,(R Z7786 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z895,(R (R Z4915 u15 15) u79 79),Z895,Z895⟩,⟨(R Z1791 u39 39),(R Z5770 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u116 Z2698 116),(R Z6931 u64 64),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3677,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z966,(R (R Z4943 u15 15) u79 79),Z966,Z966⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5819,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u53 Z2735 53),(R (R Z7033 u46 46) u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3879,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1155,Z5068,Z1155,Z1155⟩,⟨(R u103 Z2028 103),Z6193,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u116 Z2897 116),(R Z7387 u64 64),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4190,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1336 u92 92),Z5256,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2242,Z6462,Z2242,Z2242⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R Z7629 u46 46) u64 64),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),Z4616,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u91 Z1597 91),(R Z5549 u106 106),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2485,(R Z6692 u46 46),Z2485,Z2485⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3730,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1032 53),(R (R Z4977 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1917 117),Z5862,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2752 117),(R Z7094 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z228,(R (R Z4068 u15 15) u79 79),Z228,Z228⟩,⟨Z1181,Z5113,Z1181,Z1181⟩,⟨(R u103 Z2064 103),Z6274,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u57 Z2929 57),Z7448,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4290,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),Z5332,(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z1419 u27 27) u32 32) u60 60)⟩,⟨Z2306,(R Z6524 u92 92),Z2306,Z2306⟩,⟨(R Z3258 u123 123),(R Z7688 u92 92),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4666,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 (R Z1658 u92 92) 96),Z5575,(R u96 (R Z1658 u92 92) 96),(R u96 (R Z1658 u92 92) 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6778 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3778,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1084,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1084,Z1084⟩,⟨Z1962,Z6018,Z1962,Z1962⟩,⟨(R u117 Z2784 117),Z7189,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u103 Z317 103),(R (R Z4104 u15 15) u79 79),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1224,Z5161,Z1224,Z1224⟩,⟨(R u121 Z2126 121),Z6330,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2954 57),(R Z7487 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4478,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1505,(R Z5381 u106 106),Z1505,Z1505⟩,⟨(R u78 Z2378 78),(R Z6565 u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3317,(R Z7755 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z845 65),Z4720,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1738,Z5694,Z1738,Z1738⟩,⟨Z2613,Z6845,Z2613,Z2613⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3830,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1119,(R (R Z5036 u15 15) u79 79),Z1119,Z1119⟩,⟨(R u103 Z2007 103),Z6129,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2836 117),(R Z7256 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4143,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1288,Z5192,Z1288,Z1288⟩,⟨Z2210,(R Z6386 u46 46),Z2210,Z2210⟩,⟨(R u124 (R (R Z3101 u92 92) u123 123) 124),(R Z7545 u64 64),(R u124 (R (R Z3101 u92 92) u123 123) 124),(R u124 (R (R Z3101 u92 92) u123 123) 124)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4563 u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1541 96),Z5407,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u103 Z2435 103),(R Z6628 u64 64),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3378,(R Z7795 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z903,(R (R Z4920 u15 15) u79 79),Z903,Z903⟩,⟨Z1805,(R Z5778 u106 106),Z1805,Z1805⟩,⟨(R u116 Z2705 116),(R Z6958 u64 64),(R u116 Z2705 116),(R u116 Z2705 116)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3692,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R (R Z4947 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1871,Z5837,Z1871,Z1871⟩,⟨(R u117 Z2739 117),Z7050,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3883,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1161,(R Z5078 u106 106),Z1161,Z1161⟩,⟨Z2044,Z6212,Z2044,Z2044⟩,⟨(R u116 Z2903 116),(R Z7400 u92 92),(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4230,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1340 u92 92),Z5290,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2255,Z6484,Z2255,Z2255⟩,⟨Z3207,(R Z7651 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u78 Z693 78),Z4630,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 Z1640 96),Z5555,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2492,(R Z6706 u64 64),Z2492,Z2492⟩,Z3441⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3737,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z4994 u15 15) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1945 u46 46),Z5970,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2756 53),(R (R Z7124 u46 46) u92 92),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z257,(R (R (R Z4084 u15 15) u79 79) u106 106),Z257,Z257⟩,⟨Z1198,Z5131,Z1198,Z1198⟩,⟨Z2073,(R Z6290 u64 64),Z2073,Z2073⟩,⟨(R u121 Z2934 121),(R Z7457 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4310,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1469,Z5338,Z1469,Z1469⟩,⟨(R Z2319 u46 46),Z6538,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u124 Z3295 124),(R (R Z7711 u64 64) u92 92),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4671,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1680,Z5586,Z1680,Z1680⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6789 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3786,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1093,(R (R Z5022 u15 15) u79 79),Z1093,Z1093⟩,⟨Z1966,Z6050,Z1966,Z1966⟩,⟨(R u117 Z2788 117),(R Z7201 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4114 u15 15) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1235,Z5170,Z1235,Z1235⟩,⟨Z2151,Z6340,Z2151,Z2151⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7513 u92 92),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z577 68),Z4487,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1527 96),Z5390,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u78 Z2389 78),Z6580,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3337,Z7760,Z3337,Z3337⟩⟩,⟨⟨Z859,(R (R Z4904 u15 15) u79 79),Z859,Z859⟩,⟨(R Z1762 u106 106),Z5701,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2639,(R Z6873 u64 64),Z2639,Z2639⟩,Z3582⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3837,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1124,(R (R Z5041 u15 15) u79 79),Z1124,Z1124⟩,⟨(R u103 Z2011 103),Z6140,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2847 117),(R Z7277 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4158,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1300,Z5202,Z1300,Z1300⟩,⟨Z2219,Z6409,Z2219,Z2219⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7561 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z645,(R Z4570 u106 106),Z645,Z645⟩,⟨(R u78 Z1546 78),Z5417,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2454,Z6656,Z2454,Z2454⟩,⟨Z3385,(R (R Z7814 u46 46) u64 64),Z3385,Z3385⟩⟩,⟨⟨Z914,(R (R (R Z4927 u15 15) u79 79) u106 106),Z914,Z914⟩,⟨(R u4 Z1822 4),(R Z5788 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 (R u116 Z2710 116) 124),(R (R Z6991 u64 64) u92 92),(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z941 u27 27),(R (R Z4932 u15 15) u79 79),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1836 4),Z5801,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2725 53),(R Z7015 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z166 68),Z3868,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1129,(R (R Z5047 u15 15) u79 79),Z1129,Z1129⟩,⟨(R u103 Z2021 103),Z6158,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z7306 u64 64),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨Z387,Z4168,Z387,Z387⟩,⟨Z1311,Z5231,Z1311,Z1311⟩,⟨Z2230,Z6438,Z2230,Z2230⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7596 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4584 u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5528,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6670 u64 64),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3413,(R Z7841 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3718,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1903 117),Z5846,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2744 117),Z7072,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3971,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1167,Z5087,Z1167,Z1167⟩,⟨(R Z2053 u39 39),Z6234,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u57 Z2917 57),Z7428,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4274 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R (R u91 Z1390 91) u92 92) u123 123),Z5306,(R (R (R u91 Z1390 91) u92 92) u123 123),(R (R (R u91 Z1390 91) u92 92) u123 123)⟩,⟨(R u124 Z2274 124),(R Z6493 u92 92),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3230,(R Z7674 u46 46),Z3230,Z3230⟩⟩,⟨⟨(R u78 Z698 78),Z4644,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u96 Z1648 96),Z5562,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2498,(R Z6730 u64 64),Z2498,Z2498⟩,Z3470⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3756,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z5000 u15 15) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1951,Z5990,Z1951,Z1951⟩,⟨(R u53 Z2761 53),(R Z7144 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4093 u15 15) u79 79),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1212,(R Z5152 u106 106),Z1212,Z1212⟩,⟨(R u57 Z2089 57),Z6309,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2943 121),Z7474,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4400,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1487,Z5361,Z1487,Z1487⟩,⟨Z2336,Z6549,Z2336,Z2336⟩,⟨(R u124 (R u96 Z3303 96) 124),(R (R Z7727 u46 46) u92 92),(R u124 (R u96 Z3303 96) 124),(R u124 (R u96 Z3303 96) 124)⟩⟩,⟨⟨(R u78 Z799 78),Z4692,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1706,Z5682,Z1706,Z1706⟩,⟨Z2585,(R Z6805 u64 64),Z2585,Z2585⟩,Z3534⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3805,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1108,(R (R Z5028 u15 15) u79 79),Z1108,Z1108⟩,⟨Z1971,Z6078,Z1971,Z1971⟩,⟨(R u53 Z2808 53),(R Z7226 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4119 u15 15) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1270 121),Z5177,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z6361,Z2189,Z2189⟩,⟨(R u57 Z3010 57),Z7523,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z595 u92 92),Z4498,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u78 Z1534 78),Z5398,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2402,Z6592,Z2402,Z2402⟩,⟨Z3355,(R Z7775 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z888,(R (R Z4912 u15 15) u79 79),Z888,Z888⟩,⟨(R Z1788 u39 39),(R Z5764 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 (R u116 Z2694 116) 124),(R Z6900 u64 64),(R u124 (R u116 Z2694 116) 124),(R u124 (R u116 Z2694 116) 124)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3651,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z956,(R (R Z4938 u15 15) u79 79),Z956,Z956⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5812,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u53 Z2729 53),(R Z7027 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3876,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1146,(R (R Z5053 u15 15) u79 79),Z1146,Z1146⟩,⟨(R u103 Z2025 103),Z6174,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R (R Z2885 u52 52) u64 64),(R (R Z7352 u64 64) u92 92),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z4182,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1331,Z5251,Z1331,Z1331⟩,⟨(R Z2239 u123 123),(R Z6450 u92 92),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7619 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z686 78),Z4590,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z5544 u106 106),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2481,Z6678,Z2481,Z2481⟩,⟨Z3420,(R (R Z7850 u46 46) u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3726,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R (R Z4973 u15 15) u79 79),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5856,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2749 117),Z7089,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4056 u15 15) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1177,Z5107,Z1177,Z1177⟩,⟨(R u103 Z2059 103),Z6262,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u57 Z2922 57),(R Z7434 u92 92),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z467 78),Z4286,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5328,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u124 Z2287 124),(R Z6512 u92 92),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R Z3235 u64 64),(R Z7682 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z702 78),Z4652,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u96 (R Z1655 u92 92) 96),Z5570,(R u96 (R Z1655 u92 92) 96),(R u96 (R Z1655 u92 92) 96)⟩,⟨Z2506,Z6755,Z2506,Z2506⟩,Z3488⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3763,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1957,Z6008,Z1957,Z1957⟩,⟨(R u117 Z2781 117),(R Z7167 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R (R Z4098 u15 15) u79 79),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u96 Z1219 96),Z5157,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2121 121),Z6322,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2951 57),(R Z7482 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4419,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1498,(R Z5377 u106 106),Z1498,Z1498⟩,⟨Z2346,(R Z6554 u46 46),Z2346,Z2346⟩,⟨(R u124 (R u96 Z3308 96) 124),(R Z7747 u64 64),(R u124 (R u96 Z3308 96) 124),(R u124 (R u96 Z3308 96) 124)⟩⟩,⟨⟨(R u1 Z814 1),Z4714,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1734,Z5688,Z1734,Z1734⟩,⟨(R u116 Z2601 116),(R Z6828 u64 64),(R u116 Z2601 116),(R u116 Z2601 116)⟩,Z3546⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3827,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1115,(R (R Z5032 u15 15) u79 79),Z1115,Z1115⟩,⟨Z1975,Z6114,Z1975,Z1975⟩,⟨(R u53 Z2821 53),(R Z7245 u92 92),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4127,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5185,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2197,Z6377,Z2197,Z2197⟩,⟨(R u124 Z3090 124),(R Z7538 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4512,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5403,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z6614 u46 46),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3373,(R Z7787 u46 46),Z3373,Z3373⟩⟩,⟨⟨Z897,(R (R Z4916 u15 15) u79 79),Z897,Z897⟩,⟨(R u103 Z1796 103),(R Z5772 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 (R u116 Z2700 116) 124),Z6934,(R u124 (R u116 Z2700 116) 124),(R u124 (R u116 Z2700 116) 124)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z970,(R (R Z4944 u15 15) u79 79),Z970,Z970⟩,⟨(R u68 Z1862 68),Z5821,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2736 53),(R Z7035 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3880,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1156,Z5071,Z1156,Z1156⟩,⟨(R u103 Z2029 103),Z6200,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u116 Z2898 116),(R Z7391 u64 64),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4198,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1337 u92 92),(R Z5273 u106 106),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2243,Z6470,Z2243,Z2243⟩,⟨Z3200,(R (R Z7642 u64 64) u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u78 Z690 78),Z4622,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u96 Z1634 96),(R Z5550 u106 106),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2486,(R (R Z6697 u46 46) u64 64),Z2486,Z2486⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3732,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),(R (R Z4978 u15 15) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1924,Z5864,Z1924,Z1924⟩,⟨Z2753,(R Z7106 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4074 u15 15) u79 79),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1182,Z5114,Z1182,Z1182⟩,⟨(R u103 Z2065 103),Z6276,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u121 Z2931 121),(R Z7449 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z493,Z4292,Z493,Z493⟩,⟨(R (R Z1420 u32 32) u60 60),Z5333,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2308,(R (R Z6530 u64 64) u92 92),Z2308,Z2308⟩,⟨(R Z3259 u123 123),(R (R Z7693 u46 46) u92 92),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4667,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1659,Z5576,Z1659,Z1659⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6779,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3780,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1087,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1087,Z1087⟩,⟨Z1963,Z6020,Z1963,Z1963⟩,⟨(R u117 Z2785 117),(R Z7191 u92 92),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u103 Z323 103),(R (R Z4106 u15 15) u79 79),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u96 Z1226 96),Z5164,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2128 121),Z6332,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2955 57),(R Z7500 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4482,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1507,Z5382,Z1507,Z1507⟩,⟨Z2382,(R Z6566 u64 64),Z2382,Z2382⟩,⟨Z3319,Z7756,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z849 65),Z4730,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,Z5696,Z1744,Z1744⟩,⟨(R Z2634 u52 52),(R Z6847 u64 64),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3831,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1121,(R (R Z5037 u15 15) u79 79),Z1121,Z1121⟩,⟨(R u103 Z2008 103),Z6130,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7264 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4150 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1289,Z5196,Z1289,Z1289⟩,⟨Z2212,Z6390,Z2212,Z2212⟩,⟨Z3105,(R Z7553 u46 46),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z633 78),(R Z4564 u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5411,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R u103 Z2438 103),Z6634,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3380,(R Z7804 u46 46),Z3380,Z3380⟩⟩,⟨⟨Z908,(R (R Z4921 u15 15) u79 79),Z908,Z908⟩,⟨(R u103 Z1808 103),(R Z5782 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u124 (R u116 Z2706 116) 124),(R Z6970 u64 64),(R u124 (R u116 Z2706 116) 124),(R u124 (R u116 Z2706 116) 124)⟩,Z3629⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),(R (R Z4948 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1879 53),Z5838,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2740 117),(R Z7052 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3884,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1162,Z5081,Z1162,Z1162⟩,⟨Z2046,Z6214,Z2046,Z2046⟩,⟨(R u116 Z2904 116),Z7401,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z436,Z4238,Z436,Z436⟩,⟨(R u91 Z1379 91),Z5294,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2264,(R Z6489 u64 64),Z2264,Z2264⟩,⟨Z3208,(R Z7659 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u78 Z694 78),Z4632,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u96 Z1641 96),Z5557,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2493,(R Z6708 u64 64),Z2493,Z2493⟩,Z3443⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3738,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z4995 u15 15) u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1946 u46 46),Z5974,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2757 53),(R (R Z7127 u64 64) u92 92),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4086 u15 15) u79 79),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1203 u32 32),Z5134,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2076,(R Z6292 u64 64),Z2076,Z2076⟩,⟨(R u121 Z2939 121),Z7462,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z529 91),Z4374,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1471,Z5339,Z1471,Z1471⟩,⟨(R Z2320 u46 46),Z6541,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u124 (R u96 Z3297 96) 124),(R (R Z7719 u46 46) u92 92),(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4678,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u65 Z1689 65),(R Z5665 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6792 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3506⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3787,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1098,(R (R Z5023 u15 15) u79 79),Z1098,Z1098⟩,⟨Z1967,Z6054,Z1967,Z1967⟩,⟨(R u117 Z2789 117),Z7212,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4115 u15 15) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1242 57),Z5171,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2152,(R Z6346 u64 64),Z2152,Z2152⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7517 u92 92),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u68 Z581 68),Z4488,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1528 96),Z5393,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u78 Z2390 78),Z6582,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3341,(R Z7762 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z864,(R (R Z4905 u15 15) u79 79),Z864,Z864⟩,⟨(R Z1763 u106 106),Z5703,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u116 Z2646 116),(R Z6874 u46 46),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3839,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1125,(R (R Z5042 u15 15) u79 79),Z1125,Z1125⟩,⟨(R u103 Z2012 103),Z6146,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7280,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4160,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1302,Z5203,Z1302,Z1302⟩,⟨Z2220,Z6418,Z2220,Z2220⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7563 u46 46) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4572 u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1553,(R Z5522 u106 106),Z1553,Z1553⟩,⟨Z2459,(R Z6658 u46 46),Z2459,Z2459⟩,⟨Z3386,(R Z7833 u46 46),Z3386,Z3386⟩⟩,⟨⟨Z915,(R (R Z4928 u15 15) u79 79),Z915,Z915⟩,⟨(R u4 Z1825 4),Z5790,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u116 Z2715 116),(R Z6997 u46 46),(R u116 Z2715 116),(R u116 Z2715 116)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3645,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z948 91),(R (R Z4933 u15 15) u79 79),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1848 68),Z5805,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2726 53),(R Z7021 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z167 68),Z3873,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1132,(R (R Z5049 u15 15) u79 79),Z1132,Z1132⟩,⟨(R u103 Z2022 103),Z6160,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2882 u52 52),(R Z7319 u64 64),(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u1 Z389 1),Z4170,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1313,Z5233,Z1313,Z1313⟩,⟨Z2233,(R Z6445 u64 64),Z2233,Z2233⟩,⟨Z3158,(R Z7604 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z683 78),(R Z4586 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1581 96),Z5530,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2476 u46 46),(R Z6672 u64 64),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3415,(R Z7843 u46 46),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R (R Z4970 u15 15) u79 79),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u117 Z1905 117),Z5849,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2745 117),(R Z7081 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4050 u15 15) u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1169,Z5103,Z1169,Z1169⟩,⟨(R Z2055 u39 39),Z6246,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u57 Z2918 57),Z7429,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4275 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),Z5308,(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R (R u91 Z1391 91) u92 92) u123 123)⟩,⟨(R u124 Z2276 124),(R Z6494 u92 92),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3232 u64 64),(R Z7677 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z699 78),Z4646,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u96 Z1652 96),Z5564,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2503,Z6734,Z2503,Z2503⟩,Z3471⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3758,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z5001 u15 15) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1952,Z5998,Z1952,Z1952⟩,⟨(R u53 Z2762 53),(R Z7151 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4094 u15 15) u79 79),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u96 Z1213 96),(R Z5153 u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2095 57),Z6310,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2944 121),(R Z7475 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4406,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1495,Z5362,Z1495,Z1495⟩,⟨Z2342,Z6550,Z2342,Z2342⟩,⟨(R u96 Z3305 96),(R (R (R Z7729 u46 46) u64 64) u92 92),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4702,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1712,Z5683,Z1712,Z1712⟩,⟨(R u116 Z2598 116),(R Z6817 u64 64),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3536⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3806,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1110,(R (R Z5029 u15 15) u79 79),Z1110,Z1110⟩,⟨Z1972,(R Z6098 u64 64),Z1972,Z1972⟩,⟨(R u53 Z2810 53),Z7235,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4120 u15 15) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1271 121),Z5179,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,Z6362,Z2194,Z2194⟩,⟨(R u57 Z3011 57),(R Z7527 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z599,Z4506,Z599,Z599⟩,⟨Z1535,Z5399,Z1535,Z1535⟩,⟨Z2404,Z6602,Z2404,Z2404⟩,⟨Z3357,(R Z7781 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z889,(R (R Z4913 u15 15) u79 79),Z889,Z889⟩,⟨Z1789,(R Z5768 u106 106),Z1789,Z1789⟩,⟨(R u116 Z2695 116),Z6914,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3671,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z958 91),(R (R Z4940 u15 15) u79 79),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1857 68),Z5816,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2731 53),(R Z7030 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3877,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1151,(R (R Z5056 u15 15) u79 79),Z1151,Z1151⟩,⟨(R u103 Z2026 103),Z6182,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u116 Z2891 116),(R Z7361 u64 64),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4186,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1334,Z5253,Z1334,Z1334⟩,⟨(R Z2240 u123 123),Z6453,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7622 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z4594,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1588 96),(R Z5545 u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2482,Z6680,Z2482,Z2482⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3727,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R (R Z4974 u15 15) u79 79),Z1023,Z1023⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5858,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2750 117),(R Z7091 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4058 u15 15) u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1178,Z5108,Z1178,Z1178⟩,⟨(R u103 Z2060 103),Z6270,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z2927 57),(R (R Z7443 u64 64) u92 92),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4287,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R (R Z1417 u27 27) u32 32) u60 60),(R Z5330 u106 106),(R (R (R Z1417 u27 27) u32 32) u60 60),(R (R (R Z1417 u27 27) u32 32) u60 60)⟩,⟨(R Z2290 u106 106),(R Z6514 u92 92),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3237,(R (R Z7684 u46 46) u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u78 Z704 78),Z4654,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u96 Z1656 96),Z5571,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6761,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3775,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1070,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1070,Z1070⟩,⟨Z1959,Z6010,Z1959,Z1959⟩,⟨(R u117 Z2782 117),(R (R Z7169 u46 46) u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z4100 u15 15) u79 79),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u96 Z1222 96),Z5158,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2123 121),Z6326,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2952 57),(R Z7483 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4474 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1499,(R Z5378 u106 106),Z1499,Z1499⟩,⟨Z2347,Z6557,Z2347,Z2347⟩,⟨(R u124 (R u96 Z3309 96) 124),(R Z7753 u64 64),(R u124 (R u96 Z3309 96) 124),(R u124 (R u96 Z3309 96) 124)⟩⟩,⟨⟨(R u65 Z840 65),Z4716,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1735,Z5689,Z1735,Z1735⟩,⟨(R u116 Z2602 116),(R (R Z6838 u64 64) u92 92),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3547⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3828,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1116,(R (R Z5034 u15 15) u79 79),Z1116,Z1116⟩,⟨Z1976,Z6122,Z1976,Z1976⟩,⟨(R u117 Z2834 117),(R (R Z7247 u64 64) u92 92),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4134,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),Z5188,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,Z6378,Z2198,Z2198⟩,⟨(R u124 (R u116 Z3092 116) 124),Z7540,(R u124 (R u116 Z3092 116) 124),(R u124 (R u116 Z3092 116) 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4558 u106 106),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 Z1539 96),Z5404,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u103 Z2429 103),Z6618,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3375,(R Z7791 u46 46),Z3375,Z3375⟩⟩,⟨⟨Z899,(R (R Z4917 u15 15) u79 79),Z899,Z899⟩,⟨(R u103 Z1802 103),(R Z5775 u106 106),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u124 (R u116 Z2701 116) 124),Z6940,(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z973 4),(R (R Z4945 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5824,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u117 Z2737 117),Z7038,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z175,Z3881,Z175,Z175⟩,⟨Z1158,Z5072,Z1158,Z1158⟩,⟨Z2030,Z6202,Z2030,Z2030⟩,⟨Z2899,(R Z7392 u46 46),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z424 65),Z4206,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1338 u92 92),Z5281,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2247,Z6474,Z2247,Z2247⟩,⟨Z3205,(R Z7648 u46 46),Z3205,Z3205⟩⟩,⟨⟨(R u78 Z691 78),Z4626,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 Z1635 96),Z5551,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2487,(R (R Z6698 u46 46) u64 64),Z2487,Z2487⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1039 53),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1931,Z5871,Z1931,Z1931⟩,⟨(R u53 Z2754 53),(R Z7117 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4076 u15 15) u79 79),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1186,(R Z5128 u106 106),Z1186,Z1186⟩,⟨(R u103 Z2066 103),(R Z6278 u46 46),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u121 Z2932 121),Z7450,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4298,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1447,Z5334,Z1447,Z1447⟩,⟨(R Z2316 u46 46),(R (R Z6532 u64 64) u92 92),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3263 u123 123),(R (R Z7696 u64 64) u92 92),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4668,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u1 Z1663 1),Z5582,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6781,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3782,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1088,Z1088⟩,⟨Z1964,(R Z6026 u64 64),Z1964,Z1964⟩,⟨(R u117 Z2786 117),(R Z7198 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4108 u15 15) u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1228 96),Z5165,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2131 u106 106),(R Z6334 u46 46),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2956 57),Z7509,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4484,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1509,Z5383,Z1509,Z1509⟩,⟨(R u78 Z2383 78),(R Z6568 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3323,(R Z7758 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z851 65),Z4731,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u106 106),Z5697,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2635 u52 52),(R Z6852 u46 46),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3833,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1122,(R (R Z5038 u15 15) u79 79),Z1122,Z1122⟩,⟨(R u103 Z2009 103),Z6136,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2845 117),Z7269,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4152 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1294,(R Z5198 u106 106),Z1294,Z1294⟩,⟨Z2216,(R Z6398 u64 64),Z2216,Z2216⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7556 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4566 u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u78 Z1543 78),Z5413,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u103 Z2444 103),(R Z6652 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3382,(R Z7807 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z911,(R (R Z4923 u15 15) u79 79),Z911,Z911⟩,⟨Z1815,(R Z5784 u106 106),Z1815,Z1815⟩,⟨(R u124 (R u116 Z2707 116) 124),Z6976,(R u124 (R u116 Z2707 116) 124),(R u124 (R u116 Z2707 116) 124)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),(R (R Z4950 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1888 53),Z5839,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2741 117),(R Z7064 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z188 1),Z3885,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1163,Z5082,Z1163,Z1163⟩,⟨Z2047,Z6222,Z2047,Z2047⟩,⟨Z2905,(R Z7410 u64 64),Z2905,Z2905⟩⟩,⟨⟨Z440,Z4246,Z440,Z440⟩,⟨(R u91 Z1381 91),Z5296,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2266 u60 60),(R Z6490 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3209,Z7662,Z3209,Z3209⟩⟩,⟨⟨(R u78 Z695 78),Z4634,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u96 Z1642 96),Z5558,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2494,Z6716,Z2494,Z2494⟩,Z3445⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3739,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z4996 u15 15) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1948 u46 46),Z5982,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2758 53),Z7128,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4088 u15 15) u79 79),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1208 u32 32),Z5136,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2082,Z6294,Z2082,Z2082⟩,⟨(R u121 Z2940 121),Z7463,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4382 u106 106),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1472,Z5356,Z1472,Z1472⟩,⟨Z2325,Z6545,Z2325,Z2325⟩,⟨(R u96 Z3300 96),(R (R Z7722 u64 64) u92 92),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4686,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u65 Z1692 65),Z5679,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z6798,Z2560,Z2560⟩,Z3527⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3789,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1101,(R (R Z5024 u15 15) u79 79),Z1101,Z1101⟩,⟨Z1968,Z6061,Z1968,Z1968⟩,⟨Z2805,(R Z7214 u64 64),Z2805,Z2805⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4116 u15 15) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1244 57),Z5173,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2157 u46 46),(R Z6348 u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2977 121),(R (R Z7518 u46 46) u92 92),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4490,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5395,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u78 Z2394 78),Z6584,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3351,(R Z7763 u46 46),Z3351,Z3351⟩⟩,⟨⟨Z882,(R (R Z4907 u15 15) u79 79),Z882,Z882⟩,⟨(R Z1764 u106 106),Z5704,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u116 Z2649 116),(R Z6877 u64 64),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3854,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1126,(R (R Z5043 u15 15) u79 79),Z1126,Z1126⟩,⟨(R u103 Z2013 103),Z6148,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2859,(R Z7282 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z378 68),Z4162,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1304,Z5206,Z1304,Z1304⟩,⟨Z2222,Z6422,Z2222,Z2222⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7577 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4574 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1568,Z5524,Z1568,Z1568⟩,⟨Z2461,(R Z6660 u46 46),Z2461,Z2461⟩,⟨Z3388,(R Z7836 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z916,(R (R Z4929 u15 15) u79 79),Z916,Z916⟩,⟨(R u4 Z1827 4),Z5794,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2721 53),(R Z7000 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z952 91),(R (R Z4935 u15 15) u79 79),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1851 68),Z5806,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2727 53),(R Z7023 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z168 68),Z3874,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1134,(R (R Z5050 u15 15) u79 79),Z1134,Z1134⟩,⟨(R u103 Z2023 103),(R Z6166 u64 64),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2883 u64 64),(R Z7342 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4171,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1319,Z5234,Z1319,Z1319⟩,⟨(R Z2236 u123 123),(R Z6446 u64 64),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7611 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4587 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u96 Z1583 96),Z5531,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6674 u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3417,(R (R Z7845 u46 46) u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3722,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),(R (R Z4971 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1907 117),Z5852,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2747 117),Z7086,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4052 u15 15) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1172,(R Z5105 u106 106),Z1172,Z1172⟩,⟨(R u103 Z2057 103),Z6253,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u57 Z2920 57),(R Z7430 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z464,(R Z4276 u106 106),Z464,Z464⟩,⟨(R (R (R u91 Z1392 91) u92 92) u123 123),Z5309,(R (R (R u91 Z1392 91) u92 92) u123 123),(R (R (R u91 Z1392 91) u92 92) u123 123)⟩,⟨(R u124 Z2278 124),(R Z6502 u92 92),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3233 u64 64),(R Z7678 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z700 78),Z4648,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u96 (R Z1653 u92 92) 96),Z5566,(R u96 (R Z1653 u92 92) 96),(R u96 (R Z1653 u92 92) 96)⟩,⟨Z2504,Z6736,Z2504,Z2504⟩,Z3472⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3759,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1954,Z6000,Z1954,Z1954⟩,⟨(R u53 Z2763 53),(R Z7159 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z277,(R (R Z4095 u15 15) u79 79),Z277,Z277⟩,⟨(R u96 Z1216 96),(R Z5155 u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 Z2100 57),Z6314,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7478 u64 64),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u4 Z554 4),Z4414,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1496,(R Z5375 u106 106),Z1496,Z1496⟩,⟨Z2344,Z6552,Z2344,Z2344⟩,⟨(R u96 Z3306 96),(R (R Z7731 u64 64) u92 92),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨(R u96 Z803 96),Z4704,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1724,Z5685,Z1724,Z1724⟩,⟨(R u116 Z2599 116),Z6823,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3538⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3823,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1113,(R (R Z5030 u15 15) u79 79),Z1113,Z1113⟩,⟨Z1973,(R Z6100 u64 64),Z1973,Z1973⟩,⟨(R u53 Z2817 53),(R Z7237 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4122,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5181,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2195,Z6370,Z2195,Z2195⟩,⟨(R u57 Z3013 57),Z7528,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z618,Z4508,Z618,Z618⟩,⟨(R u78 Z1536 78),Z5401,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2407,Z6606,Z2407,Z2407⟩,⟨Z3359,(R Z7783 u46 46),Z3359,Z3359⟩⟩,⟨⟨Z890,(R (R Z4914 u15 15) u79 79),Z890,Z890⟩,⟨(R Z1790 u39 39),(R Z5769 u106 106),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u124 (R u116 Z2697 116) 124),(R Z6916 u64 64),(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3675,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z961 91),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1859 68),Z5817,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2732 53),(R Z7031 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3878,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1153,Z5065,Z1153,Z1153⟩,⟨(R u103 Z2027 103),Z6186,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u116 Z2892 116),(R Z7369 u64 64),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4187,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1335 u92 92),Z5254,(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨(R Z2241 u123 123),Z6454,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R Z3183 u46 46),(R Z7627 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u78 Z688 78),Z4606,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u91 Z1590 91),(R Z5547 u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2484,(R Z6690 u46 46),Z2484,Z2484⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1027 53),(R (R Z4975 u15 15) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1914 117),Z5859,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2751 117),Z7092,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z225,(R (R Z4066 u15 15) u79 79),Z225,Z225⟩,⟨Z1179,Z5111,Z1179,Z1179⟩,⟨(R u103 Z2061 103),Z6272,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u57 Z2928 57),Z7447,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4288,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1418 u27 27) u60 60),Z5331,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2295,(R (R Z6518 u46 46) u92 92),Z2295,Z2295⟩,⟨Z3247,(R Z7686 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z758,Z4660,Z758,Z758⟩,⟨(R u96 (R Z1657 u92 92) 96),Z5573,(R u96 (R Z1657 u92 92) 96),(R u96 (R Z1657 u92 92) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6763 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3491⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3776,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1076,Z1076⟩,⟨Z1961,(R Z6014 u46 46),Z1961,Z1961⟩,⟨(R u117 Z2783 117),(R Z7187 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u103 Z311 103),(R (R Z4102 u15 15) u79 79),(R u103 Z311 103),(R u103 Z311 103)⟩,⟨(R u96 Z1223 96),Z5160,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2125 121),Z6328,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2953 57),(R (R Z7485 u46 46) u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4476 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1500,(R Z5380 u106 106),Z1500,Z1500⟩,⟨Z2376,Z6560,Z2376,Z2376⟩,⟨(R u96 Z3310 96),Z7754,(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩,⟨⟨(R u65 Z843 65),Z4718,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1736,Z5691,Z1736,Z1736⟩,⟨Z2611,(R Z6844 u46 46),Z2611,Z2611⟩,Z3548⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3829,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1118,(R (R Z5035 u15 15) u79 79),Z1118,Z1118⟩,⟨(R u103 Z2005 103),(R Z6126 u92 92),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7254,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4142,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1280 121),Z5189,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,Z6382,Z2207,Z2207⟩,⟨(R u124 (R u116 Z3095 116) 124),(R Z7542 u46 46),(R u124 (R u116 Z3095 116) 124),(R u124 (R u116 Z3095 116) 124)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4560 u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5406,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u103 Z2432 103),(R Z6626 u64 64),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3376,(R (R Z7793 u46 46) u64 64),Z3376,Z3376⟩⟩,⟨⟨Z901,(R (R Z4919 u15 15) u79 79),Z901,Z901⟩,⟨(R u103 Z1803 103),(R Z5777 u106 106),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u124 (R u116 Z2703 116) 124),(R Z6945 u64 64),(R u124 (R u116 Z2703 116) 124),(R u124 (R u116 Z2703 116) 124)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R (R Z4946 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5826,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u117 Z2738 117),(R Z7042 u92 92),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3882,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1160,Z5076,Z1160,Z1160⟩,⟨Z2042,Z6210,Z2042,Z2042⟩,⟨(R u116 Z2902 116),(R (R Z7394 u46 46) u64 64),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4214 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1339,Z5286,Z1339,Z1339⟩,⟨Z2253,(R Z6478 u46 46),Z2253,Z2253⟩,⟨Z3206,Z7649,Z3206,Z3206⟩⟩,⟨⟨(R u78 Z692 78),Z4628,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u96 Z1636 96),Z5552,(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨Z2491,(R (R Z6700 u46 46) u64 64),Z2491,Z2491⟩,Z3430⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨(R u53 Z1041 53),(R (R Z4993 u15 15) u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1937,Z5914,Z1937,Z1937⟩,⟨(R u53 Z2755 53),(R Z7119 u92 92),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z254 u14 14),(R (R (R Z4082 u15 15) u79 79) u106 106),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1195,Z5129,Z1195,Z1195⟩,⟨Z2070,Z6284,Z2070,Z2070⟩,⟨(R u121 Z2933 121),(R Z7452 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4306,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1450,Z5336,Z1450,Z1450⟩,⟨(R Z2318 u46 46),Z6537,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u96 Z3294 96),(R (R Z7704 u64 64) u92 92),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4670,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u1 Z1672 1),Z5583,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6787,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3500⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3783,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1090,(R (R Z5021 u15 15) u79 79),Z1090,Z1090⟩,⟨Z1965,(R Z6028 u64 64),Z1965,Z1965⟩,⟨(R u117 Z2787 117),Z7199,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z334,(R (R Z4113 u15 15) u79 79),Z334,Z334⟩,⟨Z1231,Z5168,Z1231,Z1231⟩,⟨Z2140,Z6338,Z2140,Z2140⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7511 u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z574 68),Z4486,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1518,Z5389,Z1518,Z1518⟩,⟨(R u78 Z2384 78),Z6578,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3331,(R Z7759 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z854 65),Z4732,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1761,Z5700,Z1761,Z1761⟩,⟨(R Z2636 u52 52),(R Z6855 u64 64),(R Z2636 u52 52),(R Z2636 u52 52)⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3835,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1123,(R (R Z5040 u15 15) u79 79),Z1123,Z1123⟩,⟨(R u103 Z2010 103),Z6138,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7275,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4154,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1299,Z5200,Z1299,Z1299⟩,⟨Z2217,(R Z6400 u64 64),Z2217,Z2217⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7560 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4568 u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u78 Z1545 78),Z5414,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2450 u79 79),Z6654,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3384,(R Z7812 u46 46),Z3384,Z3384⟩⟩,⟨⟨Z913,(R (R Z4925 u15 15) u79 79),Z913,Z913⟩,⟨Z1818,(R Z5785 u106 106),Z1818,Z1818⟩,⟨(R u124 (R u116 Z2709 116) 124),(R Z6981 u64 64),(R u124 (R u116 Z2709 116) 124),(R u124 (R u116 Z2709 116) 124)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3712,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z987 4),(R (R Z4951 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1891 53),Z5841,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2742 117),Z7068,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3886,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1165,Z5083,Z1165,Z1165⟩,⟨Z2050,Z6224,Z2050,Z2050⟩,⟨Z2909,(R Z7412 u92 92),Z2909,Z2909⟩⟩,⟨⟨Z450,Z4258,Z450,Z450⟩,⟨(R u91 Z1384 91),Z5303,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2267 u60 60),(R Z6491 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3211,(R Z7666 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z696 78),Z4636,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1646 96),Z5559,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2495,Z6719,Z2495,Z2495⟩,Z3446⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3741,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z4997 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1949 u46 46),(R Z5986 u92 92),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2759 53),(R Z7133 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z264,(R (R Z4090 u15 15) u79 79),Z264,Z264⟩,⟨(R u96 Z1210 96),Z5137,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2083,Z6302,Z2083,Z2083⟩,⟨(R u121 Z2941 121),(R Z7467 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4384 u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1473,Z5357,Z1473,Z1473⟩,⟨Z2332,Z6546,Z2332,Z2332⟩,⟨(R u124 Z3301 124),(R (R Z7723 u46 46) u92 92),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u78 Z797 78),Z4688,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1694 65),Z5680,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2581 u52 52),Z6800,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3530⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3801,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1103,(R (R Z5025 u15 15) u79 79),Z1103,Z1103⟩,⟨Z1969,Z6070,Z1969,Z1969⟩,⟨Z2806,Z7220,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4117 u15 15) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5174,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2159 u46 46),Z6354,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2979 121),(R (R Z7521 u64 64) u92 92),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4494,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1530 96),Z5396,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2395 u106 106),(R Z6586 u46 46),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3352,(R (R Z7765 u46 46) u64 64),Z3352,Z3352⟩⟩,⟨⟨Z885,(R (R Z4909 u15 15) u79 79),Z885,Z885⟩,⟨Z1765,Z5707,Z1765,Z1765⟩,⟨(R Z2665 u123 123),(R Z6878 u46 46),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3861,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1127,(R (R Z5045 u15 15) u79 79),Z1127,Z1127⟩,⟨(R u103 Z2016 103),Z6150,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2875,(R Z7287 u46 46),Z2875,Z2875⟩⟩,⟨⟨(R u68 Z379 68),Z4163,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1305,Z5207,Z1305,Z1305⟩,⟨Z2224,Z6426,Z2224,Z2224⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7587 u64 64) u92 92),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4576 u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z5525,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨Z2463,Z6662,Z2463,Z2463⟩,⟨Z3390,(R Z7837 u46 46),Z3390,Z3390⟩⟩,⟨⟨Z917,(R (R Z4930 u15 15) u79 79),Z917,Z917⟩,⟨(R u4 Z1831 4),Z5796,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2722 53),(R Z7005 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29744 ok29744)
