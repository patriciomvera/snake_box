import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s36715 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14093884496544902398014) (lf 101165807632416) (lf 90117)) (node (lf 88859811120682653817520134) (lf 123154228576302) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023109831) (lf 927836086473244716) (lf 127008023109831) (lf 127008023109831)) (node (lf 8523604047) (lf 5682236762817187397644) (lf 8523604047) (lf 8523604047))) (node (node (lf 1646745) (lf 3375413) (lf 127555160834096) (lf 1646745)) (node (lf 8707709976289488486540) (lf 963882479369502796) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644900102929465414) (lf 1008922871206674478) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129454243913) (lf 7674539167076483022862) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10134659219) (lf 3359079) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 123156845821996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 1117009263874179126) (lf 14430150867) (lf 14430150867)) (node (lf 7584211047) (lf 91269397528596) (lf 7584211047) (lf 7584211047))) (node (node (lf 50031738707979) (lf 12483338298) (lf 50031738707979) (lf 50031738707979)) (node (lf 103916399665325) (lf 138552156323916) (lf 103916399665325) (lf 103916399665325)) (node (lf 66526426882073) (lf 1080980466318393428) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980582645) (lf 101165136543766) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1204359) (lf 3514795) (lf 6789194542823244169252) (lf 1204359)) (node (lf 3825606697) (lf 963869282075574277) (lf 3825606697) (lf 3825606697)) (node (lf 7047159881) (lf 7896134299634698403884) (lf 7047159881) (lf 7047159881)) (node (lf 53332689952801) (lf 8191048000041778364428) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 13624369291) (lf 3440955) (lf 108864268189756) (lf 13624369291)) (node (lf 62125695688745) (lf 1135020364721520718) (lf 62125695688745) (lf 62125695688745)) (node (lf 131406606491847) (lf 98962086740020) (lf 131406606491847) (lf 131406606491847)) (node (lf 16175145161) (lf 7305658328797149446158) (lf 16175145161) (lf 16175145161))) (node (node (lf 117108257235091) (lf 3441009) (lf 117108257235091) (lf 117108257235091)) (node (lf 1515577) (lf 16107044910) (lf 1515577) (lf 1515577)) (node (lf 119311307530389) (lf 8855355991966666555450) (lf 119311307530389) (lf 119311307530389)) (node (lf 1144046262788341966) (lf 107762072190996) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 6375858209) (lf 737285) (lf 6375858209) (lf 6375858209)) (node (lf 8523341879) (lf 136353669906516) (lf 8523341879) (lf 8523341879)) (node (lf 136903762043033) (lf 9372026971011221946454) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523800663) (lf 127553416003606) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1351813) (lf 3195157) (lf 8191147093527231856678) (lf 1351813)) (node (lf 3959808043) (lf 112159112134710) (lf 3959808043) (lf 3959808043)) (node (lf 13893214411) (lf 927840484519739438) (lf 13893214411) (lf 13893214411)) (node (lf 811075) (lf 103363488743436) (lf 811075) (lf 811075))) (node (node (lf 5301985295) (lf 3260743) (lf 118760409858116) (lf 5301985295)) (node (lf 3959873587) (lf 1008923973201428566) (lf 3959873587) (lf 3959873587)) (node (lf 62127843418185) (lf 9298086853637220974644) (lf 62127843418185) (lf 62127843418185)) (node (lf 811051) (lf 8191210130727875624974) (lf 811051) (lf 811051))) (node (node (lf 83573018345606) (lf 3219847) (lf 83573018345606) (lf 83573018345606)) (node (lf 16711622809) (lf 139650057355316) (lf 16711622809) (lf 16711622809)) (node (lf 48934106488855) (lf 9298239979323086733370) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085498367919390896) (lf 8559982887014198624278) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 6509830161) (lf 17046683653) (lf 6509830161) (lf 6509830161)) (node (lf 104466222612640) (lf 126458870415456) (lf 104466222612640) (lf 104466222612640)) (node (lf 104576584825607806998102042) (lf 16845471756) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 13872496543863466033208) (lf 8191147086930162090010) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 598021) (lf 3309861) (lf 122056931524646) (lf 598021)) (node (lf 97318390292645) (lf 139646903238710) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323589) (lf 138546787041326) (lf 130306155323589) (lf 130306155323589)) (node (lf 61029808136231) (lf 6124994650483552600078) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5436219409) (lf 3424599) (lf 5436219409) (lf 5436219409)) (node (lf 93091568007182266614972436) (lf 1135033558995271782) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 132506252353741) (lf 8855473082258443518004) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584194637) (lf 8191048004439824875540) (lf 7584194637) (lf 7584194637))) (node (node (lf 10268893333) (lf 116557158711303) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150620029098) (lf 117660227125306) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122609976631447) (lf 9371909873022863589454) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007251) (lf 6494001593950499291158) (lf 2007251) (lf 2007251))) (node (node (lf 10773096719422698307588) (lf 98959536537605) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13758931139) (lf 94561624244268) (lf 13758931139) (lf 13758931139)) (node (lf 6510338139) (lf 11812167728) (lf 6510338139) (lf 6510338139)) (node (lf 1007707) (lf 114359544709146) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 155655) (lf 140204310388927) (lf 7674701306558673305632) (lf 155655)) (node (lf 1035920284480454790) (lf 136348368306222) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486466157489772093574) (lf 1008900880973873196) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 140202699579599) (lf 5903624713299868942348) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1006739467) (lf 3522869) (lf 7969840217733447778360) (lf 1006739467)) (node (lf 26941189349391) (lf 1080976068271767557) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858300615) (lf 1080981565829988398) (lf 114912858300615) (lf 114912858300615)) (node (lf 108807751488355205487591464) (lf 6493974567954688507918) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10403111059) (lf 3506535) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424645268) (lf 138550008840236) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 1135024762163740726) (lf 14430134419) (lf 14430134419)) (node (lf 8523735143) (lf 6936804515414115024916) (lf 8523735143) (lf 8523735143))) (node (node (lf 12483518602) (lf 13691297868) (lf 12483518602) (lf 12483518602)) (node (lf 16980091053) (lf 13825163342) (lf 16980091053) (lf 16980091053)) (node (lf 103971162662587912732344344) (lf 9298239993616737894484) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2072821) (lf 7674701301061115166742) (lf 2072821) (lf 2072821)))) (node (node (node (lf 1335435) (lf 3211529) (lf 7674674287159932289060) (lf 1335435)) (node (lf 11879653543) (lf 1008905281503756340) (lf 11879653543) (lf 11879653543)) (node (lf 15638012103) (lf 8855401020266358947884) (lf 15638012103) (lf 15638012103)) (node (lf 53332287299617) (lf 6493974566855176880140) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 9887797105876965343236) (lf 3244349) (lf 127555966140476) (lf 9887797105876965343236)) (node (lf 11216124826914660876304) (lf 116557158760532) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8781650092566125297862) (lf 1144013269854765108) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905372803273) (lf 6789194530728616263694) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 954846693886673028) (lf 3359091) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 66524279119913) (lf 12080037940) (lf 66524279119913) (lf 66524279119913)) (node (lf 134704738771093) (lf 9298086856935755857978) (lf 134704738771093) (lf 134704738771093)) (node (lf 13577312605488510992432) (lf 122055723565076) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 4228079631) (lf 15033491552) (lf 4228079631) (lf 4228079631)) (node (lf 12819341497) (lf 123159664394326) (lf 12819341497) (lf 12819341497)) (node (lf 136903762026697) (lf 1144037459110920282) (lf 136903762026697) (lf 136903762026697)) (node (lf 7986667575) (lf 6936696432321592819738) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 319495) (lf 3326229) (lf 7010591501604692099110) (lf 319495)) (node (lf 11611234443) (lf 116557158711350) (lf 11611234443) (lf 11611234443)) (node (lf 13893197963) (lf 1035926877187244078) (lf 13893197963) (lf 13893197963)) (node (lf 16443580613) (lf 108861046964236) (lf 16443580613) (lf 16443580613))) (node (node (lf 113259362508934) (lf 3359055) (lf 118760544075846) (lf 113259362508934)) (node (lf 12148170899) (lf 1144031961552699397) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461298454544) (lf 8855392017465150701620) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056429) (lf 114358739402766) (lf 2056429) (lf 2056429))) (node (node (lf 117657878806662) (lf 3441021) (lf 117657878806662) (lf 117657878806662)) (node (lf 33539064422427) (lf 14227767350) (lf 33539064422427) (lf 33539064422427)) (node (lf 103367511432038939215151126) (lf 954875277229064268) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958563) (lf 6936696430122569564182) (lf 958563) (lf 958563))) (node (node (lf 123156108083344) (lf 810742499852582956) (lf 123156108083344) (lf 123156108083344)) (node (lf 4765294659) (lf 139653010145376) (lf 4765294659) (lf 4765294659)) (node (lf 6107603021) (lf 16845488142) (lf 6107603021) (lf 6107603021)) (node (lf 136905641238745) (lf 101165404979226) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1187975) (lf 3391789) (lf 8560118009296671146032) (lf 1187975)) (node (lf 103915460059277) (lf 963872580610506757) (lf 103915460059277) (lf 103915460059277)) (node (lf 1062963875027697860) (lf 102260621656110) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 108203214782563297027211302) (lf 7010438366023221690382) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14026940559) (lf 3227993) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740197) (lf 1135043454465704056) (lf 101716973740197) (lf 101716973740197)) (node (lf 132506252353681) (lf 9372080995515052818484) (lf 132506252353681) (lf 132506252353681)) (node (lf 7315497005) (lf 6936696429023057936404) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805780629) (lf 139647037456389) (lf 10805780629) (lf 10805780629)) (node (lf 9224227823600260169882) (lf 131953878499386) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135804653068439) (lf 1144027563506221134) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023603) (lf 7305658333195195957270) (lf 2023603) (lf 2023603))) (node (node (lf 11611185315) (lf 102263641554990) (lf 11611185315) (lf 11611185315)) (node (lf 14295834821) (lf 1080958476085477420) (lf 14295834821) (lf 14295834821)) (node (lf 69825498701903) (lf 16845832248) (lf 69825498701903) (lf 69825498701903)) (node (lf 2056379) (lf 127553684439066) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 548875) (lf 1148555360443678910) (lf 107762877497376) (lf 548875)) (node (lf 1384489) (lf 139646432821253) (lf 1384489) (lf 1384489)) (node (lf 5436416071) (lf 7822257251347178405932) (lf 5436416071) (lf 5436416071)) (node (lf 139653010940110) (lf 81373255860236) (lf 139653010940110) (lf 139653010940110))) (node (node (lf 9597722763) (lf 3522871) (lf 108863999754296) (lf 9597722763)) (node (lf 34637770711055) (lf 1144026463994478597) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967751) (lf 131948912263214) (lf 131405666967751) (lf 131405666967751)) (node (lf 15638257865) (lf 7231844330904412749838) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161240211) (lf 3309929) (lf 14161240211) (lf 14161240211)) (node (lf 34638307680295) (lf 12482723886) (lf 34638307680295) (lf 34638307680295)) (node (lf 48933972369429) (lf 1135030259721961526) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523735087) (lf 101165002326036) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214813711) (lf 13825515598) (lf 2214813711) (lf 2214813711)) (node (lf 34638576148527) (lf 136353267253326) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709622509781) (lf 1144031961552732246) (lf 123709622509781) (lf 123709622509781)) (node (lf 2007221) (lf 104463671476246) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1597603) (lf 3326217) (lf 103365099356196) (lf 1597603)) (node (lf 12416524453) (lf 1116991672560844852) (lf 12416524453) (lf 12416524453)) (node (lf 14564335817) (lf 1144008871808548908) (lf 14564335817) (lf 14564335817)) (node (lf 123709622460577) (lf 87970325725196) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 112711552868493) (lf 3547567) (lf 7969930293024530235454) (lf 112711552868493)) (node (lf 16174686381) (lf 1080980466318344197) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092566125265038) (lf 837768492777685044) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 893027) (lf 96766553096206) (lf 893027) (lf 893027))) (node (node (lf 1237015) (lf 3539315) (lf 1237015) (lf 1237015)) (node (lf 11511308765289750265880) (lf 116560312827956) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9002984002601856041108) (lf 9150548933142830039098) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507191877809) (lf 6493947550754970746902) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6375530511) (lf 16107233392) (lf 6375530511) (lf 6375530511)) (node (lf 12819308705) (lf 138552827412566) (lf 12819308705) (lf 12819308705)) (node (lf 9150593986187843240136) (lf 1144046255204073562) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 17114783975) (lf 8191075029336124031002) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1368199) (lf 3408159) (lf 7231970444888118886438) (lf 1368199)) (node (lf 1417261) (lf 8926216246) (lf 1417261) (lf 1417261)) (node (lf 5436448837) (lf 102258474139694) (lf 5436448837) (lf 5436448837)) (node (lf 16443285669) (lf 5534689832924518449166) (lf 16443285669) (lf 16443285669))) (node (node (lf 2214731791) (lf 3490127) (lf 122059750096976) (lf 2214731791)) (node (lf 1482805) (lf 136348368306266) (lf 1482805) (lf 1482805)) (node (lf 114912858316945) (lf 8855401024664405458996) (lf 114912858316945) (lf 114912858316945)) (node (lf 1958091) (lf 127552879132686) (lf 1958091) (lf 1958091))) (node (node (lf 3825410071) (lf 3383707) (lf 3825410071) (lf 3825410071)) (node (lf 94905178115550791936065562) (lf 15435874358) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 119311441748167) (lf 1117004865827717196) (lf 119311441748167) (lf 119311441748167)) (node (lf 974931) (lf 7969714098252183502870) (lf 974931) (lf 974931))) (node (node (lf 11476967587) (lf 954857687928700972) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 139653412798566) (lf 13624729795) (lf 13624729795)) (node (lf 8389402709) (lf 1130507970409906202) (lf 8389402709) (lf 8389402709)) (node (lf 1121531563521933528) (lf 103364428267546) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1187973) (lf 3408175) (lf 103365904662576) (lf 1187973)) (node (lf 103915728511117) (lf 1008908580038639674) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062962225558880396) (lf 1135009369000722478) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 128108608413863) (lf 8191029986742780477454) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11879587985) (lf 3391835) (lf 11879587985) (lf 11879587985)) (node (lf 99517816152213) (lf 98967589650476) (lf 99517816152213) (lf 99517816152213)) (node (lf 8855446076609906966672) (lf 1008918473160097846) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175177901) (lf 6493992585651732906004) (lf 16175177901) (lf 16175177901))) (node (node (lf 14563942553) (lf 1105966) (lf 14563942553) (lf 14563942553)) (node (lf 68723570860077) (lf 113263388508236) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076798002144061571222) (lf 8855473096552094679118) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1126035163149123762) (lf 7010555464011580047382) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 12148088997) (lf 113258623778862) (lf 12148088997) (lf 12148088997)) (node (lf 56630151028807) (lf 7600869300864496861228) (lf 56630151028807) (lf 56630151028807)) (node (lf 69825364451415) (lf 12751495230) (lf 69825364451415) (lf 69825364451415)) (node (lf 139105000128748) (lf 6789149504627947126816) (lf 139105000128748) (lf 139105000128748))))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 8560289137286418513952) (lf 1204357)) (node (lf 7046766631) (lf 918833288956182580) (lf 7046766631) (lf 7046766631)) (node (lf 5973286981) (lf 8855274919476792344620) (lf 5973286981) (lf 5973286981)) (node (lf 6510338137) (lf 6789077436038792790028) (lf 6510338137) (lf 6510338137))) (node (node (lf 10403045515) (lf 3309881) (lf 127555697705016) (lf 10403045515)) (node (lf 91277957943850287122137102) (lf 1008919575154917454) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405666967695) (lf 1135033558256893998) (lf 131405666967695) (lf 131405666967695)) (node (lf 132506789404841) (lf 87970459942926) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10182981044251920580612) (lf 3539307) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93696104730989123407855638) (lf 14362001454) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972254741) (lf 1144050653250650166) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194319) (lf 8191210134026410508308) (lf 16175194319) (lf 16175194319))) (node (node (lf 4228128791) (lf 14227767303) (lf 4228128791) (lf 4228128791)) (node (lf 69823216705583) (lf 14227816532) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709622509769) (lf 9371954913417183887446) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147495) (lf 114359276273686) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 303109) (lf 3293453) (lf 114360215797796) (lf 303109)) (node (lf 15637881001) (lf 1144013270325116980) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 9298239971626505338924) (lf 1663051) (lf 1663051)) (node (lf 123709957996704) (lf 7674638245168773726220) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 918828891447050372) (lf 3342661) (lf 122058542137406) (lf 918828891447050372)) (node (lf 1080961228892078224) (lf 1135023663256404052) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 62127843434573) (lf 9371783757939645825076) (lf 62127843434573) (lf 62127843434573)) (node (lf 909411) (lf 101164599672846) (lf 909411) (lf 909411))) (node (node (lf 5838659603) (lf 3424633) (lf 5838659603) (lf 5838659603)) (node (lf 16711622837) (lf 126455917625396) (lf 16711622837) (lf 16711622837)) (node (lf 48934106587207) (lf 1135009369000984634) (lf 48934106587207) (lf 48934106587207)) (node (lf 132506789224625) (lf 7231817313704694988822) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10551960982613844508686) (lf 16912449541) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 12685025441) (lf 16107044954) (lf 12685025441) (lf 12685025441)) (node (lf 9150593986187843141784) (lf 9372081019704308629600) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 66528305946681) (lf 90170288537626) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 598023) (lf 3277089) (lf 104464745218086) (lf 598023)) (node (lf 33538124849165) (lf 136348368306230) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827885064449117683724) (lf 6040240174) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 134155989450916) (lf 8191020979543525720078) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 3288473613) (lf 3342673) (lf 127558247841886) (lf 3288473613)) (node (lf 31339638464533) (lf 1080990363332509798) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085573265) (lf 1116991671688183860) (lf 123709085573265) (lf 123709085573265)) (node (lf 1663147) (lf 7969669061156398088212) (lf 1663147) (lf 1663147))) (node (node (lf 5972893717) (lf 3506559) (lf 5972893717) (lf 5972893717)) (node (lf 103916399648923) (lf 17046683702) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610110881943) (lf 7896161339924160348238) (lf 122610110881943) (lf 122610110881943)) (node (lf 679987) (lf 6789140491931134230550) (lf 679987) (lf 679987))) (node (node (lf 12013887651) (lf 1116987274514333740) (lf 12013887651) (lf 12013887651)) (node (lf 97926090784102505085681668) (lf 138555109113976) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1826911) (lf 16845668388) (lf 1826911) (lf 1826911)) (node (lf 1121531562716496056) (lf 104463939911706) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1253521) (lf 3522863) (lf 108863462883376) (lf 1253521)) (node (lf 130304812884133) (lf 1135009369605242938) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232238784583) (lf 1117005965339246638) (lf 52232238784583) (lf 52232238784583)) (node (lf 1108013067185733798) (lf 6493947546356924235790) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1204243) (lf 3539291) (lf 1204243) (lf 1204243)) (node (lf 134702591025317) (lf 113261241024556) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167571) (lf 1117005965339246646) (lf 5839167571) (lf 5839167571)) (node (lf 16980484301) (lf 90169885884436) (lf 16980484301) (lf 16980484301))) (node (node (lf 3959644179) (lf 1089590) (lf 3959644179) (lf 3959644179)) (node (lf 1423205656064065580) (lf 123158993305676) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1777753) (lf 9298276019115222040654) (lf 1777753) (lf 1777753)) (node (lf 8121131061) (lf 7674674279463350894614) (lf 8121131061) (lf 8121131061))) (node (node (lf 30239724216359) (lf 117653515911173) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821735768226848774) (lf 8264952087519248678956) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8523604059) (lf 13959454800) (lf 8523604059) (lf 8523604059)) (node (lf 1139548161054703804) (lf 96767761055776) (lf 1139548161054703804) (lf 1139548161054703804)))))) (node (node (node (node (node (lf 155653) (lf 14093884496544365527102) (lf 7010609512704666730528) (lf 155653)) (node (lf 88859811120685952419553286) (lf 131948911902725) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7896134315035445444742) (lf 954857684640120876) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123710025162959) (lf 5903597691702104670220) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1646761) (lf 3391797) (lf 7010609525898806263864) (lf 1646761)) (node (lf 8707709974640019669132) (lf 112159112249420) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364581849158054887438) (lf 1135023662652096558) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 66528037642313) (lf 8191048001141289992206) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403094675) (lf 3408231) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759956) (lf 126455380754476) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916739) (lf 1008923970718318646) (lf 14295916739) (lf 14295916739)) (node (lf 8523751535) (lf 6789194534027151147028) (lf 8523751535) (lf 8523751535))) (node (node (lf 102264984453258) (lf 12482723847) (lf 102264984453258) (lf 102264984453258)) (node (lf 139100906021045) (lf 139651667968076) (lf 139100906021045) (lf 139100906021045)) (node (lf 66526963769429) (lf 1135023662652145748) (lf 66526963769429) (lf 66526963769429)) (node (lf 2040053) (lf 7010609507207108591638) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1335431) (lf 3547567) (lf 6936768495413189017636) (lf 1335431)) (node (lf 7046832169) (lf 98962086723589) (lf 7046832169) (lf 7046832169)) (node (lf 13490512069) (lf 8855364991469339918380) (lf 13490512069) (lf 13490512069)) (node (lf 6510288977) (lf 84671790792716) (lf 6510288977) (lf 6510288977))) (node (node (lf 7453250302387237781643) (lf 3473723) (lf 114361826410556) (lf 7453250302387237781643)) (node (lf 62125695688721) (lf 1144027563506122757) (lf 62125695688721) (lf 62125695688721)) (node (lf 122609439662223) (lf 1008905279020384308) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175145129) (lf 7674593210272011567118) (lf 16175145129) (lf 16175145129))) (node (node (lf 117110136283283) (lf 3457393) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279136309) (lf 16643981358) (lf 66524279136309) (lf 66524279136309)) (node (lf 117112149942421) (lf 8265069188806141919290) (lf 117112149942421) (lf 117112149942421)) (node (lf 1974385) (lf 108861583835156) (lf 1974385) (lf 1974385))) (node (node (lf 1812127759) (lf 1089626) (lf 1812127759) (lf 1812127759)) (node (lf 8523341871) (lf 138552693194836) (lf 8523341871) (lf 8523341871)) (node (lf 123709622493385) (lf 9298276023513268551766) (lf 123709622493385) (lf 123709622493385)) (node (lf 8523800631) (lf 6125039693076896153626) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1613957) (lf 3227925) (lf 8560081975002093977638) (lf 1613957)) (node (lf 3959775267) (lf 113254932594693) (lf 3959775267) (lf 3959775267)) (node (lf 13758980291) (lf 954862082686615598) (lf 13758980291) (lf 13758980291)) (node (lf 811043) (lf 8191210129628363997196) (lf 811043) (lf 811043))) (node (node (lf 81605370723237347941498886) (lf 3342663) (lf 122058944790596) (lf 81605370723237347941498886)) (node (lf 3959840803) (lf 1080981565829988357) (lf 3959840803) (lf 3959840803)) (node (lf 62128917192781) (lf 9371873829932193398836) (lf 62128917192781) (lf 62128917192781)) (node (lf 614443) (lf 104463134605326) (lf 614443) (lf 614443))) (node (node (lf 963853893275631750) (lf 3375485) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1116994424494424216) (lf 12482723894) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 47834326425623) (lf 9372080998813587701818) (lf 47834326425623) (lf 47834326425623)) (node (lf 1085498367650955440) (lf 84672461881366) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1297089471455625232) (lf 17046741118) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 104466222547104) (lf 131956428636256) (lf 104466222547104) (lf 104466222547104)) (node (lf 6510305365) (lf 675618016075104270) (lf 6510305365) (lf 6510305365)) (node (lf 136905775456473) (lf 96767358402586) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 598057) (lf 3162407) (lf 127554489745446) (lf 598057)) (node (lf 97318390292621) (lf 918836587491065914) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 927843783054671918) (lf 114912724033677) (lf 114912724033677)) (node (lf 65427854647335) (lf 6493929531958414721038) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 9731956877) (lf 3473751) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025196665124454420) (lf 1144040758115811430) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709085556881) (lf 9298194940028278063156) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584194605) (lf 84672327663636) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805780631) (lf 9060433925) (lf 10805780631) (lf 10805780631)) (node (lf 9224227824150620029082) (lf 12482986042) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 118211661586583) (lf 1008919572671840334) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007219) (lf 6789149499130388987926) (lf 2007219) (lf 2007219))) (node (node (lf 10773132748219717271556) (lf 98964972404782) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14295802051) (lf 837764092583591980) (lf 14295802051) (lf 14295802051)) (node (lf 53332690001999) (lf 16845766704) (lf 53332690001999) (lf 53332690001999)) (node (lf 1007675) (lf 118757591285786) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 548871) (lf 140204310257855) (lf 7969849211738563002400) (lf 548871)) (node (lf 1035920284480454790) (lf 136348502523950) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486466157489704943750) (lf 1035922479140749356) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1144037465621446862) (lf 6051198665889813790732) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 1812045835) (lf 3408183) (lf 103366441533496) (lf 1812045835)) (node (lf 34637904994343) (lf 1080976069681348684) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609573945547) (lf 1135024762163740718) (lf 122609573945547) (lf 122609573945547)) (node (lf 13282196226605859799080) (lf 6789122473134578204686) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 12013723795) (lf 3539303) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930791) (lf 139649520484396) (lf 34638441930791) (lf 34638441930791)) (node (lf 963886882651390098) (lf 123151745499190) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 7449927759) (lf 7010591491709087449108) (lf 7449927759) (lf 7449927759))) (node (node (lf 102264984453258) (lf 13690830855) (lf 102264984453258) (lf 102264984453258)) (node (lf 139100905971885) (lf 123159127523406) (lf 139100905971885) (lf 139100905971885)) (node (lf 103972048106303450790821912) (lf 1008923970718351446) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16980549845) (lf 7969849206241004863510) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1597579) (lf 3227913) (lf 101166076067876) (lf 1597579)) (node (lf 12416524455) (lf 1035926879402246196) (lf 12416524455) (lf 12416524455)) (node (lf 14027399365) (lf 1008900880974168108) (lf 14027399365) (lf 14027399365)) (node (lf 123710025179345) (lf 6789122472035066576908) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9887797121270128132100) (lf 3277117) (lf 107764890763326) (lf 9887797121270128132100)) (node (lf 11879686313) (lf 1008922873689800788) (lf 11879686313) (lf 11879686313)) (node (lf 8191291231262545068174) (lf 7527109350565335220276) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905372803241) (lf 7010555459613533536270) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7822230218758660702340) (lf 3391859) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11511025036863824265240) (lf 102266661453876) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1098997070630109380) (lf 8265096210403906191418) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 111225344864161882050265136) (lf 127553281785876) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 6375563279) (lf 15435874309) (lf 6375563279) (lf 6375563279)) (node (lf 12819341489) (lf 126458199326806) (lf 12819341489) (lf 12819341489)) (node (lf 136903762026649) (lf 1080990361923141722) (lf 136903762026649) (lf 136903762026649)) (node (lf 17114800375) (lf 7010483408616565243930) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 581639) (lf 3162391) (lf 8560118003799113007142) (lf 581639)) (node (lf 12550758563) (lf 117653515976709) (lf 12550758563) (lf 12550758563)) (node (lf 927853687049044106) (lf 1116991671687872558) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16443580581) (lf 114358605185036) (lf 16443580581) (lf 16443580581))) (node (node (lf 113259295359110) (lf 3408207) (lf 122059079008326) (lf 113259295359110)) (node (lf 12550824099) (lf 123154228576346) (lf 12550824099) (lf 12550824099)) (node (lf 101553901350691461164236816) (lf 9298113875234985246772) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1941707) (lf 118756785979406) (lf 1941707) (lf 1941707))) (node (node (lf 1253401) (lf 3473789) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665770) (lf 14362001462) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103367511432038939215052822) (lf 8265096220299510841420) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 958547) (lf 7010483406417541988374) (lf 958547) (lf 958547))) (node (node (lf 1335331) (lf 94566925910060) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 131956831289446) (lf 13356277955) (lf 13356277955)) (node (lf 8389353557) (lf 999881587292880918) (lf 8389353557) (lf 8389353557)) (node (lf 136905641238713) (lf 7010609509406131847194) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1253511) (lf 3457325) (lf 101166881374256) (lf 1253511)) (node (lf 103915728511141) (lf 963872583764852794) (lf 103915728511141) (lf 103915728511141)) (node (lf 936861435992506508) (lf 1008908577555300398) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407277777095) (lf 7231799294908138962958) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10805715085) (lf 3277145) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740181) (lf 1144050653250650119) (lf 101716973740181) (lf 101716973740181)) (node (lf 8855446076609906966728) (lf 1008908577555300406) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1974509) (lf 7969714097152671875092) (lf 1974509) (lf 1974509))) (node (node (lf 12416393365) (lf 11543814188) (lf 12416393365) (lf 12416393365)) (node (lf 1548349) (lf 136351925076026) (lf 1548349) (lf 1548349)) (node (lf 135804116066455) (lf 8855446074954330406990) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056403) (lf 8191102048734865047574) (lf 2056403) (lf 2056403))) (node (node (lf 12148056227) (lf 112155286683653) (lf 12148056227) (lf 12148056227)) (node (lf 14295867589) (lf 1116987273641312300) (lf 14295867589) (lf 14295867589)) (node (lf 6510338127) (lf 16845865020) (lf 6510338127) (lf 6510338127)) (node (lf 2072701) (lf 6789140497428692369440) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 548883) (lf 1148555360443547838) (lf 108862389141536) (lf 548883)) (node (lf 2751782949) (lf 139646903238702) (lf 2751782949) (lf 2751782949)) (node (lf 5973286983) (lf 7896044227642150830124) (lf 5973286983) (lf 5973286983)) (node (lf 1144037465621446862) (lf 5682272791614206427148) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 10403029131) (lf 3211577) (lf 114361557975096) (lf 10403029131)) (node (lf 91276186993368266130636814) (lf 954876376337989637) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912858267791) (lf 138546787336238) (lf 114912858267791) (lf 114912858267791)) (node (lf 15638257833) (lf 7674566188674247294990) (lf 15638257833) (lf 15638257833))) (node (node (lf 7748434236364146507923) (lf 3359083) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 13690830894) (lf 30239992635415) (lf 30239992635415)) (node (lf 46734814781461) (lf 1144037459110920246) (lf 46734814781461) (lf 46734814781461)) (node (lf 7449731119) (lf 7010609506107596963860) (lf 7449731119) (lf 7449731119))) (node (node (lf 4228128795) (lf 13825531982) (lf 4228128795) (lf 4228128795)) (node (lf 4228341815) (lf 138552290541646) (lf 4228341815) (lf 4228341815)) (node (lf 119311441764553) (lf 8486511197877514797142) (lf 119311441764553) (lf 119311441764553)) (node (lf 16443416757) (lf 107762206408726) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 7158066364012550996100) (lf 3195149) (lf 8191210142822503530532) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 1116991671687872519) (lf 15637749925) (lf 15637749925)) (node (lf 15638077641) (lf 8855446056262632734764) (lf 15638077641) (lf 15638077641)) (node (lf 123709958062288) (lf 7674584201973245181964) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 774698310208405636) (lf 3195205) (lf 114361960628286) (lf 774698310208405636)) (node (lf 132503030833297) (lf 1080980467727859796) (lf 132503030833297) (lf 132503030833297)) (node (lf 8781650092016033906830) (lf 8264979113515059462196) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1007725) (lf 7010591488410552565774) (lf 1007725) (lf 1007725))) (node (node (lf 1677910035) (lf 3252619) (lf 1677910035) (lf 1677910035)) (node (lf 11511308765289616048152) (lf 117659824472116) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1098995421161226388) (lf 9298122885732774887482) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132507057856721) (lf 6789095455934860443670) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6375858199) (lf 16643981317) (lf 6375858199) (lf 6375858199)) (node (lf 12819243169) (lf 139652339056726) (lf 12819243169) (lf 12819243169)) (node (lf 8265118743802991411352) (lf 1135043453861691482) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 17114783959) (lf 8560009910810986151962) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1630343) (lf 3490079) (lf 8191201136722760400934) (lf 1630343)) (node (lf 33538393350181) (lf 123154228576310) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388872717) (lf 113254932594734) (lf 44535388872717) (lf 44535388872717)) (node (lf 134156258181316) (lf 5682263785514463297550) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 3288473615) (lf 3211601) (lf 127557308317776) (lf 3288473615)) (node (lf 33538661834773) (lf 138547391594586) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709085573321) (lf 1008905279020679220) (lf 123709085573321) (lf 123709085573321)) (node (lf 1958059) (lf 5682272796012252938260) (lf 1958059) (lf 1958059))) (node (node (lf 5972893719) (lf 3408255) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124557991190806554) (lf 16107044918) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 119311441748119) (lf 1135019264605634636) (lf 119311441748119) (lf 119311441748119)) (node (lf 974899) (lf 8191075027137100775446) (lf 974899) (lf 974899))) (node (node (lf 12013838499) (lf 94566926204972) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 136355548954736) (lf 14161600707) (lf 14161600707)) (node (lf 8389402701) (lf 1130525562596212762) (lf 8389402701) (lf 8389402701)) (node (lf 1121531563521933496) (lf 7674701303260138422298) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1253509) (lf 3440943) (lf 8191210149419573297200) (lf 1253509)) (node (lf 130304812916909) (lf 1035930177802911802) (lf 130304812916909) (lf 130304812916909)) (node (lf 1062963875027648652) (lf 1144016568389681198) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 135805189808295) (lf 8559964868217642598414) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14027071633) (lf 3440987) (lf 14027071633) (lf 14027071633)) (node (lf 103916265447589) (lf 11543167020) (lf 103916265447589) (lf 103916265447589)) (node (lf 8855446076609906933904) (lf 954876376337989686) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2072813) (lf 7010501419716539875348) (lf 2072813) (lf 2072813))) (node (node (lf 14564139161) (lf 12080685108) (lf 14564139161) (lf 14564139161)) (node (lf 68723570810925) (lf 116561923440716) (lf 68723570810925) (lf 68723570810925)) (node (lf 9076770979996205891734) (lf 9150621001731984375886) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007157) (lf 8191147084731138834454) (lf 2007157) (lf 2007157))) (node (node (lf 12148121765) (lf 116553870065669) (lf 12148121765) (lf 12148121765)) (node (lf 56630687948871) (lf 7822230229749414133804) (lf 56630687948871) (lf 56630687948871)) (node (lf 6376087639) (lf 16845881406) (lf 6376087639) (lf 6376087639)) (node (lf 1139548161054703804) (lf 91270202834976) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1335429) (lf 3260675) (lf 122056528871456) (lf 1335429)) (node (lf 3288670245) (lf 927840484519739397) (lf 3288670245) (lf 3288670245)) (node (lf 7047028805) (lf 9297996777246626889772) (lf 7047028805) (lf 7047028805)) (node (lf 6510338081) (lf 8191029985643268849676) (lf 6510338081) (lf 6510338081))) (node (node (lf 11476787339) (lf 3326265) (lf 8191210156016643063868) (lf 11476787339)) (node (lf 91277957943849737030778894) (lf 1080977167783411717) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609439695047) (lf 1135039055815114798) (lf 122609439695047) (lf 122609439695047)) (node (lf 136904835915977) (lf 90169483231246) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 83418980840614172431630340) (lf 3285391) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104703966975552176150) (lf 737326) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5704818709) (lf 1144052852273938486) (lf 5704818709) (lf 5704818709)) (node (lf 17114718439) (lf 104463537258516) (lf 17114718439) (lf 17114718439))) (node (node (lf 6375612439) (lf 14228185172) (lf 6375612439) (lf 6375612439)) (node (lf 8523341883) (lf 123159530176596) (lf 8523341883) (lf 8523341883)) (node (lf 136904298930391) (lf 8855473100950141190230) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147479) (lf 118757322850326) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 565253) (lf 3326221) (lf 118758262374436) (lf 565253)) (node (lf 8560118009301034123428) (lf 102263507337270) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302231115) (lf 9372080991117006307372) (lf 5302231115) (lf 5302231115)) (node (lf 1013431976446263456) (lf 96766418878476) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 918828891648401540) (lf 3162439) (lf 127556100358206) (lf 918828891648401540)) (node (lf 1466419) (lf 1135023662652096519) (lf 1466419) (lf 1466419)) (node (lf 62127843434569) (lf 7822347327737772490804) (lf 62127843434569) (lf 62127843434569)) (node (lf 909387) (lf 8191201123528620867598) (lf 909387) (lf 909387))) (node (node (lf 5838921751) (lf 3449251) (lf 5838921751) (lf 5838921751)) (node (lf 136901614280873) (lf 131953475846196) (lf 136901614280873) (lf 136901614280873)) (node (lf 48934106587159) (lf 8855446063959214129210) (lf 48934106587159) (lf 48934106587159)) (node (lf 1085498367919587536) (lf 7305604289999667413014) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10551960982613844475918) (lf 16912523388) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 12416589985) (lf 16643981402) (lf 12416589985) (lf 12416589985)) (node (lf 9150593986187708924056) (lf 9298240003512342544486) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 66527500640313) (lf 91269800181786) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 139269) (lf 3195173) (lf 108862791794726) (lf 139269)) (node (lf 90673421238059478307651620) (lf 138546787041285) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082885) (lf 123151745204270) (lf 114912724082885) (lf 114912724082885)) (node (lf 134156257886372) (lf 81373390077966) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 5435957261) (lf 3375445) (lf 5435957261) (lf 5435957261)) (node (lf 33538661720085) (lf 1117019160351539302) (lf 33538661720085) (lf 33538661720085)) (node (lf 132505178595473) (lf 1135006070466101300) (lf 132505178595473) (lf 132505178595473)) (node (lf 1126030764565676202) (lf 8191029990041315360788) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 3825475609) (lf 3539327) (lf 3825475609) (lf 3825475609)) (node (lf 105015911276715) (lf 112162668904506) (lf 105015911276715) (lf 105015911276715)) (node (lf 135804250415303) (lf 9298113889528636407886) (lf 135804250415303) (lf 135804250415303)) (node (lf 111830139851395718072385586) (lf 6936714444521079078934) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1351717) (lf 1135001673023848492) (lf 1351717) (lf 1351717)) (node (lf 11953868501719538221060) (lf 139654620758136) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 53332690034775) (lf 936839988602601510) (lf 53332690034775) (lf 53332690034775)) (node (lf 1121530463204868280) (lf 107762474844186) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1384593) (lf 3211569) (lf 114361021104176) (lf 1384593)) (node (lf 6936768500368374268044) (lf 954875276826345477) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523106831) (lf 1135020364117164078) (lf 44535523106831) (lf 44535523106831)) (node (lf 1108016365720617126) (lf 6789095451536813932558) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1543675923) (lf 3342685) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 116559775957036) (lf 134702591025301) (lf 134702591025301)) (node (lf 6107603027) (lf 1135020364117164086) (lf 6107603027) (lf 6107603027)) (node (lf 16980484269) (lf 6936723450620822208532) (lf 16980484269) (lf 16980484269))) (node (node (lf 3959644171) (lf 442375) (lf 3959644171) (lf 3959644171)) (node (lf 12685107381) (lf 126457528238156) (lf 12685107381) (lf 12685107381)) (node (lf 66526426882133) (lf 9372081009808703979598) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389566549) (lf 7969822184643240591382) (lf 8389566549) (lf 8389566549))) (node (node (lf 30239724199971) (lf 117656670355502) (lf 30239724199971) (lf 30239724199971)) (node (lf 127007486189767) (lf 8855247897879028072492) (lf 127007486189767) (lf 127007486189767)) (node (lf 69825364418639) (lf 14496325720) (lf 69825364418639) (lf 69825364418639)) (node (lf 2089087) (lf 6936804522011184791584) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 548869) (lf 115457101795695841518534718) (lf 8191201133424225517600) (lf 548869)) (node (lf 127004935774371) (lf 131950321729582) (lf 127004935774371) (lf 127004935774371)) (node (lf 8486430125394151096454) (lf 963864884029079596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140202833862871) (lf 6493893502061884063756) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 7379454317793767374980) (lf 3424565) (lf 7231970454783723536440) (lf 7379454317793767374980)) (node (lf 8707709976289488437388) (lf 1008918475643289676) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644900102929465358) (lf 117653784674350) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528037642281) (lf 84671925010446) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12013707411) (lf 3424615) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 131952938975276) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 1035945568885194806) (lf 14295916691) (lf 14295916691)) (node (lf 7584211023) (lf 6936768486617095995412) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403070090) (lf 12483354682) (lf 10403070090) (lf 10403070090)) (node (lf 12685058221) (lf 116562057658446) (lf 12685058221) (lf 12685058221)) (node (lf 66526426865737) (lf 9298167936022699835476) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712114389) (lf 8191201127926667378710) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1597575) (lf 3383707) (lf 96768029491236) (lf 1597575)) (node (lf 7046897705) (lf 98964972716084) (lf 7046897705) (lf 7046897705)) (node (lf 14027399367) (lf 9150512896649229615148) (lf 14027399367) (lf 14027399367)) (node (lf 6510288929) (lf 6051252709085342334988) (lf 6510288929) (lf 6510288929))) (node (node (lf 1155085) (lf 3506491) (lf 118759872987196) (lf 1155085)) (node (lf 11215841098488869093392) (lf 963886874261880837) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 131405532684431) (lf 1035926877187260468) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712016073) (lf 8191102044336818536462) (lf 16712016073) (lf 16712016073))) (node (node (lf 117110136316053) (lf 3482023) (lf 117110136316053) (lf 117110136316053)) (node (lf 66524279136297) (lf 16912449582) (lf 66524279136297) (lf 66524279136297)) (node (lf 134704738771141) (lf 8855364999165921312826) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129454063665) (lf 114359142055956) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 4228079639) (lf 737287) (lf 4228079639) (lf 4228079639)) (node (lf 17114325179) (lf 139652204838996) (lf 17114325179) (lf 17114325179)) (node (lf 136904298930389) (lf 1080987063388209242) (lf 136904298930389) (lf 136904298930389)) (node (lf 7986798679) (lf 6493974574551758274586) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 122887) (lf 3277077) (lf 96768163708966) (lf 122887)) (node (lf 11611234467) (lf 113258623778870) (lf 11611234467) (lf 11611234467)) (node (lf 13758980235) (lf 963869282075574318) (lf 13758980235) (lf 13758980235)) (node (lf 15906709701) (lf 104463000387596) (lf 15906709701) (lf 15906709701))) (node (node (lf 79174434898054) (lf 3375437) (lf 127556503011396) (lf 79174434898054)) (node (lf 12550840499) (lf 1080981567239487574) (lf 12550840499) (lf 12550840499)) (node (lf 62127843418129) (lf 7896161325630509187124) (lf 62127843418129) (lf 62127843418129)) (node (lf 109412288176133264657432618) (lf 107761669537806) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 963853893275631750) (lf 3391869) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1531963) (lf 13690830902) (lf 1531963) (lf 1531963)) (node (lf 52232641372183) (lf 8486430127586663841868) (lf 52232641372183) (lf 52232641372183)) (node (lf 1085497268139327664) (lf 6493974572352735019030) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 15100813465) (lf 17046757502) (lf 15100813465) (lf 15100813465)) (node (lf 104465954111648) (lf 136354475212896) (lf 104465954111648) (lf 104465954111648)) (node (lf 6510305357) (lf 936826794463068174) (lf 6510305357) (lf 6510305357)) (node (lf 136905775456441) (lf 8191183115727181119514) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 79791760605869320014184452) (lf 3309863) (lf 6936804530807277813808) (lf 79791760605869320014184452)) (node (lf 103915460059301) (lf 927843786745823290) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323533) (lf 954865381221548078) (lf 130306155323533) (lf 130306155323533)) (node (lf 108203214782563847118798918) (lf 6789077437138304417806) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10805715087) (lf 3490135) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025198314593222676) (lf 1135039056419192944) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 132505178579089) (lf 9371981916323250487348) (lf 132505178579089) (lf 132505178579089)) (node (lf 8389501005) (lf 6051252713483388846100) (lf 8389501005) (lf 8389501005))) (node (node (lf 12416393367) (lf 131950455947269) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150619963546) (lf 123157785346106) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 135804653068487) (lf 1080977167783510094) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056439) (lf 6936723451720333836310) (lf 2056439) (lf 2056439))) (node (node (lf 10773132750418941878276) (lf 8925921326) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 117111747322053) (lf 927836086473179180) (lf 117111747322053) (lf 117111747322053)) (node (lf 69825498701911) (lf 1130507972423172152) (lf 69825498701911) (lf 69825498701911)) (node (lf 2072827) (lf 8560289133987883630618) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 155659) (lf 140203773386943) (lf 8191210140623480274976) (lf 155659)) (node (lf 126455112851590) (lf 138547391594542) (lf 126455112851590) (lf 126455112851590)) (node (lf 1646665) (lf 7527109346167288709164) (lf 1646665) (lf 1646665)) (node (lf 123160269340878) (lf 7674512144379207122956) (lf 123160269340878) (lf 123160269340878))) (node (node (lf 2885787659) (lf 3424567) (lf 8191210153817619808312) (lf 2885787659)) (node (lf 26941189316623) (lf 1117004866700378188) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300559) (lf 123151745499182) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175145191) (lf 6936696425724523053070) (lf 16175145191) (lf 16175145191))) (node (node (lf 14161207443) (lf 3211625) (lf 14161207443) (lf 14161207443)) (node (lf 34638441930775) (lf 12080021550) (lf 34638441930775) (lf 34638441930775)) (node (lf 1744981) (lf 136347495645238) (lf 1744981) (lf 1744981)) (node (lf 7449927727) (lf 7674674278363839266836) (lf 7449927727) (lf 7449927727))) (node (node (lf 102264984453258) (lf 13691314252) (lf 102264984453258) (lf 102264984453258)) (node (lf 1135011022429913260) (lf 126457662455886) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 103972048137830297584074776) (lf 1080981565830021206) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16980549813) (lf 8191210135125922136086) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1335443) (lf 3260681) (lf 7010609514903689986084) (lf 1335443)) (node (lf 15637749927) (lf 1080962874132037637) (lf 15637749927) (lf 15637749927)) (node (lf 14564270277) (lf 1080958476085837868) (lf 14564270277) (lf 14564270277)) (node (lf 123710025179297) (lf 7674566187574735667212) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 9887797121270329483268) (lf 3309885) (lf 8191246185913173721150) (lf 9887797121270329483268)) (node (lf 132503030833321) (lf 1035944471454072916) (lf 132503030833321) (lf 132503030833321)) (node (lf 8781587041621250719886) (lf 7600896326860307644468) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9150666052579047833768) (lf 7674638246268285353998) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 954862087049461892) (lf 3424627) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11511308765289750364184) (lf 112162266251316) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 972894631594852500) (lf 8855392020763685584954) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13577312605488510795824) (lf 5903651740395191353366) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 6375858203) (lf 15436144742) (lf 6375858203) (lf 6375858203)) (node (lf 12819341473) (lf 131955757547606) (lf 12819341473) (lf 12819341473)) (node (lf 136904298930377) (lf 1135033558256894042) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712130791) (lf 7231844337501482516506) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1171591) (lf 3227927) (lf 101166210285606) (lf 1171591)) (node (lf 12550758539) (lf 117656670355510) (lf 12550758539) (lf 12550758539)) (node (lf 1679437) (lf 1135006070465789998) (lf 1679437) (lf 1679437)) (node (lf 15637979301) (lf 122055186694156) (lf 15637979301) (lf 15637979301))) (node (node (lf 1187857) (lf 3440975) (lf 127556637229126) (lf 1187857)) (node (lf 12550824083) (lf 131948912263173) (lf 12550824083) (lf 12550824083)) (node (lf 123709085573325) (lf 9371900851529957670964) (lf 123709085573325) (lf 123709085573325)) (node (lf 1941675) (lf 8560289127390813863950) (lf 1941675) (lf 1941675))) (node (node (lf 1677910037) (lf 3539325) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665754) (lf 737334) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103367511432038389123694614) (lf 9298113888429124780108) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 958515) (lf 7231844335302459260950) (lf 958515) (lf 958515))) (node (node (lf 2617548835) (lf 837764097616855084) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 136354877866086) (lf 13624713411) (lf 13624713411)) (node (lf 8389353549) (lf 10067140630) (lf 8389353549) (lf 8389353549)) (node (lf 136905641107641) (lf 7674692296060883664922) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1384583) (lf 3522861) (lf 7231970450385677025328) (lf 1384583)) (node (lf 97318390243469) (lf 102263507599418) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707800064226900869260) (lf 1080966172666970158) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407277777063) (lf 7305586271203111387150) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11879456909) (lf 3342681) (lf 11879456909) (lf 11879456909)) (node (lf 103915996995749) (lf 1144052852743716988) (lf 103915996995749) (lf 103915996995749)) (node (lf 8265082710607389065360) (lf 1144016568389681206) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16980517101) (lf 8191075026037589147668) (lf 16980517101) (lf 16980517101))) (node (node (lf 14563877013) (lf 11543830572) (lf 14563877013) (lf 14563877013)) (node (lf 33539064504365) (lf 138550948364346) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076798002144061571270) (lf 9298167932724164952142) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056371) (lf 91269531746326) (lf 2056371) (lf 2056371))) (node (node (lf 99517413531813) (lf 112159112134702) (lf 99517413531813) (lf 99517413531813)) (node (lf 7822338331541218279556) (lf 1135001672419229740) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8523620447) (lf 1130522266477199422) (lf 8523620447) (lf 8523620447)) (node (lf 8389500989) (lf 6936714450018637217824) (lf 8389500989) (lf 8389500989))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1148555359906676926) (lf 114359947362336) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 98964972421172) (lf 3288670247) (lf 3288670247)) (node (lf 7047028807) (lf 837764094731173932) (lf 7047028807) (lf 7047028807)) (node (lf 139652943757518) (lf 5903633720499123699724) (lf 139652943757518) (lf 139652943757518))) (node (node (lf 11476770955) (lf 3227961) (lf 118759604551736) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 113255738097669) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131406606508239) (lf 1135030259721961518) (lf 131406606508239) (lf 131406606508239)) (node (lf 136905372803303) (lf 8191075022739054264334) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1220629) (lf 3391851) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 13825065006) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973385285) (lf 1135033558256894006) (lf 5973385285) (lf 5973385285)) (node (lf 16175194343) (lf 7674692292762348781588) (lf 16175194343) (lf 16175194343))) (node (node (lf 6375612443) (lf 14227767301) (lf 6375612443) (lf 6375612443)) (node (lf 69823216705591) (lf 139651802185806) (lf 69823216705591) (lf 69823216705591)) (node (lf 136903762043093) (lf 8855446079352376918102) (lf 136903762043093) (lf 136903762043093)) (node (lf 2023543) (lf 108861718052886) (lf 2023543) (lf 2023543)))) (node (node (node (lf 106501) (lf 3244301) (lf 104464611000356) (lf 106501)) (node (lf 12416589993) (lf 1135006071070359604) (lf 12416589993) (lf 12416589993)) (node (lf 15638143177) (lf 9298167914032467279916) (lf 15638143177) (lf 15638143177)) (node (lf 1013431976446263456) (lf 8191093036038052151308) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 918813498284261508) (lf 3227973) (lf 8191327250706466537534) (lf 918813498284261508)) (node (lf 16174686377) (lf 1117009264746889300) (lf 16174686377) (lf 16174686377)) (node (lf 1712209) (lf 8855274923874838855732) (lf 1712209) (lf 1712209)) (node (lf 893003) (lf 8191183109130111352846) (lf 893003) (lf 893003))) (node (node (lf 3691192343) (lf 3375481) (lf 3691192343) (lf 3691192343)) (node (lf 12416622761) (lf 12080332852) (lf 12416622761) (lf 12416622761)) (node (lf 1098997070629994644) (lf 1008908577555562554) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 132507057856689) (lf 6936669408524805292054) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6375858191) (lf 16643981319) (lf 6375858191) (lf 6375858191)) (node (lf 12685090993) (lf 15033172058) (lf 12685090993) (lf 12685090993)) (node (lf 9150593986187843240088) (lf 1144052852273938522) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 16577781975) (lf 87971265249306) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 204807) (lf 3211553) (lf 103365233573926) (lf 204807)) (node (lf 26941055082509) (lf 131948911968261) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448781) (lf 116553870131246) (lf 5436448781) (lf 5436448781)) (node (lf 134156258181284) (lf 5903624714399380570126) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 5435957263) (lf 3244369) (lf 122060286967896) (lf 5435957263)) (node (lf 33538930286629) (lf 139646433181701) (lf 33538930286629) (lf 33538930286629)) (node (lf 132505178595529) (lf 1035926877187555380) (lf 132505178595529) (lf 132505178595529)) (node (lf 2056395) (lf 5903633724897170210836) (lf 2056395) (lf 2056395))) (node (node (lf 2214797333) (lf 3441023) (lf 2214797333) (lf 2214797333)) (node (lf 105016045559979) (lf 16643981366) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610110881991) (lf 9298167931624653324364) (lf 122610110881991) (lf 122610110881991)) (node (lf 811091) (lf 8560009908611962896406) (lf 811091) (lf 811091))) (node (node (lf 11476983971) (lf 1008900883457245228) (lf 11476983971) (lf 11476983971)) (node (lf 945866985711370435) (lf 138554572243056) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 8389304397) (lf 16845586458) (lf 8389304397) (lf 8389304397)) (node (lf 1121531563521802424) (lf 8191210137324945391642) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1384581) (lf 3457327) (lf 104465416306736) (lf 1384581)) (node (lf 130304007577741) (lf 1080966174076698682) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 954876376337989678) (lf 1695823) (lf 1695823)) (node (lf 1108016365787996358) (lf 82472901722126) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 14027202705) (lf 3473755) (lf 14027202705) (lf 14027202705)) (node (lf 103916265447573) (lf 102266124582956) (lf 103916265447573) (lf 103916265447573)) (node (lf 8855446076609772716176) (lf 113255738097718) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1941709) (lf 7305649324896429572116) (lf 1941709) (lf 1941709))) (node (node (lf 7969822190145161576596) (lf 12080701492) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1423171021246464044) (lf 117661435084876) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9076798002144061472918) (lf 9298194954321929224270) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389599349) (lf 96767089967126) (lf 8389599349) (lf 8389599349))) (node (node (lf 6641602578041397330052) (lf 116557158711342) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98530627489893313900199942) (lf 7896017206044386557996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69825364451407) (lf 16845930564) (lf 69825364451407) (lf 69825364451407)) (node (lf 139105000128700) (lf 7674638256163890004000) (lf 139105000128700) (lf 139105000128700))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 127554087092256) (lf 1597573)) (node (lf 3825541157) (lf 954862085975212084) (lf 3825541157) (lf 3825541157)) (node (lf 5973352521) (lf 9371783753541599313964) (lf 5973352521) (lf 5973352521)) (node (lf 53332690018385) (lf 82472767504396) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 13624270987) (lf 3359035) (lf 104466221613116) (lf 13624270987)) (node (lf 1450033) (lf 1080977169192976462) (lf 1450033) (lf 1450033)) (node (lf 113813078204559) (lf 1144050653250650158) (lf 113813078204559) (lf 113813078204559)) (node (lf 136904835915945) (lf 6789149494732342476814) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10182981059645284720644) (lf 3375473) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93696104730989123407757334) (lf 15033172014) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974708232082422267924) (lf 7600977394952135344186) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16040911055) (lf 7305793440084505690132) (lf 16040911055) (lf 16040911055))) (node (node (lf 4228128783) (lf 14362001413) (lf 4228128783) (lf 4228128783)) (node (lf 4228309039) (lf 126458065109076) (lf 4228309039) (lf 4228309039)) (node (lf 123709622509721) (lf 9298194958719975735382) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121147447) (lf 8560289131788860375062) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1155205) (lf 3162383) (lf 122056797306916) (lf 1155205)) (node (lf 3154485291) (lf 102263641554998) (lf 3154485291) (lf 3154485291)) (node (lf 6107537483) (lf 98959670804526) (lf 6107537483) (lf 6107537483)) (node (lf 123709555343520) (lf 8191183108030599725068) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 1171471) (lf 3211591) (lf 108864805060676) (lf 1171471)) (node (lf 3691421747) (lf 1144030862041055237) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192783) (lf 927840485325258804) (lf 62128917192783) (lf 62128917192783)) (node (lf 909355) (lf 103363622961166) (lf 909355) (lf 909355))) (node (node (lf 84023517546404981246148614) (lf 3473785) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 136901614280857) (lf 136351522422836) (lf 136901614280857) (lf 136901614280857)) (node (lf 52232775721031) (lf 9298167921729048674362) (lf 52232775721031) (lf 52232775721031)) (node (lf 1085498367919587504) (lf 7674539171474529533974) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10551960982613441822734) (lf 16912449543) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 855787295642878112) (lf 16912449626) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 6376087579) (lf 9372026979807314968678) (lf 6376087579) (lf 6376087579)) (node (lf 13872496543863466164312) (lf 6789194537325686030362) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 204805) (lf 3227941) (lf 114360350015526) (lf 204805)) (node (lf 90673421184014633310388236) (lf 138547391594550) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912724082829) (lf 126450682740782) (lf 114912724082829) (lf 114912724082829)) (node (lf 1892455) (lf 5682272792713718054926) (lf 1892455) (lf 1892455))) (node (node (lf 3288604689) (lf 3424597) (lf 3288604689) (lf 3288604689)) (node (lf 93091568025198314593337380) (lf 1117019160485757030) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085556937) (lf 8486511179185817124916) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941613) (lf 82473304375316) (lf 1941613) (lf 1941613))) (node (node (lf 5972959257) (lf 9060139013) (lf 5972959257) (lf 5972959257)) (node (lf 105015911276699) (lf 113262180548666) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441649815) (lf 8855401038958056620110) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023669) (lf 8191093041535610290198) (lf 2023669) (lf 2023669))) (node (node (lf 29140078370853) (lf 1144008871808172037) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953868503918762827780) (lf 139654889193596) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 53332690034767) (lf 16845684774) (lf 53332690034767) (lf 53332690034767)) (node (lf 1024123) (lf 8191246166121964421146) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1646737) (lf 3260721) (lf 118759067680816) (lf 1646737)) (node (lf 8707709976289488486564) (lf 954875280114745420) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232238784527) (lf 1144027563506122798) (lf 52232238784527) (lf 52232238784527)) (node (lf 1908841) (lf 7010456380421731205134) (lf 1908841) (lf 1908841))) (node (node (lf 1812111379) (lf 3318163) (lf 1812111379) (lf 1812111379)) (node (lf 103915996881045) (lf 117659287601196) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107619411) (lf 1144027563506122806) (lf 6107619411) (lf 6107619411)) (node (lf 15906480301) (lf 7010510426915794632724) (lf 15906480301) (lf 15906480301))) (node (node (lf 6107389979) (lf 1105974) (lf 6107389979) (lf 6107389979)) (node (lf 12685107373) (lf 131955086458956) (lf 12685107373) (lf 12685107373)) (node (lf 66526963769431) (lf 9298122900026426048596) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389566517) (lf 8191183113528157863958) (lf 8389566517) (lf 8389566517))) (node (node (lf 56628540203047) (lf 6040174597) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023060679) (lf 9371756731943835041836) (lf 127008023060679) (lf 127008023060679)) (node (lf 6376054863) (lf 16846143582) (lf 6376054863) (lf 6376054863)) (node (lf 14093884496544902529118) (lf 7969822190140798730272) (lf 14093884496544902529118) (lf 14093884496544902529118)))))) (node (node (node (node (node (lf 90119) (lf 140204310388959) (lf 103364830920736) (lf 90119)) (node (lf 92370185240710) (lf 131948911902727) (lf 92370185240710) (lf 92370185240710)) (node (lf 8486466154191170060422) (lf 94564040228908) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140202833862863) (lf 78074720927756) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 1138699) (lf 3473717) (lf 7674692312553558081592) (lf 1138699)) (node (lf 26941189349415) (lf 1035940073407561804) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644899552838074382) (lf 1008923970718318638) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13282196222757367775272) (lf 6125039686479826386958) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 14161191059) (lf 3457383) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 136350985551916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134467) (lf 1117010363385823286) (lf 14430134467) (lf 14430134467)) (node (lf 7584210991) (lf 96766955749396) (lf 7584210991) (lf 7584210991))) (node (node (lf 12483518610) (lf 13690830853) (lf 12483518610) (lf 12483518610)) (node (lf 16980091061) (lf 117661569302606) (lf 16980091061) (lf 16980091061)) (node (lf 66526963769417) (lf 9298194957620464107604) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712114357) (lf 103364159832086) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1204363) (lf 3178761) (lf 7010591500505180471332) (lf 1204363)) (node (lf 11342766245) (lf 98962086723591) (lf 11342766245) (lf 11342766245)) (node (lf 14564270279) (lf 9298113870836938735660) (lf 14564270279) (lf 14564270279)) (node (lf 6510223393) (lf 6125039685380314759180) (lf 6510223393) (lf 6510223393))) (node (node (lf 9887652990688889487364) (lf 3522875) (lf 122058407919676) (lf 9887652990688889487364)) (node (lf 11216124826914795094032) (lf 116554273030149) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 131406606491791) (lf 1135006070465806388) (lf 131406606491791) (lf 131406606491791)) (node (lf 16712016041) (lf 91268994875406) (lf 16712016041) (lf 16712016041))) (node (node (lf 810731505810817156) (lf 3539313) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524279136281) (lf 17046683694) (lf 66524279136281) (lf 66524279136281)) (node (lf 119311307415701) (lf 9150512904345811009594) (lf 119311307415701) (lf 119311307415701)) (node (lf 13577312605488510992464) (lf 118757188632596) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 6375563287) (lf 1106010) (lf 6375563287) (lf 6375563287)) (node (lf 17047216314) (lf 14362034262) (lf 17047216314) (lf 17047216314)) (node (lf 123709622493337) (lf 1135030259721961562) (lf 123709622493337) (lf 123709622493337)) (node (lf 7986798647) (lf 6789122479731647971354) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 188423) (lf 3293461) (lf 6936804525309719674918) (lf 188423)) (node (lf 12550774955) (lf 116553870131205) (lf 12550774955) (lf 12550774955)) (node (lf 13893198019) (lf 98962086723630) (lf 13893198019) (lf 13893198019)) (node (lf 15906709669) (lf 107761535320076) (lf 15906709669) (lf 15906709669))) (node (node (lf 927820697673220230) (lf 3457357) (lf 114362497499206) (lf 927820697673220230)) (node (lf 12148170915) (lf 1135024762768031830) (lf 12148170915) (lf 12148170915)) (node (lf 101553310987325458780586000) (lf 954862083089530932) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1958125) (lf 108861181181966) (lf 1958125) (lf 1958125))) (node (node (lf 117657945956486) (lf 3416479) (lf 117657945956486) (lf 117657945956486)) (node (lf 34638710399003) (lf 13825065014) (lf 34638710399003) (lf 34638710399003)) (node (lf 103367511432038939215151174) (lf 9150512914241415659596) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974965) (lf 6789122477532624715798) (lf 974965) (lf 974965))) (node (node (lf 15100813457) (lf 94566925844524) (lf 15100813457) (lf 15100813457)) (node (lf 103366442483872) (lf 138553498501216) (lf 103366442483872) (lf 103366442483872)) (node (lf 8389402715) (lf 9530269710) (lf 8389402715) (lf 8389402715)) (node (lf 136905775325369) (lf 8560117997202043240474) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1106053) (lf 3375405) (lf 8191183127821809025072) (lf 1106053)) (node (lf 95119232770189) (lf 954865384510095418) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 963872580610506798) (lf 130305886822541) (lf 130305886822541)) (node (lf 108203214782563847118798886) (lf 6936651389728249266190) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11879456911) (lf 3211609) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447603) (lf 1144046255204073477) (lf 103916265447603) (lf 103916265447603)) (node (lf 132506252353737) (lf 9298276004821570879540) (lf 132506252353737) (lf 132506252353737)) (node (lf 8389500973) (lf 6789122476433113088020) (lf 8389500973) (lf 8389500973))) (node (node (lf 14563877015) (lf 136348368306183) (lf 14563877015) (lf 14563877015)) (node (lf 9224218816401005428890) (lf 126456320278586) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122609976533143) (lf 1135020364117262414) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023635) (lf 7010510428015306260502) (lf 2023635) (lf 2023635))) (node (node (lf 99517413499043) (lf 102263507337262) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758963909) (lf 963864884029014060) (lf 13758963909) (lf 13758963909)) (node (lf 6510338135) (lf 12348842040) (lf 6510338135) (lf 6510338135)) (node (lf 2089211) (lf 122056126218266) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 286731) (lf 1148555360443678942) (lf 104464342564896) (lf 286731)) (node (lf 126455045701766) (lf 138547525812270) (lf 126455045701766) (lf 126455045701766)) (node (lf 4899528773) (lf 7600896322462261133356) (lf 4899528773) (lf 4899528773)) (node (lf 139653010940118) (lf 8191020978444014092300) (lf 139653010940118) (lf 139653010940118))) (node (node (lf 5033271307) (lf 3473719) (lf 104465953177656) (lf 5033271307)) (node (lf 34637904994319) (lf 1135019265209892940) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609573945543) (lf 126450683035694) (lf 122609573945543) (lf 122609573945543)) (node (lf 16712016103) (lf 7010483402019495477262) (lf 16712016103) (lf 16712016103))) (node (node (lf 12013756563) (lf 3260777) (lf 12013756563) (lf 12013756563)) (node (lf 31339772698647) (lf 442414) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973385299) (lf 138546787336246) (lf 5973385299) (lf 5973385299)) (node (lf 8523735119) (lf 7969822183543728963604) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214813719) (lf 13825064965) (lf 2214813719) (lf 2214813719)) (node (lf 1564735) (lf 131955220676686) (lf 1564735) (lf 1564735)) (node (lf 103972048137830297449857048) (lf 1135024762163773526) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2007253) (lf 8560145016600784257046) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1597587) (lf 3293449) (lf 7674692301558441803812) (lf 1597587)) (node (lf 11879653541) (lf 1080962875541815348) (lf 11879653541) (lf 11879653541)) (node (lf 15638012101) (lf 1135001672419590188) (lf 15638012101) (lf 15638012101)) (node (lf 123710025113761) (lf 8191075021639542636556) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 112711552835723) (lf 3350935) (lf 108864402407486) (lf 112711552835723)) (node (lf 11879686289) (lf 1035944471588290644) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125297806) (lf 7822257255745224917044) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 909421) (lf 8191147080333092323342) (lf 909421) (lf 909421))) (node (node (lf 954862087250813060) (lf 3473779) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 94300641405253634983526424) (lf 113261777895476) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1098997070630109332) (lf 8855401027962940342330) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 132507192074417) (lf 6125012669280108625942) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 4228046863) (lf 16107044869) (lf 4228046863) (lf 4228046863)) (node (lf 12819308721) (lf 136353804124246) (lf 12819308721) (lf 12819308721)) (node (lf 136904298930329) (lf 1135039055815114842) (lf 136904298930329) (lf 136904298930329)) (node (lf 16712130775) (lf 7674566195271317061658) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1237127) (lf 3277079) (lf 7010609516003201613862) (lf 1237127)) (node (lf 837764100167843978) (lf 6040240133) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535388921869) (lf 1144013269854748718) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906414757) (lf 127552744914956) (lf 15906414757) (lf 15906414757))) (node (node (lf 1140973581) (lf 3457359) (lf 118761215164496) (lf 1140973581)) (node (lf 837768498751226002) (lf 131950321729626) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 132505178595533) (lf 963869282344288308) (lf 132505178595533) (lf 132505178595533)) (node (lf 2056431) (lf 122055320911886) (lf 2056431) (lf 2056431))) (node (node (lf 2214797335) (lf 3359103) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550600218) (lf 15033172022) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610110882003) (lf 1008918473160212556) (lf 122610110882003) (lf 122610110882003)) (node (lf 974947) (lf 7674566193072293806102) (lf 974947) (lf 974947))) (node (node (lf 11208532131) (lf 918828890909671468) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 138553901154406) (lf 14161584323) (lf 14161584323)) (node (lf 6510256205) (lf 16845553686) (lf 6510256205) (lf 6510256205)) (node (lf 136904835801273) (lf 8191201130125690634266) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1646727) (lf 3359023) (lf 8191201142220318539824) (lf 1646727)) (node (lf 130304007577765) (lf 1008908577555300357) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062963875027697804) (lf 1116994970222805038) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 135805324288199) (lf 7674521152677973508110) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 14026940557) (lf 3359067) (lf 14026940557) (lf 14026940557)) (node (lf 103915996995733) (lf 11543101484) (lf 103915996995733) (lf 103915996995733)) (node (lf 8855378520966094717072) (lf 927853678659469366) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175177933) (lf 87970862596116) (lf 16175177933) (lf 16175177933))) (node (node (lf 12416458905) (lf 1089582) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860085) (lf 139650460008506) (lf 68723570860085) (lf 68723570860085)) (node (lf 8191327264458147414166) (lf 9371954909019137376334) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1728691) (lf 6789194535126662774806) (lf 1728691) (lf 1728691))) (node (node (lf 11611218085) (lf 113254932529157) (lf 11611218085) (lf 11611218085)) (node (lf 1630279) (lf 6862999537914772619308) (lf 1630279) (lf 1630279)) (node (lf 52232909938767) (lf 1130525565012131902) (lf 52232909938767) (lf 52232909938767)) (node (lf 14020088513050675347516) (lf 90170691190816) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1138821) (lf 9408965512754617893054) (lf 118757993938976) (lf 1138821)) (node (lf 3825541159) (lf 918833285130780677) (lf 3825541159) (lf 3825541159)) (node (lf 5436416069) (lf 8264979109117012951084) (lf 5436416069) (lf 5436416069)) (node (lf 1843297) (lf 6124994649384040972300) (lf 1843297) (lf 1843297))) (node (node (lf 13624254603) (lf 3277113) (lf 122058139484216) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 113258623877198) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609573945487) (lf 1080990361923141678) (lf 122609573945487) (lf 122609573945487)) (node (lf 132506789404873) (lf 8560009904213916385294) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10182836929063844724740) (lf 3457387) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104730989123407855654) (lf 14227767342) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973385237) (lf 1135043453861691446) (lf 5973385237) (lf 5973385237)) (node (lf 17114734831) (lf 103364025614356) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214780943) (lf 14228168788) (lf 2214780943) (lf 2214780943)) (node (lf 4228341807) (lf 117661971955796) (lf 4228341807) (lf 4228341807)) (node (lf 119311441764505) (lf 9298167937122211463254) (lf 119311441764505) (lf 119311441764505)) (node (lf 8523817079) (lf 8191291199919214952470) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 172037) (lf 3260685) (lf 7674728330355460833316) (lf 172037)) (node (lf 15637815465) (lf 1144013269854748677) (lf 15637815465) (lf 15637815465)) (node (lf 8560262142083443769540) (lf 8855473077860397006892) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 123709958062240) (lf 90169349013516) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 7527046280383705464964) (lf 3260741) (lf 118760007204926) (lf 7527046280383705464964)) (node (lf 16174686353) (lf 1117009263874179079) (lf 16174686353) (lf 16174686353)) (node (lf 53331750412365) (lf 9297996781644673400884) (lf 53331750412365) (lf 53331750412365)) (node (lf 892971) (lf 8560117990604973473806) (lf 892971) (lf 892971))) (node (node (lf 3691175955) (lf 3408249) (lf 3691175955) (lf 3691175955)) (node (lf 12416622745) (lf 123157382692916) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 1080966172667232314) (lf 1761367) (lf 1761367)) (node (lf 132507057660081) (lf 7010456384819777716246) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10551960982613844508694) (lf 16644104312) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 12685090977) (lf 15435874394) (lf 12685090977) (lf 12685090977)) (node (lf 9150562459341049888920) (lf 9372026976508780085344) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2039929) (lf 8191093043734633545754) (lf 2039929) (lf 2039929)))) (node (node (node (lf 335879) (lf 3244321) (lf 8191210143922015158310) (lf 335879)) (node (lf 33538393350157) (lf 131950321729590) (lf 33538393350157) (lf 33538393350157)) (node (lf 5167947789) (lf 117653515976750) (lf 5167947789) (lf 5167947789)) (node (lf 129757942939812) (lf 7231790287708884205582) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 2214731789) (lf 3260753) (lf 127557845188696) (lf 2214731789)) (node (lf 33538930286613) (lf 1080987064797626464) (lf 33538930286613) (lf 33538930286613)) (node (lf 132506252353743) (lf 1080962874132348980) (lf 132506252353743) (lf 132506252353743)) (node (lf 2056363) (lf 6789077440436839301140) (lf 2056363) (lf 2056363))) (node (node (lf 3825410069) (lf 3473791) (lf 3825410069) (lf 3825410069)) (node (lf 105016045559963) (lf 16912449590) (lf 105016045559963) (lf 105016045559963)) (node (lf 135804653084887) (lf 8855473095452583051340) (lf 135804653084887) (lf 135804653084887)) (node (lf 811059) (lf 87970996813846) (lf 811059) (lf 811059))) (node (node (lf 12013854883) (lf 1035922481355735084) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 139654083887216) (lf 1613893) (lf 1613893)) (node (lf 1567305452923551820) (lf 16845635616) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 9187586568371679461560) (lf 8560145018799807512602) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1646725) (lf 3506479) (lf 107763951239216) (lf 1646725)) (node (lf 103915460010125) (lf 1116994971095728186) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523139655) (lf 113255738097710) (lf 44535523139655) (lf 44535523139655)) (node (lf 1108016365787996326) (lf 5903651735997144842254) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 7674638256168252850316) (lf 3490139) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101716973625493) (lf 112161729380396) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 1008919572671742006) (lf 1728595) (lf 1728595)) (node (lf 1941677) (lf 7674584206371291693076) (lf 1941677) (lf 1941677))) (node (node (lf 1269787) (lf 442373) (lf 1269787) (lf 1269787)) (node (lf 1423205656064114732) (lf 13690945612) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 9076798001593970114710) (lf 9372026966613175435342) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131093) (lf 6936804516513626652694) (lf 8121131093) (lf 8121131093))) (node (node (lf 1368103) (lf 116557292929070) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 810742496966901804) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6376087631) (lf 16845946950) (lf 6376087631) (lf 6376087631)) (node (lf 139105000063164) (lf 8191147090228696973344) (lf 139105000063164) (lf 139105000063164))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 91270471270436) (lf 1138823)) (node (lf 7046766629) (lf 954862082686615559) (lf 7046766629) (lf 7046766629)) (node (lf 7047094345) (lf 9150503889449974857772) (lf 7047094345) (lf 7047094345)) (node (lf 53332690018337) (lf 5903651734897633214476) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 11476885643) (lf 3391803) (lf 107764756545596) (lf 11476885643)) (node (lf 62125695688749) (lf 1117005965339246599) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609439694991) (lf 954862082686631988) (lf 122609439694991) (lf 122609439694991)) (node (lf 16712081641) (lf 7010510423617259749390) (lf 16712081641) (lf 16712081641))) (node (node (lf 99516071190675) (lf 3408241) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730988573316399126) (lf 15435874350) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311307530437) (lf 8265060181606887161914) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114718415) (lf 7674728321559367811092) (lf 17114718415) (lf 17114718415))) (node (node (lf 6375612431) (lf 14362402902) (lf 6375612431) (lf 6375612431)) (node (lf 69823216672815) (lf 131955623329876) (lf 69823216672815) (lf 69823216672815)) (node (lf 136903762043081) (lf 9298239994716249522262) (lf 136903762043081) (lf 136903762043081)) (node (lf 8523800679) (lf 122055857782806) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1220741) (lf 3178773) (lf 6789194543922755797030) (lf 1220741)) (node (lf 3959791659) (lf 112155286749189) (lf 3959791659) (lf 3959791659)) (node (lf 6107553867) (lf 837768490630152238) (lf 6107553867) (lf 6107553867)) (node (lf 843875) (lf 101164465455116) (lf 843875) (lf 843875))) (node (node (lf 3154255887) (lf 3227975) (lf 114362363281476) (lf 3154255887)) (node (lf 3959857203) (lf 117653784674309) (lf 3959857203) (lf 3959857203)) (node (lf 62127843434513) (lf 8855364995867386429492) (lf 62127843434513) (lf 62127843434513)) (node (lf 811083) (lf 7674701296663068655630) (lf 811083) (lf 811083))) (node (node (lf 118207768879251) (lf 3187075) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711622825) (lf 138550545711156) (lf 16711622825) (lf 16711622825)) (node (lf 52232775720983) (lf 9371954898024021098554) (lf 52232775720983) (lf 52232775720983)) (node (lf 8892402629997261095088) (lf 8191048005539336503318) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1318945) (lf 16912539772) (lf 1318945) (lf 1318945)) (node (lf 104466222612656) (lf 17046683738) (lf 104466222612656) (lf 104466222612656)) (node (lf 6107521051) (lf 9372081028500401651824) (lf 6107521051) (lf 6107521051)) (node (lf 13872496543863466164280) (lf 7010555466210603302938) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 335877) (lf 3260709) (lf 118758396592166) (lf 335877)) (node (lf 90673421238059478307651596) (lf 139646432886789) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 112713566560397) (lf 136347495350318) (lf 112713566560397) (lf 112713566560397)) (node (lf 57731273252903) (lf 5903633721598635327502) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5436088337) (lf 3408215) (lf 5436088337) (lf 5436088337)) (node (lf 93091568025198314593337364) (lf 1135033558861054054) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178579145) (lf 9298167918430513791028) (lf 132505178579145) (lf 132505178579145)) (node (lf 8389533805) (lf 5903651739295679725588) (lf 8389533805) (lf 8389533805))) (node (node (lf 5973155865) (lf 116557292929029) (lf 5973155865) (lf 5973155865)) (node (lf 105015911211163) (lf 116560715481146) (lf 105015911211163) (lf 105015911211163)) (node (lf 135804250415255) (lf 9298122896727891165262) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056437) (lf 90170020102166) (lf 2056437) (lf 2056437))) (node (node (lf 88253503491431971867082756) (lf 1144008872278605868) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289283) (lf 810742494416715820) (lf 117111747289283) (lf 117111747289283)) (node (lf 69825498701915) (lf 11811971120) (lf 69825498701915) (lf 69825498701915)) (node (lf 1040507) (lf 8191291202118238208026) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1384601) (lf 3309873) (lf 122057602613296) (lf 1384601)) (node (lf 8707655931444491223180) (lf 963882476215304197) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232104501263) (lf 116554273030190) (lf 52232104501263) (lf 52232104501263)) (node (lf 66528037642343) (lf 7231817309306648477710) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812127763) (lf 3514795) (lf 1812127763) (lf 1812127763)) (node (lf 6936804533563976614036) (lf 11543461932) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839151171) (lf 1008922871206674486) (lf 5839151171) (lf 5839151171)) (node (lf 1957999) (lf 7305658332095684329492) (lf 1957999) (lf 1957999))) (node (node (lf 50031738707987) (lf 12482723845) (lf 50031738707987) (lf 50031738707987)) (node (lf 16980091067) (lf 136353133035596) (lf 16980091067) (lf 16980091067)) (node (lf 66526426882121) (lf 1008922871206723668) (lf 66526426882121) (lf 66526426882121)) (node (lf 7852433461) (lf 8560117995003019984918) (lf 7852433461) (lf 7852433461))) (node (node (lf 88858040197222780681601030) (lf 6040174599) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023044291) (lf 918828887084285996) (lf 127008023044291) (lf 127008023044291)) (node (lf 8523604055) (lf 5460875833932270125068) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902529086) (lf 8191183119025716002848) (lf 14093884496544902529086) (lf 14093884496544902529086)))))))
set_option maxRecDepth 524288 in
private def p36715 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x212a91ec5af010924ae4a3892b0eb521ee473884192822102419c83310f60aa260ec36f182d2ff65fe836f183948ee20c858ea47301940539237a43e20a2474c8e91266354e42b81c29a97171c6a54d4f9afe17546a74d4b8b9a172c6a545cf8b9e354c6aa85c91b09354e2e185c51a99173e6d38d530b9e360a91ac167028145868b08832a467101c25952318b5e48be2748084a45b24ec446492d927624b43ad4883928e220a915c93311d120f649f883ca45323a44998856a44f1e7c38485730ae217641f78805232e1992912c9071145488e3d2854722ee1992910c8d3243f2504419521d82e203c4042521b872a0e64630521786e20dbc4e4475fa4361d94367875f242e1a7c39e873b0ca61f4c32a823501ea010c0428023046a0ce415881f4a4371d94367875f0d521cec21887d0a43303cc04252178d3e1d943af87d102e61f4a90ac04d0959216e42d8828a427241c4435211a1e2222a907c58f0cdb019433688eaa417482c415520d91d2482e49988d490bb24cc42e520981d202120c4c1730109061e0c48027030d481e15b82b50109481611f8371069d480e1a791fd0b8114d610d81de8a5b14b43b08534a4030f4c1e5852aa3ff0b34165919aa3fb229c45888f8a3f71f9c3d8871b102147e63f18395236547963d491e4a2db1f948b651cda39a2042470c93b11c147de47f88d0a3eb1c0c2f887a111ed47ce0b9823523e303d404251ef9162229a8f6c88f120f249448351738fc60e548b9494f8fc60b041c9834a913b100433a47ff929e22743ef87ff0ea60d2a8f5d11312851fd61bf87f49193254446451798c7e45e28f4c79f0e121ff28f3c0e7018d479609d831ea3c70fcc33251e18ec60b2c29583df0065477e04c81848fe71bb43f951dd87d611c28edc4cf095947662208468a21710bc04247f58fd21fd43fb87632215475e3368064a3ab215c44ac9331129474e11986ac913323f444c51d189fa15228e0c5912381473e377873aa39b1da41b051cb8e061ff248bc9170d89472638b880ea38f04ec7cf51c58f66203a4a2c3f32195207e40f8944a3870fac23451a7a34e23828e0c5010ae146fe3b1876f0a5d46f62bc852ea3771c4488f48038fbe200a8dcc07d010207228dbc717102946d609d8f8ca3671e8c400482d80ca20b419951b1821206122dac109029116c62d880810b6946be281850500653d9e1ce81fd1ecd46b63f483a5102946ae3f487b3074a204a2bac7e9074a205a2b7c5750ece15ba8d4c7110fbe1e8c1cf87fea34f24ec4aa51a58892111c01951a38fbe1e7c38487fe8cd318fc33451a18e3a10043da867aa1cb11048a54913845a089c32a48f7a1ca1ff2412c82512261b12410c82111ed467e2d38084a33b251c478519b888a110c01944f189e223c28ccc02f0309465e8bf8954a32b1e842fd87fc918f24944635193928a251c48f5191a1be24728c7c6e322f61ca443789511239452e37e914aa31b1c0c8c5c7df0ffd462637a86daa30f1e243798654a30b1bdc8a54879a2d6253a411c82310f1460e333918190e645fe49d8904a2fb090414a517b847a0a7c14a4915922a1b128bcc3f30cd145de483892511c545d64029169052945ce160834aa2e309041608352a2df13e42a347fd8fbe1ff28b6c78b0fe123be477916b92a2250a43ac92510e945a643a892512ad050e06580c9004e01e40a1420780a2081a8b3c03d020e049a8b2c33100ca20b644b866d923620b2184c3cb08090826028866d04110bfe17f87630611458e0288229040d45864a08854820f041c0828770a2bf0b141b0515d807e1e143c3812ea2b71da43b7856ca2b3153c2ab8770a2af044428f850aa2ab00fc0b58084a2a719c4214913ea2a3014c1e884410805453e245862b09d9453624d83d10805436e86d914d0812101c24783cb08d14536211842508d1436e24d90daa2971fa412386daa2931c748a3c4410db5000600880010a360f6289fc051227d4516028822b0109450e0818126a283040c0b5812690f7250443d513f841600c4203513d884a123c279513b80a610a40425139a03a1c9480a5137875e3fe289ac7e70f621dc2899c277016544c608182f7024d44be05980b50dfa09f2059c03d016544b61d883bb20e9216e4a0885aa253089c894512b87624162894c051039e082a893c0510452083245dc93f1175227e26e8084837b0d4c0de889f128e2142892c397018206e2891c7e50de61e243f95121867e0d04042511f8fbe1e8c1d08804a23b10cc04246b18d621adc3ad834b223724b449d88a0a233169431b5117820204b288ac0790b65444e4a8889ca2231f7c16087a306a643cc3ff44f1903e254a275c4eb00fa13c2887c7e9048e0df41b2510d8fbe0e643888241100643cc1a7510b8d9a0d82884c2c5060d441e0ed829d04b5441619c8302a20710b43e8510182fa0d4a87fc78121fb1f943fa50fb827606da87cc1f321ef0fac32d50f58efa1b9c1b987eea1df1f7c87a50eb8fbe43bc412894321d6227c40f895321eb200440187470d5e1fba875c34d0e9a43aa879c95321e3251c44f50ef8fbe22744a7834d0ea62002876c2bf06951fe63f287f8a1d70d3c35b87eea1d310bc35650e78cfa1efa872c6c512a624564a38914a1c71dd437287eea1c31f840be834ea1bf25444a750dd9042256286dc3d10815) (ReplayFast.packedGroup 6 0x4b2615782ab01094b1e0858140a58b00bc0a052b38212050293bc7770b061ef2938c82910fe0aa2928c56f0ada14240a052318f021fc2913c57d0f79488e1208352a41708dc35652058f56480e38f880ea3eb039c06451e3847a245a255c6d10955478682f865f2191473684b87bb21a946ce1e58406a31f245448151838af61ef28bdc7df244d45d616691e0a2e300d492851678fc6480a8abc7df23e9453e3ef9174837b1f8c0de5137809a4aca3edc01f0fb544c631f9222a25f139c9185111853e463a880c16922cd1ace01e912e8d631acc35850ed8c7e460a86ec7a523c5436e3f391cc9f5b014c86d49518fc644024a3c3952221250631f90dc927f1f8c876493b8c7e482a49cc6f124ed24ce378927092631ebc7d6492f8fc6481229ac0390a6924a6383917a8287013c0a14925872245c2491c7df236504be01e812e923710c48a749198a9e455a487c16b226124061d89136869f1f8c1a74117806e045a332c63f0cc9078601c81e083c700e40f141df8072077a1ecc03b07b10f6e01d83da815700d405540a7806a029a054c035015102b601a80ac827b011c09e411b806e046a061c04501850806024820083ff01240ff411d806e04721eec03b07b9079601c81e4840701241014119806e04621fbc04b07ed0fd602583f487f3012c1fc48018fbe2002333c63f0ccd21a64a38868905f254441748ff92a2240200ac91b002922de48d88b690bf246c42f4837923620da46bc91b121d21f648d887c9183246c46b48bf9236230245ac93311692136499884c908724cc42148b1926622fa448c8b111212226458888890db22c443648e591fe2392429c8ff10a5245e49289169223249449148fb927624e2442c93b1109237649d88dc915f22bc47d48b9915e22e2476c8af11d9236645788d8918722bc46148fd91fa2442456c8fd115921fe47e887e90cb23f4432486191fa2182459c9411165206649f881890c724fc431475b92621d6a418c92f0eb520be494875a8d8b2464362406590620192414c82f00c9209e41480649037209c03240159036005240ec81d0029229e45388b112b62012961c5f9073605f41a687590fbe0d3c36187530d7a20144a988f1928e23c42e0434b8fc60d2a1a9c7e306a50d363f1834c86a31f8c1a850e38fba438a402c7df100917063f085c08913014c2445235809e48d2937c7e724dd49363f3924ca48f1e1c92351e7809a479a7a6c4cf1e994a163779284a4d31bbc93451b78fce46da3f9c7e50fe547263f391c8a38b1f9c8e252c18452082295fc227040d0c2602983088b6b013c2da51958e1e46528afc7e922bd4536029914ca28300fc8a05153845a454a8a1c03f2285082e028820a841f0144107440780a6101a205c0530815101602984048807014c201440980a61022409c7e7102520463f38810902b1f9c40a480f8fce203a40bc7e7102d0836028820c86d31fa41b440b9807a02e205ac03d016904b601f812c825300fc0944127807e049a065c04d0195445e01f9116828b013c0a24149809e05220a3c04f028d032602680c8818b013406240c7809a031a05bc03d016d02ee01e80ba825700fc0954141809e050295ec03f025d07d602081f487db010c1f643618fd20d821b1c7e906c50d963f4836486cf1fa41b350f58fba43d23fbc7e50fed1fc63f287f0a53b013494e529b8fba4a6a924c6eb24914aee12b82531c6d4ae61d281869033206400a52b7a4aa0a6a95ac44108dd4ace062809b2563027436d52af9f763fcc0c88ea6a55b418c955c72520b94aa676881911fd14a9e2be8f9aa54b101c1e98770a547093412587712543141c2848032a53f401c851862921494376384866691a31f7c3878485100a4374468529d81d2123494e448989120f44202529d813a031a94dc7e10fc634e294cc7830d3e1f4294bc7af0e321a5444e529580a615ba949c43b096e1212948c7850b561f52947cec3051a4162881c7832206194a919c7af0f0a16543ea47db8056112491947d98fb21d743ed528d8c7a48f62d6923ca50f4a1c5c0528b82ce05943ea4fad8b4215ca7a6c719088212ba748ce911e9a068c7d65289803e00840c25287974617245de52858e32133c3a052838f0a16a43e852818e32136c3a0527f86720bfa93ec043249149e631f870d0f4e49e293ac39924e949ee33e873ca4f307f4333526583fa499293bc2b1050949d638887ff8fba1ffa935c03f008649aa939c5cd13451fbe3ee87eea4e30ac4123827ea4df1eac926488d827624ec446831890d72494435526da0623c5c16c908aa4d716942965269807a010c2708472a4cf1c6426b84b0a1db0904876526582760fcc7b4524b8d2a1eb49255263853a0a52930c71909ae1d0292fc69522d71c5439e47ff8fde45ac3ff48cf924a233a92ec5f10ff915462a88770a48f00fc0209246a4b718c40e452598fc609041c8834aa4af1b4c3a0525590ea228a929c41d246d446e88d875aa3071c343d381fd23060a62437c95110dd48de91b8064a4a3019491b80aca49f1c6426b873aa49b1c5c408524b8e2a19da482c7af0b361f42466c90512762332924c7830d3e194a923c339060949162ca856ca487173455452418b962a0a905c7090cc920ae499882b00c91326264920b00c9216e032885b03bd48fe0b28084a45348a42c6484b927e)) (q (ReplayFast.packedGroup 6 0x156c20354c5904e530e4208118a9831b3436c846ea97f00b4014818aa97b1e4432d44b1885219c437a9147080912ae25584b091730f6445c883aa9771ab4a5cc07f0b7152de07a84f4a3c301e42dc50d7a3c2435aa5ac0ef09e552cea4c84f4a96310a420454af8eba1d9c29754ad8d8e1b4423754ab91722122a54c1710b71436639290d8a94f1f3c35654a5821248d2a51c10b06cd528620a882aa93f04eca1d8f9aa93b0cd41de549b8df65012a4cc45d08ca1b6aa4bc21d0072011c0a891d68a4b16e42d987850f5a1dc228fc51f0a4a1dc2a4ac0250109524e23180ef005602d2a48c10f01260d640c5548f920e20c2a46c10f0ee1522e07d8118a9130bc409354878c96041aa42c5270251520e08b800d014d52062ae8144a8ff040c094547d8f9e0d0aa3dc861107151e6a138118a8ef03f408c5475891e159c2015473812602d2a38c09f030951be4308846a8db0b2401940c38112030aa35c09101c6031aa34c74f0eae519e8c59465a1e60d2aa31c09501de02d2a30c5cd16f1442e021910aa8bf475c032884f118604f400983f48993107431480df0991517647d87bea8b713f427c8d82a8b31e4c8d78530a8af20bc49a47538ea60d2a72bc0370076395aa2ac5170231514e373877b0fdd5146950857092771e7c8d191971275513e3b4876f0ae151361208296a367108c8d9544b91f62552a24c1cd03bd511e0b692bca88b091c1b2544382e216cc03e81c8a8831d8c1b3543f859a0d9aa1ec0eb017550ee0b18146a8730ec4845543781ca0322a1ac71d0db550ce0498184a863038c05d542f8e222012a16c1a31d1d50ae44282dea77b0af49de542986d20b340a453cf89f24f3aa13c837108950963cb8800a84704240a25421857a0c62a0fc23d2761507609d83189a43349425b8d20a8371b4c1b454198df61fe2a0bc7930ee1505603c8128a29f1c448a7489d8e3a1ed444e54138742248aa08c2bd1259503e3618352a81b0e8c400540987465022a05c36f127d50263888802a80f0df49b954058f1a1fe29c7c3a506fe4e349c787f8903b22b440e54038f3224b2a00c0f103914ffe3c683870ff14ff61cb824112a14fee1b78b3aa7f31eac9fbc5a50fa14fd60f98306a5470b14951915ea7e710fc3898486a7e30d643b853ef83fa47929f6d1a50db54fae060843b05361b1641186c4a6171e4498552c78b2a1e1428087af246615c43b88341258d4fa69518366a7af166c9eb538b902620543b4938aa7cf11049b1c71d26c54f9637a93e38f22194a9a9c78326a54f860608ecf262a3f9a9efc1fd1ed54f760c38fe6a7b71eac40953d98e22325a9ebc7af27994f5615e877d27794f4e387911ea7a31eac9e653cf827615ec2a453a585824e929e6c78706721f529e5c6d326c14f2609d83f30a994f1e0b08140a78b07cc32a53c3a32e49e29e0c7b50ced4efe3d391ed83fa49e48f68316a77b18fc3d3892ca7770b141b151e38e26478a9dcc24d06c94ede33e8676a1f31e3c87c53b5847e0dc44a753b391f61f029d8c0c10e260a5a9d7c32124654eb616091e4a7570f2c29853a983fa4162949c0c10e264a4a9d3c1f70cf54e9615e8cb4a20b1e1c88248198c8620629d1c6d90501474609d87a923a14e8621f80c10e2612129cfc393273b0b041a6539b82ce051a9ccc17d1fb14e5e075846ca72b11043065393845608329c8c07b00fe07229c7c6c70d9a436a9c6c75d0ec620449c5c6d306c14e263c7852ea70f1404297538587be14aa9c1c07909e94e061628302a6ff0d5c0c3427984f21b6a9bec16302814dee4208826a6f307cc9bbc6f70cb54dd603c85baa6e7091c1b05371858a1dc29b7c09b01954db61239360a6d7092c9b4c24d235d4d9e04a80b2a6cb079c13e53538f5a4d4a9b1c40109514d861bd915ea5c71a3c971535f8f621c6c407535d8efe24b28d3d1a70a914d6e33e83ef0ce94d4e34786750cf21b1c4899353040d4d662bc87bca6af21e43f7535583a607d29a9c1cf0ca94d4615f836f26994d3e1e58402a69b1fbc8f5834ca697030475c5349886a19d29a3c5010a554d160c78f90a68708b41035341820e0bac093533f87b222e4032533d91ca437299dd13709594ce686e93378f7a4cd647f8934a667405c80985411ead440e3529102a6631bd41f38652a65f241c86e532d8fbe0e6c15f8805265724ac4a952ff8de64bfa994c09901894c9e3c285a90fa94c9624990caa6470424990c16502814c7e26c863aa63b071c890531b848e0d9a484c2390d59239621f84fd120624248ce91f711ca170424381a30a9921fe43f8828a63305ac0935317857e0d3298ac09901954b8e37a92e2a6270fac2989311820e049a987d01d202e1eec80042a7905221fc153530d899a18e2985c1f3060147368e690d8a613071431e530787d614aa982c13d2607212c40d53018f1e194a97fc7890ca54bf63d785a125f71e0c3ea52f987d614042c8878f0a554bde26692f588824bce37a91c2a5e3026406352ef899a110425452ed8f56203a975c5a50fb14ba63d2895712aa241c470893b0a8e19f4973c5790fb125162048944a5cb1bd43c792e387d6194a970c37f22454b7e07480c8a5bb1c7c8e252db8df21fc296cc0f303914b5e2aa85b8a5ab1c7c969c607101d4b463c492cf8de61fc2966ce99033239d2965c1bf0789) (q (ReplayFast.packedGroup 6 0x17342e58b13162e46b62c891aca60f4c1c99ec57516421bb41bf87f6a65f1ed4984531b8e2e54a21c1c6ed07065012984c501282d4c1ea768b24a1bb1bb43fb4aefa6ae1ff23a2d2070e871d14363874291df1bbc270873a901318fc86e47878aea2c843c392d1164a14dc4b88b1b0b9a2c4c37784e1101218542209285249e172c15a82b7162e11a488585a7261120262ba8b210e2e181c1d2873b162a49348fd867d0f2a2c7c385933c8f0f14dc58e8b1b2a7a183a2bacb1b101217643c3876726362c9c2ba88090f0e4c6c593871f162a17bc58c85012a4520269688b250f0e1d9c3b784f726362c9c1d2940710222bbc369871f06d24d8458a8177161a10fc2e088ef21e91e1e58d952b164a470c98d8b270f0e54ec58f4787aa562c943c38b232a862c643cd8b1b26362c9c380867f267a2024a98879b0efe4ce42e685cb0af22c4c58b91ad8f1e4c1a404d31b164e2c6caa18b190f0e2c8c3cd87010cfe4cf4a958b25235a2024997533d8c7e17643038b1507e64cf2969c60710291e1ea958b2516364c6c59387ab0f0e10fc58a871f0b8e4b4c58e51c38b8e2c723c3d31b164e1eaca9495492a562c9458d9543163213f43f0931b164e1dfc36986d10dfe1c7c38d8b15163e17bc1f9863f0f4a1e1c15d82c512562c344659547090217342e58aef096a2c4c8e18b168f0f1eac3f0877f0fd21dc41b3878702ee2c342e08b0f277a23caaa4d31b164e1eaca958b251636550c58c84fd0fc21dfc3f483a506f60df48fd8b0d15de2c7caa382bb0ee21e14a91d523162d551e3d2863f105e250c87a554396364c6c59395430c0a2c74a9ec5c72a7955163d98812aa874c6c59387b310264c6c1d28b26aa83100444e94f50aee19ec91a822d2a7f00b4103552ba63654aaa9ed38f164954ee1d291faa6731c1431f867f267154e60b28146a65f1b7c98d8b270efe4d7c40a938b163e1c7c1b5863f0cfe2c5499787eeaa6b23fc4a1532fa65e252aa98d203162954861d293daa6372c6c98d952d163a4b4459285cb0b9a2c5c97b8b12a9eb10043da856ca4bb1e8492e531ba5a22c9436f877f162a53d458d9523162e140458c919512a64c6ca89c81f0fdd4c6e2e585cd16264c6c58b5503a5a22c94280952ea9eb2c54a7a95032a622c5a6a9c82b1aa5540ea968b1d25a22c9436f87030efe540c2bc85a50b2218b45918b192a2646544ab895512a6244447d881f0f7a54843f7867d06420dac9728b1309721cb4a99c29d078d540e9688b252a66540aa7fc6f7050153d6a968b1d25a22c9436f9533162a53fc38187e92a6a2c7c3cf91e912ae2554467891111f654c458b953b0a5e14aca7a95390cfa19fc59187d70ee2041c1629318aa771dfc2bc85a5164619fc3de5539a9ea19fc59187af07d62c6458983f3097210ec2405535aa5a2c749688b252a662c54a9a8b190f424654a988b172a721eb4591953b2a0714ac1f59502a9eb1c9c25c94f4aa771dfc4aa88fb0af21ef433e92e52a0554e6a968b1d25a22c9436f8b150e0654cca9a8b19232a54c458b895511f6255c48887a10fd21dc458782c505960b3458695390af2169459183232a4154e6297852b024e020403f8169269e081c31a8679096a54de33e8726aa6b1fa43da8771058a0b34a988b170b2215c42978161024d54bea978b16aa6754c43c78b16aa634b44592952f8b962c6aa96d4ed2a3d54ae9c78b26aa530e94408552792aa23ec3de546d848a0924a365525a3de256c8c550f78f1e43daa91c5cb2a3d54863bf87c0aa3f4b44592551d906a029aa8dc2c9020e0c1aa8cd18b0d7a0d2a288c88511f624b416f85110f81545e34687150e75545638b91c4aa271e6458f879b0f2e2c6459395098c0a4d7aa80d44b231553ce303935ea59f181c902477faa122c743b9896f12e24b3c58986f50efe2c943ba877b0efa2c8c58b8b0d0b4a0fac295865b0a5a14140f594f2a59f5404967477f8de645b43bf8b16aa2305f409d8f428a931d343a3874b0ee648b447083190a920c842bc87d4aa1f0fcc8985509aa124b3e5928773259d543611f834aaa13174ca848b12a7ff1be49ff477f8efe4ffc586550b8cfa0a7439455098ee653b496d8b24aa0f0fac92455058f1643f2a81cb132a03173458d54eb84fa0a0c15780b4a637254c40f919d06d625bc4b884f70ede140458c8b1b0bf610fc2e0817726362c349b490f929d54da63b794d526d20d9a98dc36b06de43d4588931b15dd53fe2fa8b1aa9fb13348ec50f98dfa43e287dc3a121f553ee3b48300a9f30bf429654f3824a466ca7954f783e61bdc13e545da8ba2552625c7750efa312aa7ac3eb162553ce37a846908e2194c07786a70d4a0212a78c77d06de1fbaa77d1910ff9470e37e91c2a9db171c58d54eb96220dc457754e987d614ca9e2c6f727894a8e3f492a2a9cf171c63f54e5a3221c9a448d27903fa242c448831ea8a313ac27a80e90965496e079925a8f871f243e18770827f00b4013813f28a1538e16c81dea86b101c2019151286953860b287cd0f8e537e0a294dd821a042c3b854db8122038c06254d9805a4df2a6bc0fb023511ce36386d108d911ae23986cb08d55356165824b06cd534e08b832b29a3226442354cf881e0f2408c94ab07b153360b48128a9971bdc32a54c982ca08ac1a1514787da1bd48a354c78cde) (ReplayFast.packedGroup 6 0x5282accc019004202120e9c1d3059d565e00b801f0109562eac5812885f3041c09442e985f20ba43b85595882211e42635483a43e520aa68d4d10239564e22b80a8ab2301e403e85b90a0216eaac7c92b120619a2ac6c1272b17457408355898f5e1eb4203558782560bac17d8770ab0b1c7433b558382aa51daac0c095012e1b6aab0c5592ac1553e113954ea98b00dca62557f806e056420e94c4a90b040ca4242b38de20acaab0c1672845526e07180b2893300f40758084891b123424c86daa5bb0f6445988bc902f1c7c40b4d4f8956110425495612959352e30492dc87170e2ca4d45cf9a96173a6a4c6eb249d173e2e78d4f0ba2174c6a44d4b9a96173a943d287094a55f42ea8b76aafb2e64252c5cb0b9a2dca24ec49d094a1b6aabdc51b299d51ee077845d012e02da055c0ab28f65122abcc07f010219c4356557782ce15640a255759052226419542018092105432f882910ca0802ab9c0fd02b2145c43dc11910f61622ab8c4a30805445603e911483c7084c0e681e2aadf08e41188654aadb128c97848bf8a0216543c28530800b22fc8eb800507e955ae21184a3269d447607a911caad300ec20c91d6aacf035c056432d82b60cb2ab2c2d702ae045aab1c173086216eaab0c0910189557e8eb87bb112e0ccaaadc0d72aa7022c053555182c20404094485b839a216aa64d4c9104d53864158827106a520e4209482a993210408e5481803e01a405a53c582d24af289fc103025901560b0805495d7009c05a4abb892e51aa159c2b30e8123f647e8828956f25cc4ba8084953f25bc4b88084855b0ab411c873c946710ac077846309e9287e43f82a492cf109c3e8467388661ce4336c0f509e5194638187972315162e3c893c48013011c0048e748ac719b42c44059917e23aa004cdc9009601247638ea70ac619c4339865100121f443e9855d29c100266e480491d4e012c76385630ce61944a6e800912ce3b2a004c00900923a9ca648eb91b92012c76385630ce61944a6e86711da2197402c80570f761a1c46b88eb0b16287c0a2456b8dee194a2b1c0491d4e012c7638dc90ad6082c01681d70ca2158c89f81448ca31e3c328496782ce52022b5c0491d4e44a474d804b1d8e020c03f856b1d961574203802f028915ae0248ea704563ae41168ed100fe00242bc87bb0fb228cc16c8e5b00ab0404093400980963b1c6e4865100121e4c2b594dd028201247538dc900963b1c32887930012158c0eb855d00fe2a7c105400980923a9c0258ec70012259c0b28167227e3ae476586710f763b42004c65105a21434004805512ce049450f8e5b11ce210408d496792ce19443c980491d4e012c7638dc92ab5287e328850d00aa01640b181671d323b2caa8858e8b171944286804b1d8e015402c85370aba162c765496792ce012c76384270846020432887930a621404282814492cf0204328879300963b1c6e4810112ce3ae4175955292cf19440258ec7084e020c040807d0f26259a4b0c4270b6d1946575804b1d8e2adc2ae8ecb2ac2396c4b08ec50f061e4432486511da12586ab08e5b2ac6012c7638ab70aba3b2c2b38ecf0a6e2bac0248ea70a32258455d8a1f2abe013c30f861d1d323b240b180f3010a45141138eb905b23a6a55dc5190a6e002c004805500b20b443c6811b1576211442488b711da0f642e98588aac35584575556380963b1c55b855d1d96159c767853715d610942118ec91d8a1874aaf85191cb655863c89116aabf002c02a80590b120f6caaec8b711d52adeaae8ecb00963b1c0248ea722a63b44aaf814502c2059472d8eb90fb21eec28b8ab6aabf2bac0808e5b0f061e44328caeb00923a9ca648eb90f762adc519851905b23b143288e9aaabb012c7638aeb02ce109c3c185b695d70124753804b1d8e372457581670aba109caadc145005e53743398406aaaf53740a0496780923a9c0258ec71b92259c105802d03ae554e2b1814492cf3b2c0248ea700963b1c0278dc90ce219ccaa98ed129ba1eec0a2896707fa02122b1c5630ad61dc2575c0491d4e012c7638dc92aae158c2b5877129ba075c54f820b00fe050254fc04b1d8e159c7678dc90ad6537476580491d4e1004338955326be3b4454f87bb26423ae254fcaeb0c022a7aaabc0491d4e012c76395570ce63724aacd4dd0291555e0248ea700963b1c8d9912922a6196289fc08100fe44faaaac10102c20512aa9c6710ce61f42aa8c0491d4e012c76386290c3e3b24767842528ea159c0178031028a01fc103554f839e07d2aa6c78b25b5552e07680b2aa930b2c1258360aa8f19ec9a18674aa87196c1198652aa7b1bd41f0865aaa1f1bf414154058f5654a29cbc0f301ea0f0a99ec0ed01ea11b2983c0f3272d2c8637784e501d611ba58fc0e526511e1e39b87310db515d62ba8b210f0e4c1c58c952f164e2c7c2f88b1a963f4cf4592930716321e1c2ba8b21280a2c6c4b7897109fa171c2e68b1d16261bbc27086330c7215e42d185a7038e481c042874124c21d0ca9e8715162a19f4a878b1ea80b4cf4a02553d8dfe1c2439d8699163d54c627e85c0a7674ecc4aa552f874a46daa95c74307761f62a91d121010a1aac3ec5503828215baa76c7a323154d8e22084cf26c5505e3da92a2a80b54bc59247878f0e2c64983d33d164a4c1c58e95031636)))) (q (q (ReplayFast.packedGroup 6 0x550c3568652a66b1e64380867f0cce4cd43df56b98dc6097aacac4552b295ade38583f311ca19a2b5ac7e109f624aab59c65521d2196a99cc77726715ac632d954303e95abe4838668ad5b11043778f4d012211bab55c82512395aa615886f10e815a9e12082c103fa0c5c14a96a590ea223ab51d03504b23912a7dc75d29f54d961229364ad4319f4394569f9d7254e473a569da62a032cb4dc09b06cd5a660c88ebcad2f54e40a3816106054e76160817d09fa446c9ce5695853a1d0ab49c6fd08e15a4601980532ccd5a3e01883d32ccd227e271889ead1b1fbcb45d1eb129d5a261b88afa8d8b10fc36293b0ad0f1bc4b42c24704f95a0eb3d94d4a8bb517432856818f562042b2ec9430d7a5972b3fc5f902fa200c40086bd0d761d448b3567d8852100a43cd0f510f250220dcc7110c0203040dc8804acf700a40168184acf31b1c3ae8810acef00a412294eaaceb0e7cb38944b0ca121b6436894ca6af4d5c8c5522f89ce48bab39d4f123d6502aa86c2bf06da5432b38c3230f3a1efa9f5c71327d5517e11b945eab1f18fcac754b381de52ca001c04700054fa63f493e8a6271e3c989517b8c7e45ea8bac76f22e9599636f9664a92b010ca4a559581b65652055c2130155080610c8200ab0f05acac3400580960012a69c15729a513260ae84c891cb17dc47252a580a64a92a92c7a32a4959be03c947e8663057c19855f98f2e57e2acfc0d72b3d43ee2ff90fa827f01cc09f53c782024f1aa5dc435297522463d38890a8d31ae4a3453cf8f524f3a888c707222159a61609668accf1c6cb3354ed8e0653b2427c153109d591e11b9646ac771084b1d5219809e4862104c22d04110ab637882aca4b705a492d54e3843a538aa53c239294d59b62f69412a8c3171ca3052938bd64a4ab13c49725bd58962149626abef10ccb1255a182e25682ae3c4452bed51660919458a90b05b4a42547d847251f2a8bc22d2b8d5126109944890131c2c40454c7821648d2a4dc435298d51d63759516a7a71094a3a40c3819e030a971c78325c5250630093d2924b1e7c4a049198fc62492097c169025d0f3e1e78918921f00fc4874b118aea2c42048c091293559ae0b4947e8013011400453798f224de29a7c423269d122621284888ebf1b243af430988460c22a92c3952a4a45cab34c23f072a0d2ab33c7b12a8d3ad60cb819b1d69588e1649622accb4d5ca765663a2d24ec2b30c42110f7056443d53a18bee4e82b2fc7ab23915976889834aacb71a8499850db874a436a357c6af0d6e519ab2cc4350b75062611a8188acaf08bc0fa56559256222c18b42fb82d64af417d82f8aabb188caae55dbabb60fb2b29c0ef017559463c78658ac9f10c42db564d884a123c204545fa40e1ab2427c54101fe04f202cc53d0c3a213c02c8588909f14f423c83f486631eec1984003a8be0014001884f0279592e023815310554f8e9f181f4ac931e0c32a56478e6a09bc15c564581d2125c97856438d9612bab20c59b0add525627084e9292a0fb2a2ac0fd02b25152b1fc15f105558f609492bd004e56640f680b2ac77057c3dd858e87b300ec45a882b0017002c1ec563981da5802b1bc0e7265112ce36986d9096558d690f95dca2c345840e15633889a13b2b18c6c70da609f288ec237223958be050809f0db558b63c795e2ac5703d411b8739057158a607984f4ac4f19ac2488404ac4b1ce490555cd81de5732b11c2c700654afe0e792beac4303a4276561f8e32110437786daa433058c90c521185820c7c908834aaabb105c28a84512aba0f62b0ec7b324994dc63f49370a34b0b1c16491a4ac371bbc7a6961981ce44da3c0c78125b5585e3b087670fa935a621284049ac335a46b085f71b2135a62fe85f31ad15856296852b0f26450a8b6c6ed22d9478603e91e0ac271c1c14b561192b6200ab07c2c506f64412af7d5ef08d157aeaf59604ac1b0e949c6560b86e22d92b03c6f508dd5816af48bb4abd757a4af59606837358140dc560981ca4bc2b03d5e9173158164298958abff12f4aff560381d6580604980b2abff030476455e9abd2170c2e38ba2a6731e942bd9338abfb1bbc11b8739221611a2afdc6df29e157e63ba8aeeabef02bcafac249014557ce5cd85d516f157c61208946abdf1bf4059846aabdb1d9c3b087d0abd717445de55e9978e579e2e58b9aa9170534a45559d8ace0512acad59508f25672af2d1d711d616321e6c3ed2b760f3425455e38dd61952af0c4032b0a101aa46c1112919577e22a95dd8112577287bc6f521ed577606780a8abb71bd432a55d9a93202d2aebc03b082e475aaeac4270109574e0729598aba310942498402ab9f128ca3555cd88c602d2142c4352b9509ee13d86cd050951660138021003200b4a2c55cb82e21262ae4c65d04155576aae8588a8fb05cca3e55c78ce2082aae2c429080d570e2b581f4ab8305cc3e784350b6d48a691481c2ab7f03ac05a55bd81d602caaddc3cb08460fb2adcc42d0b6556de06d8453015156d622a80a8ab67022c05455b18f66182440b559d91aa234c458921f2b3a10441fa55af84720212ad6c69f0dd61cf2ad5c855038556a622883d8ab4f024407180b4ab4b08cc89d559fa43e22ccacf55a38e3e2052ad0c4310c6216e2acfc45707b2567600880a8ab37024c35954a18096) (q (ReplayFast.packedGroup 6 0x1ddc286865112aa2ef4bd886df0a1e19444ab89110e06269c57f9287176e162c37b86930d2219f439387292a6612d414e81c50932530414055338ca2255c488870328ba1ca41909532af975f2c59a546da8ba1ca4190829d261651b4a7b55f18e2257c2bc0c3a12f015f7ebef85cb16d95f7e69c97dd8b962d8a1ffd2a123360ffc019541f853e507aa7fc24729fd5f6e3da8570a7e703049f9542186465082b69c6eb0f225b4abecc6af26ad45ce4a186bd222645ca888c67f03fa44423c6c3870f1a43f2bebc2b129ed5f5611e829f04b95f4e38a87b50d1a19d2b0dc7192c354d2e191934a8257008409557d182160522be7c2f7078d5ee6378873caf2f1c54bcb56e7af4a5b9abd4c5f32f511bee37d87f6af035ee42ff88e12f015f363819664adef1c6c3d896f6af970dbc28857c98d8e52b4238842b09e504ae035812aa7d70e7431f93eaaf8f01e415c57c5866e0cd4903808509ca1d02be1c16f03915f061b99752af7f010c01e8470a85750ac4a45799873e5db2badd2d12eb551a6bcc86508a230c8c1ca82c10f2e1f8cbb294690a210ab6118963105595ef60fe88a1245a0c5abddc02d03055ee62ff93cead5f172c68554578c7e515a8e7c4cf239d238eb5788e2a8af19fca2b57b78cfe5ed648c922524f15ece1b99356af2f1bacbcb53eb83fa4faabd8c23f06e2514c8f5834a9a6b172c69a57af8bf25ea28c0d18105355eb6116820caf5707f4b8f57a987260b043f184fb02fa5e942e0911b8d861afc88d8950af4f0c8c84757a587260b040be9700af471e5c8e544f189e24972bd0c4010add515e3bb84f928ad56fe04995beaf3f0e8c8c5579d87365432b4ac4b52d295cae4a9880491bb15ec27c877711ba23ecb95851ca8cf0e64388824128cd5caeb959182ae1b05f43f193fd2e022284b8685c0af3723d414e88cf0e8212d49d0579992a643c4a8657978d1a1cf2412c71308762092b92c43f2e495e5640888130e3e1832bc9c6d305015e4638895f8af1f1bac329578d8de209fa1ffc3ff2f170f841ea5519a1be444ca8c578992a6207c87a535b8de20a02334c7090cd149d61b8823f0dce49d22a3c79b0af613e447088fb0a8e4d6c8c1450f91f61ddc3cc867f2806143c3de545386e2514a615c37118555e1e1cb9672af0b0394063578384520ae2bc0c95512455dfe85290a90f76422abbec7b30ee15b4eba096d2aef70bb43b85779808200fc183577788021ed438e9546aeeb1c449ab57738d1a22726c5c5ff1b155dc627d875aaedf07f4334475b8fbe1d6ab9cc7e321e25ce2bb6c71123155dae86f8650ae7b133cb9e974eaed3405c7cd818f1fc55d9e38186df26ad5d9645097648eb751a43ad892d23de5d964aa9518aec7468cb848952a8d31b04a344d6f9ade18042fc8d629adf36a42fb8d6eaec31c0cafc575fa14a427c28c8f16aebb34d42e58d3caeb71434b0245078ae215bc2838404ac37586c94257599d96065c7cd5757a14e3af4baac1b11f0d5d4e0608ebcad5b133cb565739ae7224aaba8c68d0e7d5d3e37784cf25695d36267974b888211b2a46d62f29195d261ff9546ae8f5bf423857458e3619d2a2bc79b28ae460aba1c6f30cb55d0602180410cb55b4eb6996f4ae7f1ecc2b6558f87e6563aa01c63f2805441e375873f220e1952444c88912995cf604884acae771dec3ee84f92e155ce6360875706955cde0be8bbeae6b020427757338dea11b2b98c7832d615cbe20f882aae5b172c5df541d857a1ea4a0e572b8cfa0f5c32957298f5a19d2b93c049008a0a62b92c713122d5c8e02880530cf55b8638096e08a231e7415e8510ae43172c5dc5221a442131ab8fc7010cfe1e64333571d8dee195ab8dc0fd022d1efe33f87990f7d5b9e0be96e6ae3307dc88857178e0a1ca2b85c63f2e155c5631f870b122d5c4e01883e12d61460e3bb9182ad9b1ddcb6657098eee5c22b87c7052e1d062e049818aae23009c09451838f36460ab87c4b90e4d5c3635f892cae171e944964577826215da9dbc87512220a5439481f7276d5c2631f87992d695c1e38d87b10ced5c1638f8466ae0749549d857018fc623cc47c892d23de1b041a945118eee1442b7fc42d07d923961f988e51011205e30388169d2f406474b81b11ea95bf636586d90505119e2208466adf7010401e827aadf305f45de56f783ee19da227c44f0e595bd6a5e96f50ca95bce01596f2adeb10bc1f656f3805e0632a46d48d03194fd63c893f4a8231e74a0856f181da02dab77cff71f4a069c7a24fffa7625b9c8ce88709d1b3a347a481b120093df67be8f85033e399a7bec19b032e3aea75aceb51ffe3d1c0d88e8a9d6b3ad47be819f1cc95bb676a8eed03623952b75c16b28fd5ba612382c507020d9ab73c4fb0bee10fc2e056e5833e398ab71c1fd26695b8633f872888cf1334257445f88be119c36d56558c7e1e9c0fe9654adbf560405a54eba9d6024c14156dd81da02eab6dc6c72db31b4423456d78e0e1ca2b6ac7ad0ced5b4e0f58032a33300ac8cc56d1883a5b3e03288d9098d5b363cd857b0f815b2e0b6812a87ff014c1ff8032ad93020c2db53498b6e25849a456c7896a11aa47fc8ff12394cee36986d926755b16050809308dd5b0ea468184ad8335dc6d885ef1b41456e8ad92350aed5afe01580c6ad7b0b2cb3d8368ad77) (ReplayFast.packedGroup 6 0x5f40bf8775055a0e54160879d03c2173436f865112a6207ca78875b05be43c44aa87e32be20d4c360892d030243e4589418189fa13dc59691ad166505fe3ad825103c20b7c1ca82ad0ca2255cbb2879d058226f44dc8b73030205fc1a48b3f21f22e0459286e1087a519cbf583790c82190c40e434982fe06044dc89bd0a1a0e54328895511f648b4442879d05820c8c3bc967106321f0433e86830f1e1bdc97286551702076c370843d05c20b7443d948b0692455c41f864110312dcebb295f116491e4e3c9852b0a5e0f94a31475b83c20b7c1ca82ad0ca2254c40f895511f6255c48887030f3a1d6c3ba97f50dbe53c42e6896b12da2bc457b86f507d64b9487b867d03d61c9c3de84b50af211a4a2c919a8eb707841ca82ad0ca2254c878976505822c24287c23f12a1078616f8395055a19444a9881f12ae244438181e10f3a2dcc3ba86df29e2143c59a89a71346162c9bc867d07c651b2287d7f515fd0b7e15682df2ffa143c2e58b17055a5ff41ca865112a60b0487893fc8a1f5d9428787771745143ebb2850f05a209445d183950ca2254c38197650f3a0b0427d96b50eb626f44dc83790d82190432188ab128e06040bf80148a1f2cfc3bc879d2f5e2e8a16fc2ad2eca07843ce834505be1ddcbd7850e85bf0e545d187752d125f32156c2ad184e0b7c62497f5160a4fec5dc85cd21f22df2156cd4d0559360ea0785c09a9b0d140c383950ff631ee1d39398855b309c5da8c4906de5fd43ba81e10ff60d1457f82b12df65f8415683210f3a269c59a8b1b066e5e6491789550e8623ec8734c27984e5d945ea4c27aeca2f1cbb281e1072a1fec3ce82c1068a309c58482b10de24984bf08c7b0642462c4aa922d062e2c940fe8d82984f2dcc1ca82c1047e47e44a990f112a12dcebb28bbc85bf35345cf8d4d05be5fe45cd976503c21e7461385cd16e5309e1ca87fb05820d1461391f905622554bcb922d1b0e51d418b83212fc151d60fe8c82a3f317e48fc4d4d85be5d942e58d4d17a9360e5e78b0905625e5a6a6d75b05be0e5416085cb2ec65d94bfd8bcf17021384a3a42dfaeca07841a2850f1afe0b7c5b9d76503c20e543ce8b9f1b062dcc36986ff0e2a462c4ab89071a9a31241b796892fae2cc26a6cc271a9a361c64182b109c25f8c93c4d83aeca5fd45d142df889a5d940f08b9f0dd6360c624836f2d122cc40f982deaffb5d940f083450a1e2e625b9d7652ffe3124b4497fd16e55ffe6138d4d2ffb1384b5457f9aff25fd4bb28ba30f3a1ddcbd757fb889a5d9494357f9afea5d940f083450a1e360abfac37118915fc63688470afd71f8c3888241122d5dc63bc9670aecb0784891572b885a14cab6cc6ef09c210d421696d911dd59fe09d8d8ea8c704940425403824a14ba5efc337245d14462c886030c650b7e158827b2c620b7a1c3c78b0fe50b7e13e94632d5107861b58bdf18920e1cb9581e12ee2177ca0191f883c30dac1ca82c10f3a5d9447d922d110a144419187792ce20b7c16e8319062e08640f08847291507860e681e0a58759fc9614bdf86d631245ef83872e565dc40be838717be0dac624972b2ee20b041ca834d2cff47bc4ad967eaee3336c1c28c2eae570dac6248387072a59a48f7895b2cfe2ef2a01c95321e2500c59f46bba3de256c452882109fa17c440286bb0b81500e1b59669070a2c228e7c5710f6a0c228dec3090a61461e2c8863698931e743ba917297bf1de45ef4c458cfe202235cc5010d71218637692608d731644a7a41e190c207821c3c36b0f3a0b04a33851107120e1c35c8779188a310a35cc38707120dac1ca82c10f3a5d9447d88850eb613dc35c878b188a0c8c62482de988b45b4578823f2a4a1c0c59d46b986d60e1c1c48511188a2fcc11f95250e061ae46644c498f8204548de4c4586d60e54160879d2eca23ec44283232ce20b7433e81db230d2f7e1b5879d072a0b043ad976511f648b44428511064659c416f87c1063203ec210853b10f51ae68b683871661144628886b92eb61e743bb858306d60e54160976511f61ef433e875b09f213ecbf89403070a2f7c6178d8f047e2274a9287091b59310638c91ce97bf1e743bb839505821d6c27d97f1185e359c11f870f2a49144635c975b0f3a1ddc2c1836b072a0b04bb288fb0f7a19f43ad84f90a22519c1c4838717be311411f95250e121c3c624889d18811ae61b587772fe20e543ce82c125a21ae4a0183852ee230bc6d7823f2fd5500e968836b0eee0e543ce82c12ee21ddcbf8851119b51ae6968836b0eee5fc41ca879d05821f8cb958bbd16125fd427d966912a6228449694030d722f3c40294750bea135c5c9572b86d60ac43788bbd24c213ec5c997390e1e17d4b9557f789c24a1abfac395058243c4b9c966909f62bfabf9c70f0bea2012bf8c79d22e55fbe38785fb100931ee3888c7aa2e70b041ca86af0fde45ccbec57edafce05cc31b57eb8e065492bf4c07b00f20d0abf3c6372c9e18e2bf2c26104de1b6a63dc70f18f55f8e33e8742afc30e9c1df450f8a1e5f7abe5d163078d143e28797cb177954ce27087428a1f1e74bad850f177a0b041ca97b12e422bfc15886f124c22e24387918b12ae241c2ea8b7709c21d0cb548b1b0cfa1c5493c8bb6a91f18fca4792788d27138431c450f872a0b043ef879d2eb6))) (q (ReplayFast.packedGroup 6 0x1e842ff8804b0831d343f752118276484289fc7a5227d5a363cf8804a6bb1b9cb46525589f64d72870c24127624954870580b8482602aa32c4fd2e191ffe17885328e8f1ffc3a3874d28c91d1e8c587470ffd53b61ca94ecb07f1b7c3f7583d8cf619dc1e8967cb0770e446fc81fd24aa0a52c1cc6df2ce55f6611c8342a87f1e4495f820704560c029fac2cb04960da28bccf87032e3af289fc70b22f1436e096913f287d229e38b90da8df70e04b7482c527ea4c2c87c96ea87130e2437d47518eb21d441cc88a72445597635797d92cba1fbaa0bc791058a5de4a0b42fb8f220c0417d8306b06f47ac6c14fff848205f47ff58358b8636bac19c5cb1a6d60c675c8f81032e4002109c049042560be3f188f4ae8f1bf4ba3572589fa05f42e048f58bee05f421f9725114623d4c16d3fd0eb21702892c17d087e4494428919d21e217043ac9222ad3f030409d969ea44f1e6c913582b83a2093ac14c37b030d609e1bd8366b04b21d48be582382fe2d32c10c5cb174d5e7e388979eb03f1c642544d7fabd235fac0ec5cb1699606e270863c8b07160cbad5819896a18f28eac15b03864754195581782fe2d5ac0ac5cb15fd604e1b88b5eb02315f42a5580f8bda5022c06c7a1175d602e1cb834ea2e70dc48b958098732200ac03c23d12291d4e40188010d7a1d4ab92c2412e492f7e37882b1070a2f7ab80d7010b815ea63d497a8b00b255ca04580390be225a2bbc31f07de15da471c8e30a9960063818802afff0a7cb09568d847e0dc4b4641bd827606f2472c7a511c95ff607a84eeaff71e8c8b957f98ba25d6aaa0c71d2a811cd639a86daafeb0dec1b153378f324cdc49257ef8e1e17d43fe57ebaf4a1702bf1cb630af62d32bf0c5a522071e143ea48fd8f061c5c3d591028d1323f434457d78e3e12a2bdec4a92b5b109c20354e58e0653948e551f385624d6a881c6eb0d3e56b494c91030e7647cc3e957afa84e522abccc5a527a15d963c783eb08d6550c44f576389c211aaad7c4332b5d5d4676781971f3d5d362f297458f42472ab89c7970ff95bee3c78654ab8b14042ca8570a8970754103525d895e111cae2485ba8964972243c8cf090d084e109885a84e309c4b1c56e7828e05043d794dcad9305a48a156bd859a0da2b5ac84502355a2622084cf08d101662098058a9f343dc1f594f8ace304542995537922254da360c6ef0d8157ee07d94c4abe310f448b52c387364b0aab1c6f52e25545612596bc86630894198413f80d604fa35cc6030d710de63758378aa171e84bf746698f3e19a2a7bc6ef2e99529e21a94a6a7f31e149fc54758dde1cf2a36c68d25c9519e0aa94c4a8af0b04bde8df8a79f18148e24bdf878e1d0419a8bdea6eb204c40a875d0d8e1fe247cc2412e06502a479c7b12e891b06270874086a323cc47c892d23de1b041a84dfb885a16da437c2412e0637e22bdd3cf1bf61f8c160879d10de4dd42bd83231bcf2cb42e48b348af715ec27c87770a1a1edc6f353759bf621bc9688bb10baa2dd26fdd3cf10de1ddc286879d0f6e0b043f1945709f215ec9ba83231bcf5b3449b892b1bce37ec0b996c906854dd69ba93cf28c74b4459f5457a6ea21bca08d2d1176130ee1b68c3aa79f4f3c28693ff8f1a4a1a9e7d3ff26eb1744bad85cb10de05fcb968ba7279e21bc5d384f90eee1e7416087e326be2edc58d9457291e4dd45dc53ffa7fe1434af5886f27fe2ec4a0893cf8bb24f3aa08c86f27fe2ec4a08935f09f21ddc3ce82c10fc62f3c5929457291e2f549bac67d26e950460bf93ff17b94f3e2bd84f910de1ddc3ce82c10fc604ec9e7540f82763e429e7d3cf11be24ac6fd939b1b994fee27093ed8e2e5aa29ccc22f078d4dd638b88eea6b30e4c1a9527785820e4c0c783528de71bccba0525985620e149bc81f329ee58c449c82492b9a5aa28d6c68d0cad460628a8f209aab01f49ba486fa35a1ecc6aa91810e2e361c926838f1a96143458d82412bd62e2458d80c10e265d6c2c1850d0f3a1edc376878d10de2cd496f83231d96558c75c51819aaa46b42868bb9230247e696895eaa3031ecc3028d4b102647149af8b1b17120e3c37f9181176d35562e591ad0eee1e746a592d11aaa2e4a8d6c17f177e172c8d64c4f8722313a8d6c17f233f4b445ee486f8e761d0433e829d24ee0a5c4378934a3030304bd5824103fa46028abc8230535439e0b395569bf30b0492c4d878c0a54526c2c17f177d360e120834a9aab13ecb734d4da1e246746c14c498f1e15aa613c71909592dce26186e10e59207625a92f290331c0c393417f82fe5d94592817f2eca5be4af8475b8b8a2e020bfd7f502fe1d6c57f43798e2a5d420bfc17f0ba60de40bf86172eca206487c95ea9033171c5bb475b8b8e05fa321c5c717710de6624836f02fe0d262e38b3485bf1e3c97283eb0cfa4d6429542ad8e324fb20bfd765072a1e7416087e3055a1c8c328895512a6221491688fb103e0b7c0bf975b06920c8c3bc94692ce20c643e0867d0d0a1a0c0a995fb1b0a30d437b878f25ca19543298d5503b60fa417080fb298a21ec06684c50a7613d46fc9410869305fcbb28bc7069205fcbfa8b0086935d940bf8bc702fe2ed40bf975b0b9a2cdc5bc90f917350b7e0248047063d07863c785330a5e0fa48cf41818b16542ca7b417f83c2) (q (ReplayFast.packedGroup 6 0x25e24e8c03d0082091c1be950e939f273c42d85d52485273e42d924114f9268e1cc8a2493130df413d485b9312216c2e685d315952626c82898890b7010487b804324e649ac033870300822a343ba885b0cfa5942033c067139e24ce2e68ace80cf273c37289a3008624cc03389d52492640c93e8ab513ea27441b987970e224d5c1cf8a4880cf273c2268066943345cc4f2406780ce006400b801d32065b4a499c93300864de2499c03d008224cc1b589389267268c4ea896f0e2224cc4e786e526ae1e5c3d087a3149a296401f8043117e29224eac77d24f9274e3d085e515dd273e4d18a1913aa273cc818a7c939f273c93489d2939f273c499c96f0732260401e80411265273e4e780410086640c4fa8657158a19f455691a312ae241c93c8a4893ab268c0208a3893a7274c2e389d4944b0904c244a199346010450c8a2514732acc87b8a8a944b640c5124a2f86e21d1a512c791321a29f250cc6e7134628943d18a19140a28bc1cf871114531df4bd94a198086492402080431452286487a8949128623ec86f9771235219f4b2889f494532ad4546926915a1289652089a314ae286452483730dce28949348a8d13da641c3888591150a57e2512c3730dce289454689ed0e2228a4afc4a25a1ea250c86f803d008653dc5688a4514725c4a50cc6e70ff601cc038807500ee278c5188a190e2249a451298652bf164563ba877d146149f6c818a1c9483295c93e86ef148149fe3758ac4a42f00fc020836b24fe485ac89c04100861bac32b8ac50cfa49e456d51ad807e01043c8837b22112b1602080432359273e37786f1139d2a7600d8a9d158a5ddc56c49a38b96268ac88c7833219643e88990df0bda0e6c3a951738f4645cac86c04100861bd432d590b8e061ca2c84c6ed24614dde020804326ed57ee02395fab1cf1eb434a87d0a7ef1e149fb4a8380e601c403a807730c92a0637989ba90b71e5c01f80430a5a639c2bc8a810f7a216c5415305808e4c12c83c03f008614b2c82c04121ed2b46aa68bc515d2171c56859038082010c3c799018dd6196ac78d8f108e163fe039803f008601dc3ae87670f6616e429858fd8356068c7a94ffb9d2a069c72f4feb9fd60b6c7fd58fb8ede14cac7cc03f008663de3ae87670a6563d63b78530a85b3eaca168f4ab1e75ea409d8548a6ef1e0c9bb58f1888213ca787c15b1e1d63be1f9916eb1db29742bd8a78b1d71bcc52e4a9994ba28d41918ae8952f166c31b4a85950217c45414a3995322b2c2f48a9694532a142ef8a82944b28e451485df144963a602080430dea63a254cc5df0bea2a62c74d7410cae1e0c35658e7807e010c2c8852c8de71e243795221abba11ec910578381ce5e0a7aec2551eb90a9614682a4b1cb1c9420f82a6b1c7511c3c882f8b1c314842948770b1bf5d6c5cd58ddb02e2f62c6dcb6531b3171c5b158d7afba2d7abefd7df0f1e2d7abefc7892fbd63561c292bcb1a705fc65743538f460b041a943f587920fd2c68c0dd0385633e06b9583319b509cad958cb8822475ac64c41523ad631e08e88412b55631611c910ab1872f3c5ce85cb176d483620e84c7241a1622c60cb4b02fe2d82c10d821176162fe11c9154b17b18c4c5358bb81d66292c5ccb2902fe2caac5bc62f313957ee0a695faac7f104cb1f58b5995a33041b88bf0b167171c5c458b18b9a2e22c57c62f25b162b63848aeeb157058ca1158a98c56629e07998a582e20722c51c0eb039162860b481c8b13f05b421885b89a632d9c69883f31a4d62760b492d8ae235c44059475ba8c21d6c5e3589b804e5332c4ccbbd0ba62ddac4bc0e5039162562c485830b19624e04580d9014d624649b87bcb11f03140138140865f0cbcc0181deb11b19f43e94d438e52464cc1f4ce9968230ee5ee836f16dd2ff65fe8d43187633a2c45d73716dd62263d3870d07225a9ac43cba517ba17445e44c4f989e32e2c42cb0b16de0dc45ee588381da6206acb80b297fb2ff41b98371197161fe14681bab0fb1044a62587b870a0f1ac3cc7bb22c961de2e28db4b0eb0cbcc019448b0e73554c38c43109e55de636686d30e794a8e3c89779254561be3028812b0db15c42b985d907de19a2c35c431245e16ea904c431241161a681e907f04aa3932334d1e9232e19a2434c86910e1619e83d903904aa392ab21c6c72c852aaebad8aaab0cb0dcc55b50cf8dee1a3cb24442f8c4e189486743cd885e0f32c31c5830f8161862ca87d08d571aa43558084b0bf1334255447f9d9211fc863585da1a2432c23d8ece9ed704ec7b551db8e32014c026844123b55c4e3879712b0b71c6c3d89722a5534aa480e58598e321b2c245873ab0af109c21884a8b00f1b9cc0355a580825692c2ac02f080559de37b81e92ced456e3b4915aa9fb1bf4a7e45778f3e07f48d4839f12ae2554483922d0aee19a20dcc3a3037114f629e85411f3d614e05a80bb0de25602aeac0532ba95efe36c86cd2f7d614607283bdafd20ef2c27c3a10746317abfac2c52fe95a968f296a5053506f616081bcb09b0594a114299a456163a149c2990d7a0a4ac1dc70d3075612e1b8823f073261263888746b08f08d415c58458dce5eca733c0c11ccd4eb61c993aca773031499493b88d77064476043538be213f435d8d4d06a6254c35e8804924b468c8cb8924b087) (ReplayFast.packedGroup 6 0x1b7c25e836f1f324d340d18ec88b0728641d28287007a28743798583151e277c531458380e201dc16e8513003a13cc40b401d89062864039801902820e9414382dd0b0625cc446926b0039223601e991113d9007616e8077003a101401e888d32222a1a446c01700e20b7406386f3111a2a8456380c107e604ec736488d83fa1e9c3838a1d057a0b743ee877d139a29945338a6b09f2563a241ca19074a0a1c50e86f314ba27944ef8a3a85131b1cbf84287807a144c5458a19008201d403b991121ee63a48fd83a5147100fe020804300ea01dc9bb86f70d5a195a01ec2dd132201c403b851305ba1134277803d008201d401f8a0509720a1c15c9867138d0a1e289803f140a12e438286f3141a1b94038807705ba11342778a1d09060a244a58911050e1c9a241c043217d0a26372877d0fde115c14442878082010c33e971c807f00fc28986f312662b9201fca8109721b8403880770a260b7422684ef143a00fc02080430fba1df414387ef0512115c81b82db1e3d0a2601f803d0082383416d8e32850f12e43708713087601c403b851305ba11342778a19002e031c00d80751296250c46789110e5a1c9c33e8289090637141f7882511e60a1c1058ea2851312e4370801b00ea0a241468825040e376a40bc03d008611aa16eca1912de0b744468817053a2874379829f13761b7c4c4871f13925a024c4c6df0e3e2624bc38a76931350144c489d885bb223440b899705ba0a743798a0d053e26244ed42dd932e287440b829d00e600644e583a5131256c44e3814513f60dcc87a8949110a28743bc87b700e600f403a834313ca0af4191813b05ba095470c49cb911a005c03880c5132e205c14e829f074a26243db8a1d00e6006c03a82070686272c191839d139d262601e80411311277e36f9786932f28743bc86f3132e283453c82bf072e352c5638ad30f3617cca324997911a28743db807300e201d403b8343153e1b7c4ef832300361de43db807300ee5b8c4bc8a730f625ddc96a8a6b0b72265c53849df93ca5e1c51d49cd8dbe25e61c89672911b2734289897917a61bcc5728a05102e11d450e807300e2005c00d8075018a081c52b8343057a0c8c3ce89cf074a29d41b7940b28ae22844468a9c939f3acc1469048939b144c502839d14ad25e628992cf15ae1bcc4e78ae4902f28742898979102e273450283a514ae29d41b78a4115b21ec496a8ad7139f171c56749cd92f2287440b896f0dbe27261c79673074a260240bc71f25a6205c3d595b112f263fc555807300ee16e44e648178e3e205cad8897900e601dcb4085b91392273456049c980e601dc2dc8019028a273450089c914a5273601f80430ba2171c2968aa892f31c7c3798979139a5a0454c49cd8de6283450e838f074a297454c8a79057a1eac90282411a9617645698ac709fa25443d4813b13875c342a488a092f31bcc2898ae50de62834039801912f218245638145138629744e4c39d281d270e3798ad30032005c1d28a5d14f20634a8849798de62834383871f102a0e3c1d28a5d14f225e49af8ade92f31e9cb5349738f564b5403b801d0b06101403980190c0a166ca8145838036007403b89e28a27160c03389c30a2625cc4bc49978afa42524bcd31b0ed20e9400c8017030a0da4bdf86f3250d25ce50c98f92635144e4b9851306d61bcc4bc82bd139a1de44cb89c932062ae24e6ca0914ee37e4912991293931df415e83230f3a265cc8180410086299c4fa86eb24fe195c1c88aad0cfa47b24cbc79d0de64a6c02080430af6279c53686eb24fe195c5b384fb0cfa523a4bcd8eb14a2640c2e58a488a27144c2c1c0432491144e01e804112721bcc00d80750b0628c44ec8ae906e664541038a59057a1bcc57487dd141200fc020804332061bac93f8657156a2b6c33e87a703fa523c82885131df5160e01e8041127201cc03a8583068628544e486f3146a01cc038807500ee619403a801b040e01cc00c908b20aa0c3c0a08f868b07640c03a8073139e0d0c01e8041127200fc02180770b06361c2db89cd12f20c8c8428f09211214644cb49cd8de626ec1b9896a8b0701d40398343139a01d4039834300ee16ec84583231492160c85249cf807a010449c806713be1bcc0338aed06e6284c039801b00ea081c53083430646411c0fe927f15c527364e789cc948b41c471d825920492906120983a947329d45e98a570af62aca514cdf912f12896120823f138d2876039807700e201d455b4a1980ce270a4f1c71b0f624d7c30284032a8d275602080432e82196436e96a093a31e4488449cf807e010416a82d71df1273601f804120560b6c78840678de6019c4dd485b86de268a033c9cf13aa019c42d89cd13c649d414f89d11475278e4e6885b139e275450c89e6939b25bc42d8979139e27540338703007a01041cf89d12cca0a741b5827b139a05fc90b89d893ab1dccc8649d1939e019c36f8703007a010c8d4895712225b1c396485b939e27448d6896b10b6278c1b989d490b7019c4e789d1235a25ac42d86df0e0628945248a1d0f460e7c5144a2580ce1c8c4e789d112d60a7c512807100ea0ae401f804314723c1428d906c9473273c4e891ad150625aa512d1ad06d6275642d8a2513ea28743be89d4944b01cc038807500ee1dec54f89d580ce60fc4a190df2352))))) (q (q (q (ReplayFast.packedGroup 6 0x13e42c7499d873e2b024b1caa50b962afa31dc99d0c7627ec4af85cb12c518ee2cd87af27ae4a643c187d506421f4433e8a2d0d4a0d0419f8709010a380452a8035006e47a42ec863b01de38446e081072631295636f8957122260643934a2d807200dc52a8a2d0efa0af4170888121be25024d7c7d90c7a0eec3a189aea23f17fc88f516b8b9626828b0c2bd05c11bee1a0833f1c02227c31e43818dee091c1c096e903e61beca75515b8bfa3b3a8a2c2b100ce1a7c0f787431896414489fc3410fb144ee01a80392fa944be0818182a24b036410a92373125448610a830f223b0b5ca694017802e4822884c01730d51aae00b86aaa1c7005caea50e1802e5d9247ec01711f91d1600b874497bf005c5ef4793802e1e4a0f0c01703c10ab600b82ac87ff005c1ff5089802e5d22842c0172f89227e00b889ea0db005cb485051802e48ba824c017243140de00b91a49e3f005cb114189802e0622784c01728bd3bee00b911c9d67005ca914ea3802e4daa719c01726d1386600b93e89c1b005c9504e01802e4c726edc0172591371600b928c9b73005c91e4d23802e4872625c017225d2bb600b91fe95d3005c9034ae5802e45d2571c01723352b7e00b91ae95b7005c8a24ad9802e44ea019c0170065021600b808495af1fa40c34ad395f22c0c4728afe95971e441d683b1159644143b4869f0fa52b060fe8ac095a308541108e9c959f00d412b927095970ec4565869f0fb12b2ea429248958f390412a9030889702842254ac58fce5df2560d13f232e542a55cc20d272608b43ec4ab58ece1dac3b095589567005c21891f0955b4b340d7819d1ead2aae0a9854108f648320dec39303792aa60739850944b012c5124aa18fc2495254ec39d27dd27660b889d8850f035c1434a9982da638a547c04b2c7d2a3616292a295171f74c034a87872e4382542c76f22b52a0e1cb9124842700e41094a81ae5a2f7252bc71914ad294e36b8a52911b1dac44646f389721bca53ec163039129e6368983c8ea31c443a848e58e16239253bc5f323a1045e0a6811694eb03f4ab2499781d2265a1fac40f07e9120e162848294e7039c0624a718f6661ba536c791270129ae3c8937086031e4418043078f220c1a181c791060527ee28089fa94cf011c7cf4a6585620df4b434a638fc64e72362c7e10d8929861cb970c94bb58bc0c24a598da25f2252bc4412e79294e366933a94a31de4b3a4a4d8f225a5a524c537293d29063da954094771e44b7a4a398f2e517251ac4e7292928c63c8951a87b3005c21a82372439045e07d8116800f114c1ec88350152001c008803c9453040c8ef4a2581be632a50eca1d201e406c0da8e98943b287485c819d1d9d28760d0819f1d8528661b98b40942b207c87882bf29e21adc1a54a138dee1e3c1f590f703b607a41719671141b005c1f58505235e466c0578470941326fc2e9898c940b14042ca896a94031b1c36584ac90ff146c07d814d299d0a9610a887f054927ee029804f0b2a1ebc2b944a782ba056c3e0449f894e127c36d43058f220c124fac559273527c60b28141028e15a4a6e49eda3ea129cb0c46998d3245aa4f3c2573125279600b912093c7005cad749db8b7a11545bb49d9a37216e24eac16d31c2638a4e7cbd913972dfc4e4c5cd17750f6e1e4840f07b5271e01a80cf103526eeae6852c932f124c063499181ae037c7254989aca602d413a9580930314043d7924492e71fa4162932e92df01f403d86ac919b1e6c38283f30cfe120633288cd090125ae3c2852e9267035cad9488d82da1484c71481791f648b43ce83232ee20c5c33e96f68de710ec38284808caf14140c245838b0661dc6dc45838ba62f22289c7af0f0a6182241c79107020c0216ec6fd049202bc13f4287a2c2556a03bc4c30972348a03ac017010a062411b87d280e7005c07a911d03121f4a033c6eb0d3e5922021c017009e48fa020d43d2dba0f0a01ec03b08a6105c99f401d8d8e1b4c1414017803a260400b804326f2005c0208043297a00f44b5403f9bf247ac871403d807e019c540837100e600f4383829f00ea247c8788a2880eb005c923876906721e44c468728807b2a041b8803d00cd01ce540837100ce01cc48f8075007b01dc1c88df923de253401e87ee80ef1bac52b4075802e1e44383829f13a901ce54090f1103e37e43f7877514b101c6303840280cf005c3c88043321a4de44f689c7144a2a041b889e52d162a041b880671426005ca2990e30ba627d45049799140100fe00b804100861b74a5e403d8082010c00b87910cb219f4a5e86eb15021d343ba8d8317a6228c347890714ae49e456c401da35a005a00dc1971c01006600c8ed0802f286400b801b0082010c32c96790cad006e50c801723f6144c00d804300ea01dc356803f2d021b1cb984019a1760a448314017807a28643798041074a007400b8a8f15d263b487b8ab8802f006403a8073143200741a18483074a005c03882dd018e28741438a65269629da143c2870dbe006424189791439006603a8073143200741a18a1d09060af400c8141074a0e3c143801700e20b7406386f3141a282462589e70dbe0c8c1b7934d1d72068c7c0401d943a120c15e8a1900e600640a083a5071e0a1c00b807105ba031c28986f300ee00742798583141a27c450089e70efa) (ReplayFast.packedGroup 6 0x259e63983a118a119d61068adb0f5a1a6c4b38674957f1e8c18b45498a92298255ec77d06de5fea558c5ed30012a9e816908305b23c4a552c1c7038a2a9435585ad0c621d12552c1c7038a3acc35584e72a552a8e27484e713ca1f6439c83c495373e64a1d901495130b049d6817d15112a560608e84952707f4386839d04820b0495b89509523032c064802900f6081a546c65d03fa4e4c7539315019603247dd802700f203940a08ff3031e3db2544cd4d111529fe386976e94f71ddcc314a6986461e743e04a5f840e08ac11687d294ab02049c14a4f9f32114c70e4a4b846608e41824a4797ee0dc46584a43ae5614ba51fc5950b222f1251bc7090e064f6251acc4f072a0e7c61f4a2d86020b1c1034a2181f6559250dc46307d9285e0778267142b5604aec484f808e213c209930294230394ab6444f8dc22444227891693f3036cad949f38f2e177c3fe49ef86ce535416682ac93d70dbc50a48b9ab6e114c45c49dd8f061dc24d7c37b1519263e37b96489303088cc724969873250ba4b2c3bf045e0c024aec7a30f5e165491985010a260c8433e8319026245ea1bfc5df12b20dfc40049298f5a1a3c482c7830fa50dfe2ef89593002171c1bf87a316a51bb621284932c410dfe4ac85df10062414376837f12b2177c387880112461e84494490586fe177c4ac88f512463452376c37f0bbe2564a1285c712ba345a1bfc6ed0fe21e443fb99090bbe2564a1288a507120dfc48249638f5a1a6c941495f9c860964819495d8bbe256449149299a124a5c67d4905960e2cf4a868b6a91eb1c24b46480f8d8e203a475c15f2ae923967a694db2e9d236eac080b691af0a7cb6b48c78fc257c2462c3e3024600ca443c127005a07d2440c7c71bf502e605c80bb004e5052434c6f50fd21b6c8a5824d2ac600ca433c3a524dd20be1d293cb280920963d7859b253120660f48a0d0a551bce3c285a50d171eac3ea454b8d3e162a28ec0ef09dd116621584ee84bb20248cb919480bf17fc09d91a7223d017607682b880b74b444dc89b300b601744d5805f0a961e0c12e89051591097636f8a5f0d161e9c31f851d157a169497287d91522116444388cf04ba2a8c1f985fd0de5147627c851c8d170af45088a37073a07f42c589dd227621a4494451d8ef61f7401d8037105e220446d845925ce14722a5c9ab006e1f9c96787ab27f21e0c3e887d30af216b42cd83392726102440c854b13f2292c1ce81fd104a0e9477e454b806e152c54989f3148e0fcc0fe8efe8a971e943ee863f007600dc3bd84f90a3a236c417854b14860af450d454b806e0fcc791405f80ba017c4e04459807200dc1908339146e1df4170425da5ee2b542e68a9080bf1a943c1867d0dbe26ac38092cf00be1024345825d152a11642d285cb152511664f787ab27a21f541908a43073a116212ec7ab0f0619f43ee88c527a21f54190886704ba20244728903149e220c2a5425d94960e7412e48c58bb21eac96787e70d4e1a943c1867d006a00dc2bc85a50b5e1f3c3168867118a0304a0283a50da60f041e2936106fa47d4c4188191bfd231631f8867118a0fcc472913109f22a9a462ca6911ea2afa433c9f911ca27f2345c7ab259e1f9c3c1868b0b4a219c4b183f3131d219e54c8039007600dc77a864d1e3920965258a21139a29a240cc1072d951a2e9ed87ab0faa0ec431b44599486018450d425d94962884030c2bd277d017e3d592cf0fce097202ec9ab0c7e01743f392cf0f56017c33e87830d4a1a7c030825d8b361814283928b2dcd01869678a9b13562b0c4728acc80bf4fe43d592cf13561e0c3e887d30b5e16b42cd939b067e4e4c204805f24921bac38b8a350e75017e54d8a0316a64994561405d8fba00d401c803b12d22b9c34f91450d1601744ee8aa314222a44373823d0876209443388c504ba5a5422c405b903226cc02f805b0bb2018431d85ff157d20662fc805a8c771e0c2cd87af0fa21f5435286a7068218ec029895d15b118ee3d7859b24a101862fc8a9480b7017c02d898e80bb1e0c34f95332cb62ba42d7913e80b745ac4d989ab00be016c2d2899480b71a2c3cf863b1562472c4ab891100b61734553405b8dbe185c02d805d00c200e401d8a7b118e19f440c84c711aa48ac2c790c10c9a40ea463c95f0f06235c3ec463ba5ee18ec46388eb0a26173453f48eb8d164bdc31d88c70cfa1a944758ac312ca180c91989e512bb380498f48eb8e121e7c8e589570b9a241c53f86650c060fbc4c048c7807200ec55f86030a2640f432690c28c7718ec4d0454b807200dc19083390a96288a345c69f1a9118ee27e85cd0f3e1f7431f8a3f0c76285c3be82bd2e1620bc4aa888123961a2c34f8a888c770ce43ec867d0d3e2a24ba28957120e49e44f5405f93561c243cf89b3006a00ec31d83f30bf646544ab88c7119e241c332867d00be23ac52385a525ca28fc372843b0de6116425a89ae91d71e0c384879f12ae241c332867d12ba255447084f922de17549748579147e235e99886fa80bf26ac4d9863b07e61c243cf919512ae241c332867d12aa238444288cf0bf619a44ce805f0de60c4c4f9868b807200dc2d292e50fb20c8419c8a170a971df48b0431391c213e4189973a80bf185c030805f0d16235c475813b0a950c4e189854c8a970174030854d0a96)) (q (ReplayFast.packedGroup 6 0xe401a8e0a9f3b3f940c781951f393f967a0819b1fc93cf63928f3ca63b10c498e542d8956109ca16546582e608c41a152d7884e4b5a72fc5550cf538ae72f8e2aa8bf1d8cc7d424faf76093a7bcc14f02b63de2a2ecbf71dfa16e27cbc49709e53cf679e818f032a3e5a79cc96f0f621c6c33d878f25190476a45811c9cc3011c7304e7f9cfe065c79c54579e7e067c72e542f8d5a08ccba1542d8e3e12bc2558447080d3f7e06f841f1aa53cf67ef819b1e793da60238f689c5750b47158e77035e3cb2964cf31032a3dca7acc18f0332066c7ea411d9eb2047276bc1551dad3fb6b178032938f088441ec2d72591030e4e3883d01853da602580491ed1398602480451cc1006e0c7801a9eb7014411480849eb33d6c7ac82db1eed3fae7f582d705b23fb27adc2d705b23d6aa11ceb11f86068c7ba5415a8463f0aa07cff91d62065c7ba53ef9ff2063c7ba4aad955a3b0c80781971f214fa622995b7106a433645a83dc9da7433476953d982ae056484a53cb806e532293fc22524fd3c3e7db8f0ea7931e4436386cf05d2196a9e1c81310221b1c4f6537181be4dc245cc4171171434e0ab8155029a3d1a6d4c04d1b5143368668191031e3942866ced5218f068c72a4e5f9c56397c0ce81991cb93fd67fa90d3082a431a7fac41f08224332756c0cf01b63ab271cc22f046a0bfa714ce2901ae037c71c4e299c52036c7fa4e059c0a3a240678e28a73b3ed474c81a31ead4e0e7138ed2a703065c0cd8eaea6ef3b240cb8f989daf056c0a78ed6a6e30344764536b8c4e42ca9b4c155318d3fde7448f4503623fda702c0d701a23812531c7a914c54d2e21a85b8a67f189c83d4d438dbe1dd46a1533b9f863dd498fc1a720fd4c76c7884f4a6071b2436a846ea5d31e4452591350d594b9e0a88edca5a7088496452cd9fc240540c78f98a0db1f9c38d962f20d93b660aa8ed8a593055ca6883329da7394c76f81971da54aee029842301094ade1a28374a547065c79e52a184ae02b2736c0451cd9380e06980d91c054a6e07d813ca51b4d3c20183d387a614ca945cfa1032e3b427a8c19f032e3e7276dc19f032e3b6a76cc159029a3d42459c14f02ba3b6244bc04b3191002e01d83331126225c459800b23ad49fe210955ea4fb17cc5f3527581de13d2939c567029149c62e38bbea4d71bbcb4446538dee1e0c3295269884e15740b385b8a0d305c4adc4965866a2592825c417079222e2178c79105e21dc2821c26d2de140fe821903f04460854825503fa08640fc10c9068a087085c112822120854996826821520d549560e79162a04f0b5c16d9026a4930b5c1ba43dba9560f6a923c56115694916c6e8b6ca487059c8715241844a5cba91fc2cd15093fee3da85729dff0c9c18c81530f81397e79b8fab032e39f2715ce2b0352064c0d28e5e9c5750b40c8818f1cd1389e7128eff031e06547384e259c4a3bfc7fd4e259cee3cb40d88fb09c13389c7048e151c5638940a6830f042e0b64c3a523daf5e029a723d23d08aa1144723523da17e115c725447b9d6211ec83c5237b0ba11f423c8ec6a45f08741109024800f105c00352258a3657ea522ca45158f4aec563521d9cb63b8c0d18edca43305fc5eb52178af62e125c6cb8d24f22c523ffc2c50ffe48269688b6c8fff0b143ff98d69b9b373449647ffa4121dbc3b190f707d61ffa904c2c516b60b14903c5cd16c547fe1ef8032890f07f42fe83f3090d3a7e0fe8e9ea3e3172c5af51ed88520c24b5d51d18ba62d128e5d1a716ad46be2e38c4ea35b2d5c5a791a78b8e2d328d2c39316b1466e8cd91a3872e0e4c587519b858a2d0c1ce8b10a32f26141b889bea2eb181cad14c4b86e208fc373984106952a8e55184e709d2312c4f282b50789452e571914a86a705f41a951738c6e18cc8b7c16f01e6278a8b5c6f70db528be11f8a2ea2c31e44bbd513f8dce612a89dc23f06e25492898d3c32351223e28085930a611b0e0819432890f030438991e52d4a223c36184868b1b054c2a0858c802f013400b411b82a203ec16b811a801f003c05348d3884208943dd95e48003114420b80db098e235446988b5243e0004ac9511f83a207d2816c7630ede14aa7e2c3c92b513ede0ac815d02be3b9a7d2c03729c13d76072957109465afa7a6c1710b653c7695f822d14593c4e5a9832317a53bfe0c898fc9dfb01fcbe34ad395a62bf277ace791f4a065c7984eb3805a009c1274e4389f21ea49e44e3d8b922d8a71acf9f061a425a707cf5d1ee538067e28ee105b23eda6ffd6170a6134163d1879f0f4234126e0c41d0b1d36a607380849b333bbc771818f1db93646307860d0e3e5a0261ecb6502fa2ed256acad5187a36642f98da89b17383c71e82d91c6907660ec824f004e0b3a31dc6030c75352687998009a43014411680849a3f039c1e14d1d859a061268bc4d909a6021261ec5f91b15257e78c909b2066257c61e48d18182234268ac5f91a2718045c44d098be217d45c34ced898612dc5c74c7397862de425c8b8a8a1f0b042874ac987362b22627cbbf16c60e545a64c3d85b62bc25fbc07d01060ae2573c7af2b8901de03b8d211a7501de03b8d1f097a347256dcfc31fc21c947f44ac99592344a56ac5ed0bce17846c84acd83663d0a564c3931a7d2b0e1d083a318792b061cb83a319d9) (q (ReplayFast.packedGroup 6 0x2e430684410e3e1f9c0ec849709a2072400d939b06721f4c039833905fe0f1cbf2962a80e716ac19c81c905a21edc28683ab1da6398c9699830803716ac05c860d03b213440e484970b521e14a70880b08821c7caa687e7074a4e6c00d8073067e279454f8ab7015a2612039c3c700e626144ba8971015b26fc4e6897c803716ac0e485a92a9a1c8c1d483ab071a1bf436d82691c0616ac0e48ed30b521e143e98d212a9a0e3437e82511dae1edc286844d0e46099436d8faf05da0b3c07c8119108a20dc0568e0900363872701ce0501ba380a176c6cd0a3e4c720ecc5ab0b521e14a70880b01721834220871f1d264e6c0ec833905da0f1c90a83eb0dea4cf2176d4e110161e1405c860d1d264e6c0ec85a908821c7c3f38f0d29b612b417692e325493c3605c860d29c23a4c9cd81d910161f9c7bb82ed85da43da0ecc80b03b2536c74441d9874a110438f87e71eee3c340ec9188a9e309a436d52158fa60bfc11995a5242a0212749c5ab0172183422081c90dea3a4aa70d7950f564e6c4ec8806a9a31bf414054cb829e056c7c053079f423dd43928f98a5471c9485d4faf8dfa091413f4f89862a0c3c8474ebf9f223db41858f809d270fac9834e8186720c02737ce931cde06449514e6f9d02063c7374a5394a63afc7374a538352068c7c4490983463f4205cc0b92246242494349339d923f840d18f98921302e42ec87232a0a294ca6589330c0e18b42d385a312124e6c7d794d1139d3ebe1e08faf1c5553461d292cd1e633cc45c084b917253cc63ba8f3123cf12e4c584f3196ea2d145ad8b7716261e6c1608ecd89fa2982484c723078e0f0c405880d2a720bd4744890901962a4401595710cf539fea408ddb2db938b60b6934a9c1716948cb4a538b4a24ce05c9505232d0bd67ee8adb031e4b349f787251f4102e673f8f3102da02e417a85b10c0e18b4aaa8129004e479ca6842f585ea18b43038f312aaa02e41d591f51c55201e9a28fb51eae069480742f59e6239fc0b685b923724b5c9a591e12aaa149c05c872329961f9c1d597950ed2201c3068a5325a238ac89b8273071a0bf4b2840b99e6205b43918e7f29961f9c17a86170c0e18b405c84350b6e52f429494e0817355540b68e0b0b6e10b449998d50171382eaaa8527297224ce7ee8adb1c1624cc90f885503863b341d48e2c9267393c7238932a9d714a486954e19016434a17acf311cfe0bd2727ce3b1c9e1c9472542f58b6214a497f816d0fce434c4ec880b078a0bd41a15345a68a3f640cc8f42a68b064c9a254df80de01ac2dc4f259e4a3c1a798d0370c0e3cc49cd91f51e620ee4a68c3ab1c553cc679894cfa5a24a1a798d2d11e613b367668fdca99710c431594c994aa16e2a5ed1fb12120f12792cf2b0e4a3c9279cc1911d853cc673f91970c2e181c316862b0b463cc41d4939b1dae3ce4a5cd46b1d113ce69cd850d0e46382c74480c915223ce456d8fdd031e070c42a88412b063b72798c72323f60f144848adb1fba064c0c88ecd02863b0a766cadb1e623b340c9872521653ebe11a8da89d2348c49434e7fa5a23eba735ce911cfe06440c78e6aa2433c1c28d90769d134e747448ef49f5f44849434f4f886213d27a2c23326a93bd674281971e853a260c8818f1ce9398e77a8e890322063c7314e899d12068c7a2407581ce01d2749cf4f1d26068c7d753efa7de3f0a75fc1a51d7d44e634e8084a243169481bd2d1232d3f7689c8ff894a7294c1b44fd7895a40dc4ea4f8f94d63c527a8c0fb22413d0638f87e7285a44dc06286cb0056615cad690469d9b3d047eb818f1f1d39ce7a88ecd1ce53cee7ee819b1e7502de04980b6888b1114b034a79a1ee29e497954ab85fe0c0c326945ea93f4bfc9d14a79aa9e29e28ffcae323fe0f52a4ac24d0065465e3ad9899176940668cb896c9f673c7c1814f559eaa40640d38fb2995732ac2618cb2a0433adc16d82d72041523e0b6947e9cdb011c7364ecd83363b32964c0832591522e037806b0b6d522603e80790b6d514621a86ad259301fc2db4f3d9f3a3cf47e0d2c90336063c7e0542fb0e211b298ed31d08d54e8e0b98342a5ff020ca5c5037a06e3c52869d0d313a9474e37b96baa1a70bbc78a5087a36663da841c2371b51419e59b8bc706de2d92832cbd916d60dbc59e50478e3e5144beb4f41832606647a0503f88825a4a817c0930cad20b60ad882ca0531e3c2938feb0cb5408e13182750db53fae0b68107291227527e3d5ef01693ef636593a29eff1b1cbc94f718ef224acc484ed79dae3dc2676c7e702ce537a639c72318e633b425e8b7084f3109c204426584ca09e27bbc51f08d53c560b693109e1b1bf42374f058f1e532a75bd02320ca0b647824ea99d521c9475b4ee983a62772773cf7721060c548234eb79d6e3dfc0d18fc69d53419c7de81ab1d510f560198adf07a935462e385d31aa13b967f58ee51dce0b547744ef79dee3c3478a82d9205d3f960ab94c49def3c3416b82d51ded3efe3be983e9e1b40a478682db210d3e5e21a91d29c534bfc21a942e9c1738a47054e6d809639b2702c0cd1f2e38127bcc55523c244f27b8d0d31daa05447734f319e62064c0c78f709e633efc0cc8f309edf0844106903e9c5b3de40a7815b1ede1c947bf4e2981ba38a2705ce2901c203647164039806e) (ReplayFast.packedGroup 6 0x354a5e6c1712b423bd42db46818c72133496f464f80321c8c012823b80364d7c1764039806e00d47084019a736006c012935f0fce1c8c00c92032b461c7c3b48bf504760ebc1d5912706063514b1b80e72c320314365802b0052615cad6920b208e12a430b8f550dee3bf415c96572c9e08442868038823b1a0c3408bcc807300e408e8f7901ae0654726411d9dca142c594403980723b5c6cc811d108a210444b88550386404a11dc01b26be009400c8bf52b46480c3ae871f0fce1c8c6768d4709b2351489b80c5265200ac11d96ff1c524a1a11dc029041e10c42d398f72b2e191432786f704760ea47aa8a45160e19fc5814d4580364d7c012801917ea568c1d28f3c99db006c9af802500322fd4391863918e747847a04bf58e3e5684a1680e5018a00ac22497bc80332fd439180191fee006c8fa863918e52fd600d801926be05c43918ff723ea09e40128bf50b6e10b46764bf5803600641d9881510261d9c363935f0eba03c43918ff723ea09e40128a4329521c8c521920b105e48dc32a822f1326078200cc01b004a1c8c00c85b129122fd4bf397350c712fd600d80250032522406485b10c2e1c8c9af94512592522c13c81712b4202142168d4485e713bc31c401980364d7c012872300320bcc4b78ef10192294e1d282f5830e3a22179c01900360bcc1d282f525be3cf24edce731d2d1fe67ab901b03623a6217ac2f5262a3b4a179c019003600949af8723102620541e183c50eba1d9c3638173148616e431c84ef00f65fa417996b28033006c9af8279004a1c8c0b895a1286e27642d180191f2e529c3fc83ad295609ec5228af930ba48dc2fe8ef717e91fe6391935f25a219f44098815077e1da43b386c70da64ba413f838d15a615d414f8eb120fe06d483a4019838e50dc00c83a50762061c2868e908033393c286935f102620543ae86c70fe2273c3fc92892cf6061c042820f0aea08447278ea91e4a3fd441780192bf61c947ba47f995b61fe452989db1e613fde21897fc9f3b18e42d197fc9eab3e747aa4d47886253226a2cf251c9e20bc72392370002351c6a2867f21893f9606c80db20f53ab6afd8fe51f011fe63fc88129d5303647564e919c9e4cec06c8ff51e4a2b6c07e8009105e3aa41108fe49c174264392909299db391c417923716e11fe640a87692835009601283390ff120be7cc90d103623b223fcc01b25da382c3d580250f221f4c41782ff0c9a0a2436387f9250d20be3d5801b27b64bb4012879119da382c9af9205071e1c8c748906905124b4419c882f07560e143e98ff70cfa0c140c382bb0ffe2b4c7bb829f162e5ec45925135971a2d1a85fc6df0dc22e027eec21d042e407a704ce0920b5009600d9205004a4f6c8fa83a51c161c8c9768e91217e41a479ec1871f5d00967058723003648149768e91051210b48349135078e05cc2d987cf27b60e9485f87ab0fce009427180f71fba4c5479e4025885a05cc012513580364bb4748828927b60ea41d292d125da1b4c36387ab071a09fc7fbc64d12093dce7b98ff6a17f1eac3f38167028a043408589dca0d31b4436390bf222a41a4a1750bf8c6252b27b9d3812dca3dca810c155029e3b727ebc41b082a42f27e0c15502b63c427d7ce251c4e3de67a1819b1fcd3a46705801b25da1b1c7484e0b8036382c97686d10d8e47727bbcfc12ddd382e00d92ed0d8e48c47054f0d8b6e593c77a4eb7886211aa749ca6b030d37ee8bc90068037006ca6d8e92815b02b475b47c9a23e1b6a1e7cf1f060d006e3e4801b0e4637ec7498f77059e47ec167964508d63c341e7835d0c9244d27bbc01b1d2659146fd94ad0fce1f24a60846b085a4b941f09489228e4bc2786c2cf0f621c6c3f3846b0dea1924a464ef5885a11aa749c7c90036061c77a95611d253c0e945901c9bf737ec0c3801a9deb18b44ec4dfb9bf618b41d286070036558498a8aac9de347ec21a920b29793ba67188455202937ee9c791968f93006c0c3801b1bf6024c3d587e70f921f34b614ed39fba4a2ca078725172d1f2600d8dfb01261eac3f38ed30f925b0a769c01b1bf63b4c3d5960d0fa53b4e04987ab0fce52440c2811113b93a4e1d28aac9bf737ec3158e930d8e48c4a5685a5250d3a4e00d9405030d398e06880d71c0d38261878f949c0b3b140cb8f929c070b2c0194dfb80361eac95c9794890f0e742434c7398e62e5e9bb9014953f33dc0608c5a8a1740047ab830f1fe511162938dfa85db4b94167c43528a21ab411990f6804b57043e6833f13ca5664012850b1dd2576a05cc725217d006e9cd801b0c5a02e430394b881734e6c00d80b90c56181c316844501963a22134d821172d099637e94f083b305340ab8f808037006c8fc40ada0423c0c16a8ef080e704ec448401b8172183438f87e729c2202c00d94df00e605b4c4f85270a524b5c7eb94db08d501ce00d94df23c202e430684410e3e1f9c391807308623de42dc816703b228cc232945f015a141408941d9803602e43068073092e10c42dc816713b214342268ed3273a3bd40c798cf1c3901ce039801b01721834220871f25fe536c25691e12486276474440738172183422083eb2e65006ea70880b017218343f3872300364bd4268807308ca40a2056d4b32b024d9c12283d480e7149c37a931c803716ac3c294e11016)))) (q (q (ReplayFast.packedGroup 6 0x1c8c21884f508ca110424a82650fca57aa778c7e50f16555a772c10928650b3e1678d2123413b5e76b8bc90bf22ed276bc5e10bda2efa769c52721a61ed4167476d8eda2752003c0db000d393e2088e4e9d1b3df4746476d8ec61db228ed3930a393ab60aa8f0e9c4f05dc7134353872a0d4a2c6c4130b193aa62fb93f28a1f0e4c28748d78dc6235a74bc7a52d6d2a0e2fb8a829d230534a6b42f381d60bca73fc6072e0939ce0a6929a9cdb05a4c5148b382aa22ca50dc42b1435110e221978a911b1d9c44644ef8d4e13ba735c707276d0a9602482a48e271bbc84246c58e261b12240c70b090100f606d803c9c9f036c910498181c22602197c21d065d38be3da90889c5341d47e181ad20fd38966eb8dd5032a37f270fc357078938567f98f6d032e3a9a1a6c39b0699384696885952bd5352695190b298e731cc0c34265ab0209921a6cd490699381632791969b334b44640c98f232d2fd65fa8c8129ce320a6b7c6c90daa11c26b0cb0715ea05fc5794d4f81e613ca6a3c7a316512bae7948aeb212d344e23591969a130e24af54ced81d261c2639c7e927e131266b78c490bda2e52624c5dd0bd22efa05cd0c5017241da5facbf50b8617446494bf5991a172c64a4bcd8f0a1f4a575c2d92079294e06d98cc84cb099405949dba1a2436483f476d8eda434a4e0d589079663da343c41f0d0d14ce029803315be0f2c299498f8f1e53a24bbc9c112ee05fc4bf482f9ac234246894815a31a4644c85480fab4e53f404847db969a05fc5b1464fa1a61b2436a84688a3b4afc10782c7060113be0f7898e847753bc3964039805207543594025a21e4d9c1b2401b9c3e38540d38e2e8033009400c801b2b460e940c380392aaa02de05b8f79031e06547cf40b79f6a3d5c0d3901a8073009400d920526be2fd2012c01b003205b405b80250b625f9c05b801902da00942db842d2c9e522401c801b09de0bcc1d9823a89df006c01c80b7004a2f341dc82ed250d08eeb6d8814804b08ec391801b26be02dc01c802509de4b947ce44ef8032149c391801b26be02dc01c80251892517211dc0190a4e02dc01c872300364d7c01283b3102a1b1c9804039816e006c00c816d007216c4bf380b7003205b401c872300364d7ca2884ef047616dc21693e5025d13be11d80b7003205b401c8f0c85e72baca66423b803200e411d42eda1fa1fdc3ae880e847705b49ff92bc807300e405b8723047500e600d8019016e0bcc176803902da1c8c05a80bb004e049c1c5882f08621472176c2f3003214a429380b700364d7c0b687233146168c17691d328791306049912e85e702dc00d935f0e460bb400d80190a52149c05b935f02da1c8c26084312b4213bc179807b26be1c8c8e986590c9e5f3c443464fa3a6196417e88868983006c00c8527016e4d7c13c864f0c72478406484c08c9f006ca1b80190a4e4d7c13c84c19c8e11fc5b842f3886a52ec4b782f2859f10d4b5d40b780364bb436387ab00321f9c8148a9880830ce41e34019a7360062012c4352415006600c864f01da010400d935f098202dc01287db2405009600d935f016e113400c864f008209e48fa82cf08c6276c076802493b74e0c7138e251cd63cec43f9456859f010439184c100364d7c05b82cf0c724b942d840b78982006432780ed0082006c3f38723016e1c7c4ed40b781da006c9af872323ea3fdc31c85b1297602dc7d749db93b6262431c49dba6be351c63940b7812602dc8218f049103067c0cd8e74905f18e48cb464f8982006400d888113b6480c41789db00361c7c440843100321304020803926be536c32749db910210c400d80190982010401c935f0e4609e4a3584ef30e239b47b982cf08c6185c4ed87f91c0a3f5c111803b0ff203748108d529103006c00c84c100824d7c39186392976536c76947db8fb620be23184cd31ee16c23edc6391b32353a012c187004a5802327c7db0169130600d9205003251ac9ed8a530083010400d83b3102a1b4436393db2b4200640b889d9098211a421685b70766205436892f289830ee41d9937502e239fc2d192868083006c26083b1102a1b44363881319da568400c817113b2010423483eb110101061db83b126ea20540b8804129024a1cb1885a304621262260c01900361304b018025030d13063918ced00364d7c26082cf2b42276430b8bf50c9d130600d935f19da2fd413c95a10032536c075872328e6384421a94510d5a14341088933267648dc0708b71098220ba708c01901d651cc00d8ced13b2185c9af8bf52b42193e0b8864e99db384400d92ed0da21b1c3918019240a33b49ed83ad01d605c40e485ad08d238a432696310d4e6202714c01b27b61eac1d889049c23006400d87ab25a24f6c1d880eb02e20724bf09286905f39b490e8ead2bf603f47a1447fa46e11fcc2e464f803251ac00d935f04f23c94417864f0a1a146c2db842d218a1c9483b464f9e4a20bc56d80fd2676193c39282212131193e01b8e6d1fea0764417864f098a53126ccd0870b6135160f4865a99db10c431894b48d032e145c985cb1711193e91b96cf023b03540708eb080734784077863880334e6c00c4025874a0df49c5401980360064012864f0b622f34340935f0c72133413c8e6d2fce052cbf686170e460b3c01c89db30621fe408e82251cc6) (q (ReplayFast.packedGroup 6 0xfcc24043518fc60d42695c67d188111a669a8d2a817719fc6a14097817602cc897845f0dde025c2344f8fa7460f026b7c7e91f1d24fe1cc8d6f127d434e87990d28bdf17bc6b5508d81da09b4c40506fa0aa4afc8185041a11a41047c640c38ede41ba022c045018541061879056851f0a3c1489040a4631b2c368873a8d9f1b3c36a84aea44361646134f538562337a6a4cd4920e90f4ead691b307a53d267d481a71e911f2e7a987cb20193cb67a58fab03663cb290ec8b31db23baa90dc03726f629d28eec217044241128c8ce63019e3a628b8c2b12f713b4e21495791a4132067698c80a0df3a8c1b440a3849a028a6c4c23103e9093e040807909e5027e04f824e990332046c44833a0de3aec0d28e708d47036411088328d431a8c3508084946728cc80d435ba9aa0d6c12681130065279e4f38fe6a1fb1cdc398961893cf279c83f506f83523aea4f3ce4d1e52429c82990969067095c41989e6a0a729d4a1389e69fab038411091709ea71f2c87e4ebb9d823f540d18f8c932f265c01595d0951741bc75d828d20a51aee54581930d752a2e7ea819d1d051f2e5458f591e7e068479b47c58f961f143b84f4b834e06b47a54d459f6a3a640d4900e91b71cc446d4a8b8326063c7c648058f0e13aa2dfd0b903323e7a143cedb1cb1017e8918ad51a8a183c8c891dd17922ea45e38bb50aea1c445a7839f0f4220144a985cd16f213f4af58e33131e55547d7813b00be536c79f8f531c36372c2df815d15160a1a8eecd450c1e465c8ee87912d0657ac90c8103242a02642da87f8a42b2b7c9c28032a3bb465c6a2860f23225a0caf592152432040c02a8ae3030a02648ee8c1d1d19477637e91dca4330fac29652158d86024c6a296832bd6465c307852d07be00cc08494db0ff1307660e8bc6a407091c8f951b5874246d26a2cad5030e183c8c88d45187a3f3a6a2d19120ce337caf58d3fa1f2465a675c6f71a89337e5e3960b16012b265648d3f074233aa61ac2e3111322243f74c1d966e0dcc5804bf997f230d41b98c1c97f3337c659837117f130d661a836d1a79474e28d8f26a323183c7d346f987121fdc37c9068a28f03d48a35189844a5282897c0ef225e594a7bdc15b029e3dea8bcc17f161d451e4c49023225f4d9ca4c50fd9f6206947a948db8e6e0ac446d50d98ece14aa869c399244543165b68b3f06da2c22858cb6917aa0dc4582500b87420e6c5a14feda0163fb2823d1a3208d4226c608baea08f2c441d19046a0871e843d18b4a95831b7c3718b0894332f7450c8b0a946b28d45608c3a9fef2cec5ea836f16d13416077947298a334143fe4ac19fee22041b78ac0982330641b98cb497e717448218bf313d63042560cac118a140ce1ce8ac0a01340cc31186252011421e047808d122d402e30c861b201528d65618a35195142160af927ea0d32fdca5b5047873a2d62821c37106e632ba819d0b10c4e402a814c3711ac140861b8837316553dce5b68f7317b13fde90d83a318e113c638184f10b813fb6806862521691396878881f18950cee19e833a89bf139426f808483a3074411793e29faf0914019442f885e405c31190149f4f3e9c7eb42fb83ce0bea46dc0ef11b53f5e80d862521a93e9e30c861b202d3c6678c908d05b240ca79dcf3b17b53e7636586d10e813bd638c84cf1dea4a127becf7d17a511ce327847329193df65b4921916a53de605791fe9ee7605c5ee4f55969e05fc5b24f419cb60a347804f3b9e762e9279ec11327ea52541b44f3b96de15ec5ac4f339f2a3e8432f8f6c9e6352fcb7981091fd939ee7998e7b032e3e9a788ce75051a3db2787c16d085a149c2dd4f0d886a10c43a14eb7885a3ada782c7970ef259b419193b29def1de43bb8cca9c0b1bbc7024ef5ac3212b2778d1ef2c213b4e2e898349d1f1f7c3cf932b23d13816239874086770cec0424d9981822a4a6c0cb5f162e44fc57d4d6fa1e625a2640c5c71b010996968826480eb013403a4c73861a3c42132d19704ca57ac2cb859318e6420c9724c7384ca0eac1dc8c730ab22ab2639c26507560ee450e4a33832642e24b3c1ab1d1d22061c9839f12cd1f96947828b051e3a9a364c6c90fca06940d48e748fcb3a140d78f428d933b0c7c881a31fb1193e36486d508d911965ca8b9116ba05fc5a342cf9baa063c6e742658e46384477a8265314e10d496881710b76193c77a8e1104ca10d496881710b76140464042659dea3844391826518e659640b9888084cb384477a8265059e11942cb8d6f0fca157c9348ef1232e4bd4a35847f171662cc5c947e584ca02da327d1970a52149c32787650dea3b4a232d65902ce02da167cd6f1dea10d4708872301de28cca5a927508ca0b3c3f24881a6fe0f12167c4350b2e1e3c16747e59c223bd46b7965902e61f941e242658e463bd421a8d6f04ca155c8fc92d11102149c2948e04910336648fc42658ab203bca5a927508ca3bdc220849504ca375c6e781971b911fe644087f898e714049bf8c73078a1ed4a534c738f1e31ca6ccc54f190135be8fc85011ade4f1c6cc4d6f9ade47e42cb85011b323c1405b4d6fa5a2153c2ab91f91ade3662782d8292285220644097509def125c6764ef5a5a23bd48fc4d6f8a4e53ac6b791969deb4b948cb47e58e4661cc9bf84310b76059c0b88d55016e) (ReplayFast.packedGroup 6 0x55b61918b48a42f2d1c90b8b5c9ae704ec7994c7999f235cc0fe8c78aabf5fa470f555baed62472aabd3290ff112063d28480aa830ac4c3d48d187462342a95c0272641390e5d98ba516b22e547218bd0aa4b0424959932125f9548e1d783b506c1387e70f83c6a58f1fa4963551b8bee3f9aa88c335066e41428bbcb1116325ea45874f719ee22e82030c39d06460182721ce4322ee202263acc6318f2314c2bd8c74aa1b0384b68550383fa3852a80c6df0dca2df2a7ed823177553de5a2817f16fd53c62fc8bb6a9df1e5c3d18b54895b1c6436686d909591cee579813b15f91cd636686d30e7512b639a84aca9d736c42f98da0860b193418254e986f629b2471c1fd1d2d1d663ac88e2a9cf0b0424354e18dce1b9457b5021a0422bd41b78af0a9bf2d841b78b32a9af16d45565341824a05d2806c3a118b105ae0b593410f89328665081fd19a90a1e14396ec9f633eac5d985f3177d3eae2fc85ff174d3dc65a4817f16bd3d663fd90469e9718fc33f8f709e9347d47444f2d9e9206540cd8f349d2b1f2c7a58f2d1eb23cda67dccfb19820c8c6bc4e778f2e60324b3c1a11e591aee4b386bb035a06840da8e768d77259c35d8fb103523a524b3d00d29ae259c7d554d7832a067c73e500d8d7640328d2d1a516dd49fe3b1927e9a8b0e3c6a24699a2c61a62775c4cd1dd513c62f884f090331bf440c4d838e22360a910d221095520ce0bb883295472a9455154c9afa229329d9c62f27654ad605892b483b30c840ec4f4b832a3d2a9acc2c126b1480e1be92029ef705747bd4ef78eea3bda53cd2f514f14fa620b93e88ceb08ac33a54bd8a6e5a7a77fc79d1dfd449601a912486271ea418949ef8fd227ba427c153109d238e3d288e29557035455550e18dea4382531c39314c528be3738a2e9c8717f47214dff8f0a37fa7aacf55178952ee228957aa973135ca5bc6150c6d52ae26b8614831303d42188188a92b2d9c5818371179d23ae11088eaa9231e94c56548b8ace051a91dc515247552261198300a9035bac3ea545d804201ac0945457830e51c48af54518842592a2b9c4350ae50956722903504aa41d2613cf9d184d1cd638c84972c321d02397c72f0e69413e966841d2ed10c3675f830d209d511e0a8815b1ead50f638b91e2a85f0adc36986cd15d21a8439d842b2f1d50b60138148a4cb2b7c29751dda3ba4992a13ceb928370a348264d459a8a06740c98e84a7ff3b740cb8e5a9e8f03c415c4e8ba342183a73dc7190db6122c3a04e659cf6399474581a31e8d39960c8818f1cc902860508184a7e714b4af542ad8052007c013824905594fc682c8f891f214f96852862321454f8e040808306854ede3b1856a9aab3554c5253b3892a353a9d5c02903e94e761328018a36703c4c504ef5a9ee11048d98ef4a71f02044434d2b8eba34aa9c2cadf26e94ad637e84d125694e0e07597c2a7031bdc89b40398072081a9bdd0e30ae14b9e3cb95010f8138462cd8e10a323086444b41d983b24b9a01dc03700763c82827c31520993b9e123936686170c2c7738f83061e413a731ce63232238c29bbc5010ab64eac2b7537587d61e3c298533b849e049a62acc590b86315214bc711052d0a463f29075208a0a4475852579f12416213fc4e1217a09fa34cc699040d42f636692569c0b1c64b2187408c3b187483e427f8e861bc4702864d04fd1a6634c820e9ecb104c20c90bc86173b9c186830b1ec94cc62ab8f14a5bb0f2420792dd07ed48762ad9386942b03bc50a51c18ae2156c3b78e189ffb14042b94ed591663b527dbc509059a044a775c46b2db6203c233455b8eba1d842b845518ab6154276cccb119b13b5676c921d02a63b52769ced30ce225ba756cead1f6e3baa096d1c102593bae7fe815702b63baa995c69b2da944e62d0859f01091a6e34d9138a04f12f46004f0b80da01ac1a14ef3a04e3bcc16a8f0a8073073c01c531d846607d2980c66b0e4146f628091bd2e7d4bc620e8562827f16448df412da57a04b4a23813e854b034c15252e982d24c42969c2330f931bd43e4528f8f4a63ba658ccc7196215ec6504d8387323bc46c14ccd84f24a3a534c77914d123de3ef8711047a23da654cccd0af632a2964c6172bd540fe1f590f704ee40fa95cc617232d1f5e3c186a52661194e3c186a50ca610b43eb44f189fa13c2952d2a50bea17c46ae52a59aca17ec6c652a38052009c496812ca46f19fc91b529b8c7e1c34463528fa402102a8f1c6eb0e81460e37391e288df1384377846e9d1f58ac3ec48198f0a169487b83eb10310ef615783bc983f1b8c14f823d04bd2ffe60f817f17fd1a7631f8e8e87f71c741fd869b2e5108163d6869d040a5612695c7670a61339e695918290cb1dd43de4829870a376c02047bfa1ee0b7c0f48a0c8ccb329c0bf8ce688ef1e5cbb643f1853a5ee2121c0190c6d07fe31f87dd0dbe1dd433f8799307e350c4a58949120e244447d971f0cca1c9c3df87bd042a0fc425f847702be20a448b856310ca0904121857b03fd3dc615f8f70a19f07cc8674a0d8dfa283247fc8ff2dc1205e15e8816a46f5eac47f88d6925b1bd491b4641a6c23a8c53544ff8c8213fc496528b91fe1c9a18dd70703ee0c6a93fc7690fa949d62e68bb4a4d3140c9c2523787d61e3cb584d35a14a3e1c29f90a68903))) (q (ReplayFast.packedGroup 6 0x128c6d492cd2ed2413c4c88f69042218a45378d5280ef2d9c32480f500ed09168fa866d0c9105d69058b670c0a181c14191f5081205d41228019015509161228b66808b202c40683a500e22d9c89383b3075e011424d86050c0e18f400c824489370ecc1d283af0256283c0389127101a202c02287e70936238c37b89ec91c72d9c32489f5028e16d40a48081005e482caf0845f88be435a324ce150a162e5c0fe862718d5126e5b387e71a9647d4324849b1c2919268fa8b670dee3cc4957849b83fa11b663585c718d1117e95792a90cbe07f484887bb18dd01161578b670fce57dcb138077278e27d47568283227a01146a5824f08be0502022c9f521ae051c2da8a55049e4abc954939508ea086432f81fd0842408c76380451c910a0e3f3860508be052203bcb6700ee1814303862b2c9a02ac0ba424598da349469788e31b5505d65b38c6f1a62349c0fe80c11d4102aec188f030f76435a03bd13d30623854781865f1c1101c61d983a507560ebc9af871b0f6227a403888f32e0e5f2c016927302e901c61d983a507560ebc50780ab0f621c6c9af89e900ee2fdc77e962b048a1ec438d935f0fd619eca458e8900e24b5c6fd98311c2a142c5cb8bf9061e18a47cd4071ade618140384245848a5f2a03bc6f700ed0916016814102eb52fc7444077855e08dc1d983a507560ebc50780ab0f621c6c9af89e90fd628541228ed315b205d403b87b126be1f9c141927308bf5f7ca6e42838fd60a0c31e85a7250d0a0e6fd98311c2a2e5c1878f5f05aa282a03bc4290fce5f94325914d09365234302856700ee39ba0bac237055e2b6421487b10e364d7c09583af07661f9c22f82832fca07a48a88ae30ace1554a43817485070eac11b82af15b21ec49af812b075e0e941d987e72dfa0a0c23686490796395408394dd02ea2da42aa801888bf1f9c811826d22a243dc30295ea848b1ec438d96670cf64afc1d5824505061f9c15783a52dbe091422f97df19d5285638d87e7086628b4b3381e9048a28541414a2d855e1c6c9af87e7091e44f4bfe860522a24d3c81197e52e8d02ae3d8871b26be27a43f38791145619ec51e82ff14620c049e382c701561bdc51640ab947a0c0416382ff278e1f9c3d88a3114565c1c38d867b046e1e44168935f13d20174b158a2d0c8a37ecc188e15061e39d47af8f931c3a293c12c8089015528b632d83cb145928f651597070f621c6c9af89e903d6191c77687910f621f9c1788107278e5a3c516d06d1d1128ae1148a2c91ff23fcbd54a0fa5a20e945b64a0b995632d24fbc13b254d27a68fa80e7018a128c014954693af15f4bb44841831e3eea3c5cff11d3a065c7b1412b874a0ecc027804d00a2616c0958b6713d2540c51e412b875e0eac1d9838f19b625f4c2d829d02561e2c1b78371161e275c158884093af0144026804f2a06275a420c06900a20134027806d00de0ae4905858b2a0628aa3c5c06900da2abc4208a0f141615ec3c589f6955f01a40368add15c215ec557878b8f161fcca0c82b89083090416087a703fa1c34931887310e248b4878831f24460144026884082570b04c2d8051009a4b440958ae1141e1e9c0fe870d0482498c4398871245a43c418f9223108349dc0d18e8682572c3c1b787ab0f6e0b040268241252a1e9cc4481fd0e1a498c4398871245a45fc878831f0cce488c0a8867d044a0ccc3e98bcd11261e44420812b2e36063c8635295b0b626b266dc04f07660eac0268dfa985f4a449938ae8982b15e44324a47985e291c1b9836f182930be69c8c2f06da336a28dc0fb0a3604628c1c7dd230521b61be968484b71b9c618886d04b5498e1e083c7071e498a2a1c04f252914e62a185391f3514ee864853b1f294b6e24288cf30094ac600c93d0a4231ebc70887d481771c0405d51c382fa13ec2fc8d4c9d3f03041ce8e9ea2f350dc31e51778eea1e5cbb349418742598c4a050c5874a3644a904fd7873e1e8cbba4f4b8bda0e6c1b7990f13d6250c4a990ee964f4dbc95880ca96471ebc3c285010ee11e263c492da963b414457487408b932dfc2e48bba963305fc5944b178b8a2e9a3d2c2410f4a07f49084b158cfa45c2589c7991e952c4658d877f23852c3e3bf952d16392c367f181911d951dfe58d8b0d163217cc588817d09fa547c3bf9177161e2c5c2e687a92f4a2c4c2e092f7087e2c52586cb11163605f42ba8187161a2c9c3d992d50c0a546c58a4b0d96222c6c9618b112a3e0dbc58693d722f22c8a776c7ff060524e615889392c62614a51dc2f7025200bc51d4a2da57e28b2770c77d21ea0dcca154c318dce1fba616cc2d003230c276fcbb917ae4b0c5b44e779cee2ecc3cd8bda9cb31b0c1b34b2586e22c92477c44108de1104377871923b6498447780ed2bfa169c0e2981a9cab09247eb4e53a0424312230c4611dda39540d58ede88c3118472c81911dc111860cf81951ca5116e230845b0db553ae2cc859d15d128ce5198fe6a9cf58dc1e352c5aaae02da806d00d29d54946b908b9e9b5734dc6c68d651b56539c648500d8bf217fc6c64e95a01646924b3d0b9201e066c7c847cb8f96259c74a4d0f9a1e36cc2bd8d389ad30e8c8064507a4a210946b492c50a0d31d6382870718e953de2f985f71ab150863ce94209d1f3a3c1e34c0da9ee2d6a5ffcbff1819) (q (ReplayFast.packedGroup 6 0x49f45f38beb087e1ea427e87752fd507e67e885b51bf505d69a68fd11bf61b7479840ab8b8e02ac58740bf830e3f42055c04502fa01c416083b3053a0e3c12092231146228443a8911245a23ec9d880ab0dbe1c1cb09972722fa1ca439680bf03ee07e40fe867d083e5c1c4d58175178a063463c41758eea3bfc2e696ce81570e3c0228241053a01c4160817d2446228c43a93b117a61e743ba85cd015635ac6a58d950be63b32055c38f008a090414e8071058205f491188a310ea4ec45c78071075e0eac1d994f30c0e449c0ba930d03fa355a038c2bb234e0aec022812b075e0eac1d283b3053a0e3c038871705620ad40558d8700e647d431085d904be316462b8c5317c205f427e843f047e0dc48b3425f84be301c2368cf484bf09040be825f06e230042048c0484bf2a1c2e585cd19e633bc377981b2db2169c58e40ab9a16316c604817d04820dc4373892f150e228c67b886b04be02942e6974f19e101c65a782bb16a601c4022812b07661f9c14e838f031a47d405580190b3a1ecc30285990b224d7c784849b0f22439c3fc449b8dbe126c3fc94a5255219fc62e9673194902ae1d98b53031a01c415d8045075e0eac1d2838f0c6e203440586050c7a192414e85d90d2e03d48fa87e72ab219cc5fb8efd2c563d6cbbf970706e2302cb2680aa8d2f317c6868d0719f209040be84088ce755647a486f7291919261d9863d096a2d4c0c682bb0dbe01c402283a5053a0e3c3c8878f18ea1cb448f89eb1db2172c64f449b98be343467c8fff1a01102627e845e80e30aec022812b075e0eac1d987ab081201c45a9849b080a4bea24dc29d1a16316c24d836f06e2328c60493d1055e0aac89c801889372a1c2e58cf719fe352c3c280190d1501c63d587eb05620adc15a8c2f00e25abc6bf440982560ebc24d840911fa2d4a24dc6170576011409583af07560ecc1c792331a9647d447e8b53093619242d0859f1bb619cc1b88c070b96300a339cebd200e06447e846499a9647d41d786170576011409583ab07660e3c391849b0b42167ca528ddb0cda37ec5cb8371204d18868fa87eb0c4218dc00c939b0c722d4c27382b123922ba43b4816d0606394c7464621a3ea340c67b8a9f22b5126e14e93d10fb219cc2178c5b19ee23e4651446d86e25d4a22fd3b1087e23c443842bba5a22d5a121c17d0bee10fcc16418d9a96181c1214045874a01145a1409f8ce610ba039c4d70c0e18e2022c3af07560e941d9838f008a4b4404f8073031a3bf415d845f259e47d4234859b080a051c6978c6d183232d4692813b06e6399a234ce8f0c79117e5fb845f23ea19b42368409246611a45f18c172bfe303a234c46d08d2126c1b998b517e630fc438941e89374a7c85190070c42429c4fa8dfa88db31b460c8cb52f82349222fcd4b081234ec2e38d3688131eac0eb42bb813e011496887ab075e0e946a082bb1a96075a15dc04525a20e941c783b3013e063477e8d4118361b8c638823d057634f45fb91f50cda57fc69442bb98e20a7496791f51a520aec31b84058b36006215dc0c10c0a34e40a38d330d8a04ec6e1418d80e6027c02287ab02560ebc1d283b3071e0abc155818d1b724bea141c91f0e55063615582af25a2063489c92330fb2352c3398b5f085e5d720c6c7ab031a075e00c92fa831b31b469793a5120a04ec33e889112522d9a039c0450f5604ac1d783ab07661e449e887d3086a01cc414816d03e60bfa039c045075e1eac9e8809f25a20e9403997e127ae00646a098331a5901ce02283af0f561e443e993d1013e3bf433e83ab074a0ecc14e838f031a0c0c15d892916ce075c00c8c6d00e634ba0ebd2d12466352c0eb92790505075e485882303ae0a0e6388c6b0ba231920ebc1fd03ad06363d593d10fce0634919958a848b4d7c38d8e5e83af1c348769263047a0304607418d80322da204fc045025623f2038cdb91d1e3712022c3af07560e941d987e7008a1c5c158807116ce4d7c3d889e9031a5c1c33d869703ae4534397809f1d123acc0a441d78f621c5c33d935f13d2159c17a418d8f621c5c9af89e90fce5f2c0eb8029005a063474492472fbe1dc203bc68d2e0d01c602282b7074a0ecc03b8d8700e2319c09d8245258a4e6c31b4245874a319c32e83b31016181c1418c631e920fccb79840b1f2901c603b865d224e011438b812b075e0eac1d283b30fce07f40ba860723ea01c203bc3a516d601dc32e9127008a0ac450783af07560e941d9846d03fa1c347f9904d0646091411e926310e645fc93c87bb20be4e6c70a8f6d2c6e2102122cc1317de04eca648f6c80ef011438b812b074a1f9c6a591f5161e01c632e9127076607f49578e150dd63cc2022ca0f075e0eac1d283b3053a01c48938b67008a01dc3d3817503fa31bc636867f0dbe1c0439489210c6e23ec60a41759fe641840ca819f1f76539c7534077853a01dc0ba8d4b048a31b469781fd0bce4182122c0191f4d05d614e807723ea05d42f58ecf01822c3a03bcd3b178a01dc635417598c6349c69280778dbe23fa022c3a500e22d9c89383b3075e01145fb8efd241601dc6a591f502ea27d42b392b308bd05d67a48f0330623854b79865f061e10147ca4077874a0ecc1d78071224e202c0228bf702ea482c77e8b67028e16e42858f7b048a01dcb1b94db2c4e) (ReplayFast.packedGroup 6 0x41ec317859f836241fa236c07f0c2e058c7ba817120fa05a4783816f029603ac758859f20f2508cadf844d08d9167e83e8f070a2e107408e803720d63dd4004859f204a17ac2d0844d28e6508a2f5ce9102360b44838913304ee4eaa2d0c41d20d6211442488c123ae23b426591dd044a370439190810f6e3b4a2cfc0fb292e0b64b5a45499d621b0c78395bf089a03ac7ba811d0392185c316907d0a2e1074555907907bb053407d95fb0232084442292bb116e0f7483b44f9837e2e5c31497588937057c469446d8a2e2aaa234c7070cfe4a2cbd544098e3a468436d891328950c5e0e381c501090ace39c863c850713a415941f9b212019c94341d78dde110438c92852b02408caa541758f56011492640678d3e019a095cc7d073a33f2055c7ab0e2e493402286c0813f2d5c5ee8bb1172626745e7406780ce2a94a9984e1246211bc377964900d601b4037908c80cf54cc270923108de18f42d785ad013e01b48468066813f54cc270863d246211bc37780ed1b7208bcb2440758a2e1622038cea7061e39d2022c071008a04ac1d783ab07661fec1c780730f564b4404f86f324661e149489327185e051c34580751bb6006405592050bb2075c0ba8c2d0b8e30ca0bac37102e9075e1608c391b3e326c6d7850f0f5204ec27e89c281574b4414e860d26be4bb47138e8d0dfe02ac592837103ad02ae61180ab17d1075e05589191aea228c0fe982481570904b818918813f01cc96887ab008a01c4160812b075e0eac1d283b3053a0e3c04f80ab161e09049fe88a3114221d49d881f92bce4b3c0eb85cb1ab253dc3d4813b09fa15220fcc8e10f5607e45cd8d6d1a9648146cb85d931e507e69678d5b03f215e42cd8a771abd07e696787ab0faa1dcc0eb97a91abd02ae1c783b3074a0eac1d7812b008a01c4039809f25a20b040558c9318fe32343bd81d7190a1ea427c81f9003216bc2d68ae9192107e69678c7725a2324c14e93d10fb211a431e8c470cfa0ac425a836f19225ce435887050505075e2cd829281570114120838f07660e941d583af025601c4039809f25a20b0414e80ab1b4e4b3c0fc8d6681570e3c1d983a507560ebc095804500e201cc04f87fb053a02ac0eb8019062e10242d785ad15d2376c6b28c2d06e221ba204c60d2cbe369218bd2cf11fa36920ebc073075e1eac97d40ab853a352c05593d103ae0a4e302863683af358c669836f10dd02ae14e859b0b3e16846b18ddb185621ba04fd2d10f561f9c30b88fd013e02ac0eb85d11902277c663879114564f443e990e70032167c2d0850b1a9619b4841825f8c4e2e5a0ebd2d10f5636bc0eb870704824b443d5829d1a96359c43780c1276217ac25e8877104647dc49384850d6a1cac33e87d30fb21e442cf85a11bb6291a055c61725a22fd204fc61725a20a745fa82c104824ff4451887527620b049fe88a10bc21eac2e385c31ab6352c6be87a90276516c2a44073a5a202ac1c783b3074a0eac1d7804500e201cc587829d1a96097c3d982c104824ff445188a110ea48b49d88d790af6356c1768d6d062e0a4c0fe8d750e364f04122809e85270b0414e825f27fa22849168241114621d49d883171af21e740be831f0526065c0c38fa2862f35e43ce81f7145633ec18b42ed8c0a461a12fc2c11926359c12081f9a7620bb443840738156011403882c103f21c7c12f80731926363c6d9967f08121ea4b7c8919114248b454e846d1b5a0fbc9af94f30bb260446d3446d85824eb454e81f71b5a1ec433d407384be07e438f80ab008a01c416083b30fce0a741c7817d00e611b46458d971b464ff445188750b8a2dd424d801923c2367c15886ef2e9e5604059449b8e3e0e3c7d3842f1016123c2678d9f0e0e5edc8be93a71b3911b60be82c10f5204ec2f984fd1a9a214444588df036e0c6453b846d0c4a2f12236c4fd0be61ee42be8a61192901ce03883b30c0e01cc0c694f30c6e326c6cf8dbb224e4e6c09d85f327bd1026038825f01560114160838f11be0bb687896f92445097e0fc83ab0766097c176950531be10bc86e86f885db54142d8425f8c0e0bb20fcd2d1074a061c1d980ab00e201141d5829d071e5be412f8b0f058209040fc922284bf53247a441f99146228443a922d2762357c6bc8cc10276508205fc5a70b462ba2055c045015602fc1b881f917720e3c1d983a507560ebc0228071015602fc1b7837103f2097c38f8d4b16360a7436f818d0032102466c8ccf19a623fc09d857d0bce4a9c66a90d5202e16d43d889e916191026a648bbb030e2ed44eb8ba684bf0dbc58d8241053a47d45dc825f14562eec36f8b89001215ec383824101824ec475c8e991d4e21c44118325061e43c44938e7512325c5c39693c702f21a0c25f94671cb5097e38386df144e336465e8a2301824ec475c8e991046056c19289272e2e1cb43138fde83f30ac457f40bf87560e941d981f91a9647d48038ebd032202fa0fcc3ab0766401c0ba96371fa2063c7c380e7285a03120bad0072d3207e2055c5c7008a05f43f58071058204ac1d783ab074a0ecc3f3838f01561c5c12f8bc50eea3d4c7e894e702e9097e158804502fa01c416087e307560ecc14e838f1b0e01cc8fa81f906de0dc412f82412446228c450887527622fc46108c2529921ea409d84fd0eea373212fc17d17ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f0c07281a91d6104760088fc3278e3c1c0b181bf000241c40a2890120d6055c53a883f11760504a1d802d0a6e052c2b3855920f241f40258413272207248dc80cd01ca047490d83f92b9247720a5c16300223f0c000907f0356625c7584145877e41d483880111f86058c0008de3028250ec085810d06c605143b88ac513e2157c564861d20fd051683a83472fbd0476758847508fa11ec83f959d0ace6152043c0cf006a494caef4001810e000483e815905e63c1a000c08700023dd46f1835d1ff2056c0aa906b1e0e040408e808706ba3fe40008f7502aa3c1c080814b02890d761c5862d1c5206fc04380011eea531c1ae95552a723c1c0ab906a86bb021c0008f751bc616442af85530ee21e4488b8f0702ae2404835411d8b22157c2a99586810f17ac08e907d00023dd404394a51f85021e0008f75023a41f4043855d20f214dc316907f0c6241ec30b81ab1d6256541ae42f38002158a08ec0011eea04742d041e38866348208ec5eb03c615e40008f75009e185c08e91732102108417985372ae64c8c7e142f3800254e47ba411d80023dd40f181650c2e18bc83d841d023a19cc7e1411d8c5e41ec0008f7503c6145cc2682f30c0604720f1c1e328aa3f0c1c5c38b0bd50476b04811c871700040088f7485e700047ba98ab0a6e058c08486170c5e5674301907b2c1211ec906844d08aa1ad214cc85706520a620f1c5eb20d60bcc71d85170c2e2124476963b2102211442f80011eea058c075838b0866078a1c5c0011eea058c30b884911da41ec20e80750a6e051a179c5170c2e2124476963b108a217c1799081086600047ba808d1ff2058c07981e3a09234841199045204a0b640f142f3909223b442288370af200047ba861720f618f420e845502c601d44fc8537282903fe1128896810f0004a1d8f74802304249be40018bd61a5c83d8001023a3f941ae40018c2e1a5c000852320fa18cc07f8f0707ba004483b907b083a05a47e1840b20f2021c286864905e60e2c71d80350116393c0548eb1106a20ec02680e52456592c46c858d0422132c342910b21010e2e286816901d604bcb88838b30410bce226845505e638ea043c1530262508c043845506b9021e20e858911ce487c906847528d65e1471d80870151102e34b80010a4618cc83d81310816508c25195cf2f0a38ec04395b48817185c34b80010a4641f431980ff1e0e0f74008907720f610740a98fc3106a48ac2c486490a91004683d841d02a604c428a955d0b1200441e4942311ce41e4ae7921f1c763f94ac943dda0f63f0c29b854120f20f7471d808b0a9241dc28a93e887bb150483c81312b9e508a1e8c02b07a23f1a07fc0011f8603fc28b840b20f903fe0008fc3029a03fc34b907b0c2e046442288370a4641f4319841d10f614dc2a090790a9241dc22889f91c7603acae7811d08da0f722a4d56b03463ac2291c0011f86102e316931e80031a5c83d813108162c7c75880010a923c1a211d2d10d0100062118b1f1d62102c00090770d2e41ec30b966b290a148c83e86330d8638ec22a8aab20f24d3c2b2862088471a5c83d8b1f023a3ac4205800120ee011c30b84750b3e3c1ca42907d0d864a240a9841d1c7600d422a8aab2d9e41e41088423062d167e34b907b163e3ac420581310a93053407d85031c7611b42a4859e88172c7c286966b1e0e145c83e862d0df241fa000c3d7081644842058f0701f6053434b907b0262185c38086c529b6000471d46c582621a5c83d840b1e0e053407d87010d8a105c30b811d0e551c0623a96091d6211f483f85031c7611b42a44503a8f2577a205c69720f61b141eb861702d259ac08196c90a1a1e44380907f0c5a585483e9347030e140c8ef8eb1023a2aac83c872f08ea102ca9d86148e5f105c395c4c7219a2352380ca290df306c475846c5889a114c35ad5bf1c751ac623195be8d2f18bc83f81b1034e3ac458f8fc28c9314342b1808d1ff259ac7e18131034e508c83f860331365e12310ce932d9117ae0468ff88ac74f1c7ba421fa5a2363a104c48f269d031e3c79386811f3584585408d837e031c9f7940f0ac63dd40cd907f2c8a41ec10480990c92011c2f58de11bbe4cfc6a986210386087c71d885510b2115490f88c12ace02a426384cb0dc6023c04697170e0a5aaa10fc21f0432409495f90448c43031c0df94db281d158e01a835da9b638ea104c41d0822105c83e907920ee06762518555269d031e063907f033e06547588fc302124c8404c81bf1c3e060a063c62120fa031c0df86b11f860824314907b2c8a3ac40ce907526424dfc1e342098c4241f434b85370ace41e49e38f07006e0d74209804b0bd6082428b856286bb037c06b80d120f638ec55d8eb084131a5c2b085690d623f0c6f186b520d64774112922f039e4204325877104124b2c1ae864729191ad606393208d63188434b856720f214dc2d0907d08261894ab946978292031e310907d004e04247e181911d62031c24b907b0c521a5c0a3807901891a5e83e841d02023c1c07c85370c065d6c43d40c782123f0c0c88eb102023c1c013862120fa031c03c80e920f618a420e8673828e14dcab9462193ea1882324c0cd01be031c24b907a8c43059c83f819525663f0a2f5c14f02aa3dd42d0d3c71e0d0ab637882ac88db058c7ba8eb108da) (ReplayFast.packedGroup 6 0x42d2028d055061e422a027c151010d01361468000804708f494d401f803e4b444df40219d16184200fc06b00d20134027801f12fa01b400f806f0306008402783a70046471c4cf4023804227143d1801f00a226c4381818300de0e3c401895511f6014c02796410a8626dc2bc85910eea29a43e0945d12ea0c84a74401f80de25f400f80231326269c2e685cb131a4bdc4cd401f804227143d1805113621c0c0c1838f1006255447d87eb00d601a400f804d009e26a40e485d113360b4c4db8a090eea3a2432b82de85a700844d485d1133627ec3074183804227142fc89a680df013402792890d9101b60e487f880a3269c011899323b60142011c04d0046030458840518b9a2632010c06d30b626b43f5806b00d20144010801f009a013c4be8b1103fa01bc1c78045074a060c16981c91c290b4e4c2985b135a07f44d887170fce01a4028804f1b0e1b044cf98530f4a04ec80c8e171ec23cbc35182d280df616c4d6806d136225f458881fd24de58744cf806f22ea264c74b89a680df267c4db806b00a201bc4d485b90afa417a036c971072226dcc2d89ad0cfe01b4391806f0d5a01444be81fd20c50e46391985b135a01a4028806f080a26a44be8b1103fa0e444c294050e3e264c27984bd20b90e46c2d89ad162225f40fe840500d601a40288391139a41644ba804527a207249ce8040880b1b2c4c284050f5601ac034806d00de4f344be8b11139a2ada365d2cf132601342ba80c100451b163e297d88d73043c70181828cb718042fb8db48ca31e5ca938650879b403c7ec8195217108b61168a41113a14041e68e112cb10f3628087610e3a0f3425493e70d96196a1e6c5010ec222741e693630e66196e3f885ce879b1dac3b08a5508821bd4204422d913a468411687b50e3a5c8c35c92ef0b3a345c25483cd0d96290495f87610cb50b4e160988905a64efa35fc5d131bd1ad63c88f1f0ee11a5e37e94348ce71e441248e55020e3eca324c6f52d7518761c2858b26f24c2c19a90e88bd72bfc5a69237176d16865a685cd1689167e38898428b1b4a4c1cb88cb21e2488a2b2c5fd11991216382843b097212122b1c6010e1e030496d455b9146255c3a945498ade156c28091cf268d148e0d681a71f0512c607884db093f1c648f1447d8bce471a23dd0011f92065484b446da01e3ce47ec44618136127a228c0e53141102e7c2818f20090fe61d08b4e87e33ebc9e3846087bb4df4a1d87b329b90f6e9af8d4b23790e2e873855f27350d762ca801885e760dc3f742d38cfa0fc2109c37b058a3a020ccc6bf2a61062e21e84f082971e142d48a430a5a57b4c6296168273058c099d3c702820b2418140ff8c7a18e48ac95c0814b1d7486c408d87b60462011c08d1d72008c75e83b702723a62011c06b011a3ae40298ec700a23a9c0278e750042008c09389751cb60b4c785897d26a60c544d6865f277e2c3a011c06b00de01b40348023310209440468eb900a23a9c0278e7500420b444be83151d860ebc1d880011d3203740a780a51cb6045c4238e89115a4adc0c540a585a201ac037806d00d2008cc408251011a3ae40298ec700a23a9ca2e82f7014a084c74d402381fe3a640468eb900a23a9c0278e7500d60084011806d0266049c72d897502723af416d8e9b03ea448c4df836f130a53fc4be83af062a3b0a09cc08d1d72013c73a83a903323b0a099c0ff011a3ae4027813307522ab2099c08d1d72013c73a8e0700a23a9c75e897d062a3b0c1d7800104ae25b408ec1f304f503fe0468eb900a20eec1d880010fca25c2052c40f08263b142938eca811b0144027807112f9021e10b830f2609000e68a8bbf0bee2e52000c08d1ff204747ba80010006508c7e181a520ea0ec48358151034e41fc0728047075a6284c5294db2c4e41c4783907d1c7641ec7f282d7006e421420e90812436477491781cf2685000e0468ff9023a3dd4001907f0362021a001c08d1ff2000c043cb1f1d61000e0a5850d010e41e40468ff90002000c7838e6d316e38ec83d841108aa577c72788350c4622d483e8fc5290a41da001c08d1ff204747ba81af225a41ac0a89075075a052c2868003010e41e400081150232211405295bf01fe03acc52844d20f641f43118aaa81ff024cc5489ba814b20dc01b808d1ff204747ba81511c760224067923d2b2603fc52290770c9a4202001c08720f202347fc811d1eea000409980fb026e04e478398a1316e0334072907b1d6211ec20881af000644b48ee906b257e48ba043c08d1ff204747ba800114223ac4052800d002603ec7838e6d314262dcb378e3b20f6143404388b920ed02960468ff9023a3dd45088eb1035e41d40298001014a38ec0758e6d2b7e580c04983b1314a4e441d68f07071241ac83e907105ae57ac81789bb0f2641ec3118b36814b02347fc811d1eea284475881af20ea000405283ad05e63c1cc5098b72cde54146898087806a02347fc811d1eea011c0d78001225a41ac0a8907b019e577c41a9241210211540528de30a4e0f2c83e8623010e2de48ee94c1295a12c2179c00105e60d1e28691f885e702347fc811d1eea053400081190a06211483d883701e6109424796332bb90556708939a829700048fc41458cd61284a58411d82c6047483d800125b104760b18001039204741d690750022)) (q (ReplayFast.packedGroup 6 0x578a372d47523a102ae9688bb1007e27945d4403f90b62eb49688bb10dca2ecc5b08979015600fc5d749798dca2ecc42d8bad0e2e4b445d887e716c20daca6f837115fa0a0c39f93fb10e624e40f68316807f1dd45a5839305822c3c179803f0dce2dd49fd8afc815702ac506485b961e27a45d4885b175e1b945d98b6114022e1c5d394f302fa2d2cbdb8baa90b74b445d886df0dca2ecc00c8b61161e4f44599897916951b9696889fb175a1b94844806714111b965d88b750dca27ec5d68b6110b61a7c844485b961e44fc42d8afd0b162cca4fdc70316c2283c96889fb17622bf489d8b4a941f2ccc5b092d117622af45a54a0d96ea17345d34a0b8cfa4b92134d2d104d128265d38ba90b8e2ec2500d41116c21b7c5d38757872e10fc2fb817d305e1d543a4874f0eae5c024fdc9fb175e0e04c6049fb9696433c2c58bab0cfa44c458749f9a6f207cc0c083e30ce753ec36b867293d34b444f449ef873628ba4f4cbb113cb171c5d349e39706275e2e68bbe93a32e949688a80939b17ccb9249c38c06175ca7a49b1926a55624cad2f7105d24d69cd93c7295d22be28282cd0ee121862fc85ed1b491f06bce839b1de117a625e879f0bd253923c6c13b16851e2622692b88eff55549cd8ab527111a762f08fe68be313f42f8869c825b01540964777a1a626c2224c24908921b6a3a2c39b15611cfe8b884332d511bfe764943702864c54966466791f21d0c31e82b7056a1e9a2e4c371047e096a2cec71924f50c6eafd831a873f42f44c697788537241c43a87190f3e1c2411e839f03fa29fc93c829b052a0fbc33e80bd053a280439f431188ea030430a969d1ce108ee039823b0f120c44540860523550c463c4859106225fdc2e483110b3a1664395879700e61ddc3c485910af21d1433e87bd127a24d448390df250e00043cb86c10efe1bfc38a91a908ee0a2c3338b5086230c443c485c90f2e01cc3bb823b0fd216442bc8bb90f1a21843e087bd064219fc5db87b5153253a459a8a69169921865dc87fb126a437c00197a28f1b2ef436f879700e61ddc2bc8603045a2edc33f86510f7a4cdc49e89112dc20a2c3bf43118f1217243cb80730eee15e43c68bd510c2180c1168bcf0cfe19443de9337126e5c241888b5690c301cc2e487970eee1e2411d87e90b2215e45c997ef12aa23ec3e087bd064219fc5e787b5153253a459f8a6916ad1e362e580728f134b8411d45d78c0608b22e4c59b0b92166c0398bbb0b961e245ec423b80e6166c11d8bbb25a2172c5ec45c98b9201ca11dc073047648242bd82ba86db4b445c0423b80e65f74039857b303901ce2c8859b0c2e26644ca8ba104762e943028d870f662e7c96892d507222e8c5a48b0f170a204c9af8b5f00e61f743ba86df048203045ce80012dc64fac2348a9305460a8419385d7097622bc032423b8b3616445d087970af2270c1b68ba30eea1e3457d89cd0f7a1f0433e832110c22e7c38191770cfe2714517836b30262e7459887ff0fd21ed411d49cd926e24d4878881f21be312c23b857516bd21862ce85990e5616441b6886117451e362cd859117420db45d1877513861e5c2ce85990af21f943c68b9f0de249845c2870f2316255447d87bd0cfa21863a184e12af91e363ba87030ca24b9c33e858b2ada2cc21b6c59106da0e2457d436d8f1a2c3c4e1859b0b222e842ce859916620db49708b5e86db1e5c1b694690c022e7c4308b84938b1de43cb9844938716441d08b4890c31cac430422d880208b24dfc6d30d9a26de074913693631c44c04436d86da24fa4d7c2472dd22744361950e92c716943d68963135b1becbf046b98f5e1ae428949ab85820d2a4d4c0450e811ae62808785246605ac502401f803e1ae235ac01f0d6919ce00f86728297007c0a540bf803e02fa3dfc01f0f7d0c5e00f8316934f007c4d7499f803e39524cdc01f2a21264e00f94ea8313007c0c44991803e50ba4c6c01f22dd261600f938492fb007c9324975803e4caa34dc01f0d3525c600f913892db007c8e04819803e2062320c01f0c810d6e00f835a8187007c06146a1803e1a82497c01f2429249e00f8f788677007c19d405f803e017a26fc01f09bd247e00f8f3c879f007c1e743d5803e0f52489c01f23fd241600f914a9203007c8b948ff803e345a47ec01f154523e600f8aa4918b007c46248f1803e27ba471c01f22891bee00f86fa90d3007c43448df803e283246ac01f1565234e00f8a129183007cae543d9803e0f6245cc01f13c522de00f98be916b007c88446ab803e1aaa44fc01f282d225e00f90e08e8b007c3a24877803e23f2439c01f17bd1e4e00f879283c3007c0f043ff803e0ffa389c01f0e2521c600f889e90df007c8284851803e3c7a24cc01f09310a1600f82849083007c77d4829803e3a8a411c01f1c65203600f910a9007007c70c47f1803e38323f2c01f1bb51f1600f8dc48f4f007c6dc4733803e348a397c01f15d91cae00f8ae88e03007c57246f9803e2b8a365c01f15bd1a8e00f91548067007c0194085803e02122a1c01f13c914f677394c08a77075c77a4539a6d6403a202c6110add07fe38281fe87230e9440942d3835e3cfa11dc9d50605060e3d78e112799021e38b86da80df1c0c11d406da1aa14f4865406b8a7214ea034c7972cb9014e8568f8d0a82) (q (ReplayFast.packedGroup 6 0x60fc3bd8d3f1afd13be5d48bb50be613f409b8bc309d60064262831f16ca24dc9e88bc5169e1dd43cd82c114c22c3a275cb0f063e2d9449b813717861b7c5e492d11346337c1b58703098a2d3c7aa94ed0672255c4888bb50b9627e46bf44c5966e24dc09b8bc3063e4b448338fbf1286444c5b28b4f273e0fe661e831f862204dc5e183f9007e2de418f843b23f112063d78501140a29ac02a431f86224b4418f8ab5273655544b595ea863f0fe45c58ba90bfa2d3c3d4813b06222ed4306843f063e43145e4431f9b960c7c5808937026e2f0c36f88f7161d0fe61888b4f0fd24b448cb95eb0f0a0fe421d8ba915aa183c4d891c688771e142ca83eb268d0fe6188871f28090c7e240843b17820c7c49b83f917924db459b94070ede1da45a782bd0efa4b441888bb5232e57ac2f890e517522c3c2bb8595140a128402a8ffc890310ec18f813717860fe4a0382cd06fa552401f8b790e42241221dd2d1062210ec81b431fa5a2465c188831f25a210ee97195ea863f24dc09b8bc307f22f241c08b37161e1c0c5a787a3071e462c4a9881f1f7e0dac15e877d12aa48b44ab8907048e0c443ee8bc103fa4ef453f8a9d157e0c7c27b83ef17520c8409886f709de1ebc498986d0ca61f942ca8971050202c4af943f9874a0c443d58b4f06fa50148879549271a2c3c38f871b14be2e2c98a8e9f17810c461888b0107020c44580837d126e2f143ba813717862d3c9688b3706462c3cb718bc107f22f2438d83a526e655241668905232d0fe609b8bc3178a4b44528867d0902465a188cb0f169e2f143ce8937026e2f0cc6f86df053e48dc5e08311073a0c6c5e4881524ea19f4275431b8f620e943204311926e04dc5e18bc5246e2f0414f870704a21e74c6f850d0dbe4b4459b8c1d064643d415e8d43129625244a18ee10cfa1a143418911245a437c275872d2352131418d8bc885c319f4b8c4213aa6a30c209bcb0f026e2f241098bc123f60114bcb421384262d9409b8bc9169e4b441708ba91a962e2c6cc8bb485c30b041c9871702761e944488b1519bd084e09b8bc9169e4c6c1d287690f621ecc5e08ba90276084c1bd8a4d0a3a3d9c5874213926e04dc5e48867178a1dd498d87b317521ec45e08b4f0fba2cdc15e8323161e0e74b2a84fd176904de10983f92eb62f1421d8b650ff60c4459b81371dae509209bc9370eea25544a98885245a23ec40f90f5160229945a781db057a0c8ca10977114d20b8409b813b2cc10c46c6f843b16ca1fec49b82c506f62c3c5a7854b12e62ea452685ff02762ed4307831128c223945c5454b969e2f040fe85651769084e21d8b650ff6084a21dc3451eaa47e43db839b126e10ec5d485ff0f4220044a990f1103e27ac6258b370a962c022b2c937124a19f42e684ea8ac71a54289443b978a1ebc3af87850a0228fc919851331ce0d0433e8bc12dce45ea109cbc9169e3b5c8fc8213166e0af458783a10f4610eca068955245a479455f93af1751084e76b91f9169e0ce4109960f24664afc9e38b0f1752183c7b5843b83ee07f49258bc085db0bb401f8b830e0a1b7c2e58ba51416158a176c03f08761e442b2867d0cfe1a3c2e582ed0dc223ccb83934f257e1962370c67d16f64b945ce42edaa1218141768b9c8d1f159433e85c709d5159638286df0ac510ee38286df0876158e393891d119212e69d08b0e887700fc33e843b09725c1a275c48116f112e6587871b0f621faca949021071a2a44ba94481a5ca637a21dc67f0cfa1fac5bd92e5318500fe25c89fb0876120425c89fb25a200fc4eb8bdd087612062b18b0e87b708ec31b403f940200fc1ae87850f561f441ed803f25a227ec370867d2e1e24848bf8b0f16ae49e43478bce87b7280401f835d13f612e422687230aca1d6427587850f561f9c88187d126be434433e84810a0205ac1ed4481887612042f18b168eb31bcc48093f88acb280401f835d13f61b84243860527f219f4b87892122fe1592240cba9178217f424045658f561e143e8867d0b9a2e9c404868f176d00fe01f8485a5a227245ec403f807e17644fd843b0e0a12e4370844d0e461d6427586050aca1f7458792df0182371c24285cd11962e9c48a88cd04822edca9d8b628acb159458747598eb22c3a243d2d1090d1d6601f89fb097215942e992750c0a030437f4565807e176496889fb087612e40608485119646748788759126e18145de856504861ec438d952916d91d669688788807f4b4401f8487889a465a01fca0113f612e4226872305da006401f4459890e04ec2fe83f30eb100fe58780c10c6e50dc0e38ec91d9e11642fe80a5072200fa2b2cbcf0aca2ec2176cb0f26be14343d9807305da0714a1b80c10a0e3b22500d2d1089a4a1a184d34706123ff24fdd8b113c912e68f384b913cb4b445c94937a5a22f1a441ce1d1c0e065c71845af8fa61f5411985af062e1f941e345c984660c5a1a8c0ab0b9225e43cd877511062d3c1608bb5187a17cc27e8a6306a20662441c7750f361c5c8b8867d0afa171c3de85d30ba224dc4418b4d17322ddc16090f911a62cd22e4c5c912f32f1442dc5c7177517263ba85c918622c04372c5c715fd17264a191130b922d3c9da8b008b93250c889894911f61dd438b92270cfa2c3c6fc8af30dca19f43ba829d008a172492681db0eba) (ReplayFast.packedGroup 6 0x3e1c0a98537029e165430b85150b12154c4738e41243e157a01ec065213e187c2aa90a10792147c2948deb22b2155c2c8850d000e3e1c9988feb05d640c48458151043a053c0038f87008e62dc73690a3007a390230fc51f0b22053c30f80751d79187e85380072ea916ce00381a71f0d147e6f58a99029e59ac7e880071f0e155c2b24065829e001c7c380650b663f4428f862d0acb069c853451f9bd6053c0328527085a05a428f4065800e01948538f870aca069c7e84565800e0194514975680cb001c7c390a502a614dc0a780470aa6390401a856500ca185c31790a3083a036c978858911ee239c1dd921f0002157c10d8fd1121e40c2032c5650aa6390429b90a5000e3e1c30f86711fa2068c0d28ebd00ca4272338c035000e3e1c0a9814f008e5b24c5b90a32366036c978800111ee086c17b90308c3f053cc5b93e48acb14342b28617029e59ac2cacfd1029e001c7c381a33142039475e4565829e1434b358fd10aa639040038f87214a14dc0d181a51d7a42740328603286d01960a78565006a001c7c38153008e62541d983b111da589c7f288f700c9159620e96272145157e045862f2146115406d80a88aa7001c7c394db1d7a1b0c484427584460854854867120a9053e13a9007000e053c31390a32c4e37ea0a7c2450abe143413a80071f0e401c0a7861701ba159472085530a4e18ac84f90a3082e567cad54553a00e001c7c3863d0ace59142a942098412427a2b3c0071bf5159680380071f0e1b0c2a9455f800e3e1c80385530abe429480385650c4a09122b2c00704ea157c31e96451bf5157e80380071f0e523c2a9c18f1fa1147e2ca8a9884eb001c7c390070336429a0acc8670109037606f80dd2145015e28b8f16800f001c8538057200e0564852861f04ea0912229c0d7122a390213ac057000e18dc0acd4a500ae401c0038453214d037606e80d701a205648388e411d7a133413a4453832a3f420acc0d701a23904a358ebc80af0564003943b214e015c8528453278e3c5a23cc791268d114e2de81150a2e031c5cc4057a73608ec0b192d9000e429c9cd855d2142428c23c84110022012c2a9855f0a6e058c6f59235278e042c78b803708a60ecc00080e10a3e427c1fa88c30762422c02b815700c9147e216851f13ba16ea229d0a71fa206b484e4299846649b203ac0e53149001e4fa800680af422c10b8221043a415483888c92061001e02b80071c82033c06d80d91d7a428c838849723e9001e02b800702c60a64a6d862f1d7a03548514057a14a01d472093c71e2e145c2b28fd11e2e03f402b908b02be114c850804b0826531447b808d213d114e2b28fd101fa001c07580572116057c0b195cf121a0024a628211044a2b64854407580ae422c852815f0aca3f44003816300ea42842b3890d2b3a555401780f91e2e4f4c851891d1146114c84f88f311ee531248ec035211642940af850d2ebe23ccab588f72b763af4413844d2c6901d62b28fd1006a015c84590a502be012c209807523ae21149e394551e2d01d62b28fd10116015c845800702c6088411293c711ee41c485480751082428a2b2c011000d0a6612292d927c9015e02b8ebd000e0ec484e81a902b300447e84057800e0394a6d8a7d278e3904317862d1e2e428c852845502b2145c02b88a30c0662ac7e84075a13e5d7c8254057800e54acbc24007a00e001c4fa86252149001e03a95391242428403a9007123a422c0ad8565214a243449284a32ad6265ca359555213e5d7c8518e410532015c0034925924242842b290a5121a401c03a891d0012555414c456592424284ab08fd1084e01d480381912aee159475e492193ea01d4aaa90a50826401c0258075123a54e414c48f7a116087447b4299a14a3c5c28b9007006e05746a9908b200e05740e1829926d123de47b903080eb4f1c2ac90a50ace4284803891d0c4a3c5c8528413200e057429b8074923b037c06b80d12146390455d8ebc921b107446693d3214509d6a188deb04c609d448649159bd6037c06e80d1214641c475e95a701221bf4131890d891a51aa480c6f92e6523de84582250c9a42a2479c04b001255ac85048e9ac4e3af2472c2c906012336209841921420f2c84f48c9845e54fa451ca5328ed219e19a9399060120365a88b5915e61c2451744d18866134404247eb80f2049495180b28f131bd43c783eb2a864b94220847123b249ac07780b30866620401486ad0b565cc4092852c8eb3157c98446dba43e2432347c22f0e65194e21886311e991906a498a1a8be31eb43da85b68b67149cb3545958b661ebc2dd448990b263420eac3cb2c4a1914a8b867103aa122436d407591d201d22bbc2371019159601795708a974e448dc81632ba64df2262cebb07f30fe40d581a71cd10fe673e81b11e6d0c7e3c289f124650b76460852e848b0c7c5b28b0f048213ac27787b30fce131449b813717861b7c96883f9072e152c66f8b4f26b2228c12298df178a4c24bdb82c9058e2f0438d8e6b03e638bc14e82dd232d09161fc831f16ca2c3c12084eb098a152c5a793591146241c1b584ef0f661e4419c93d10fa63c7433e824524f22f022a5c3f9161e0c7c5b2980b1146159458091ef129a131449b813717864b442a5456590ea0c7c5b28b0f072e13bc27581371786507c6a58b8a8a97)))) (q (q (ReplayFast.packedGroup 6 0xa64212856f1f62014c0554299961e468c1ce8b4284eb517c1814263a37e0c0a10dcebf073a495a10ac30f20b1082607881c50aee082429383e9278e0ee41d9831712ca03c40e28f5b07761f648cd908f216e3e4482c90bb1f121eec5aa42119ee640a4c424209877238e41f48316840b16b40f3c6a50fb107561dc9122839b07347c28fcf034a426a0e6c5231f9606cc79a41af943206bc0e68af315e22c1c1d097a6839b0dcc56196a2835f2c245ab83a12d45067675b928682a70ee4003414f87d64bcc37a954310e104660a081470a12042c562411787621f5207ec8510d6a4c2417d87f081bb0f2c1e840db937e123206ac16d0889033e3b2876b0ae102363b3850105f101d621a8d2080cb03f4a694057842e073416a853530060caa003c057000e114c803400780ae03346f580071d7a035406780d32146390483880650c5e01d404691b927650236897898904c6526203ac73130a611748a3406580ca001ea6d80571c82036483880db2146001c7c39627214e0ecc102405780ea03749f28117000e37ec04690a1084a054c06e861701e613b42268057022e3af403a80071f0e002c78b80fb029a04640d188451fa220dcaee8e410126580c4dd8d08811b045c03a90a5000e3e1c0058f1701f60534023841300ae53142b380f3029e427c0038f8700163c5c07d814d0119054e03a90a500163c5c28b8117000e01d48528f87033a42842a0847500163c5c0a98dfb01e603ec0a68047298a053c84f83f5298622f20cec0dd00ea4294247851482a7045c03a90a5000e104c850848f2ead045e03a90a501ba045c28a414f8856084447b816f0109045eb1380dd00ea4f9206ec075214a002c78b80dd0a2e01d485280071f0e002c78b80fb029a37ac43d8119083a10642108413119a20fc851909f21524284322884b2c4a39cc0ea9055061e422c4db898d1bf5037603a90a5000e3e1c0058f1701f6053402385371a6a150485080570232211406e957f2ad2082485140dd800e3e1c0058f1701f6053402b8119109223b403a90a50a82428469a853700c6163c06e9007022e422cbbf821722a6415208bc211022e42a411183bb20e1045e0b780071f0e002c78b80fb029a263421490a31eba12640d740dd837e01d485280071f0e15048508d351bf6063c25193151fa1015e03a90a50016015a03ac05100ea401c06e8617000e3e1c0058f17029a00dc0238dfb031e3f44b1b8001022e354c03a9007000e3e1c0c78fd1029e428c0cd90a71bf6104420b90a1033a427a03ac051000e3e1c31690a72eae069c58f8fd080a3014485380071f0e01d40cd900680eb01d40288065800e5d5a028c34700a2428c0038f8700163c5c07d814d00ca054c0b88b1f314606be75e85031c81054e032834700a2428c0038f8700163c5c07d814d006e401c6fd9637262a00042518119214221145128117842a086c8374065800e3e1c7e880651fa20d1c02890a3000e3e1c0058f1701f6053402381a3034a3af484e94db286e0ecc1d88e410946000484580db21420884c3e4065831e401a028c05102a63f42028c14f03ce427c3588e4122460194028844d086203cc0b880850422001c7c3800b1e2e053401b8b1f1d7a5d5c06781af2bba155484e883521420ec442194a1022e0a64854420583664272028ce41086203cc0b88085042214dc0038f8700163c5c07d814d2c521c8c2e7850d023220fc422884b10fa39cc395800101b20aa45638231044e01420f3c14f00ca002c78b80071f0e081472081e708ae21fc85085550dda5d5a0f3c065029e081422683d70a6e001c7c3800b1e2e0534144851b10fe20fc85088bb0aaa429c8e2975703ce3122102c0073152536cbab41e788ea124c1fa90a0829f401c0038f871bf6066cb2290a680cb01940a785b123c255341c38f4e829f43fc032c0652c8a001cc548dfa80cb429c0038f8700ca42842a28a0880cb002c03290070c3613ba032c43102e252a40798653010a1e144e0928d07a612441028a5f12e9002e0a7800b2146079c7e898b700c9079e00590a302a7001c7c381a7034623a4853400b829e001c7c3800b1fa2054c07281e682a7054c0a7816904ea18b40e44275a14e002c2d98fd082a7429420e80071f0e054c0058fd1096a053c0b4804727ca09d4720803508aa036cad98835107648ac41588d90422132c04282eb0a1a16242c785410d0a428421490a885d7429420e8e4101b6115425a93e500163f44ad9883b11b2131c23a8fd1029e001c7c394cd004e068cbc28ebc84eb002c7e880071f0e536c0f3c1a31d79002e0a796c92cd6040c3c880650016628431682751c82024cadf9603098224bc0f389ae84eb002c081814f00ca5b249948ebd01aa628431690a5083a001c7c381530c2e59ac286879105a200f40b48047006a115455590a1240209d421490a928ae4214a1c4275810a100c10884752d9d002e0a780652cd61434b64879105a200f40038f8700fa033407880e501d6000475e8e41006a115413a85270c5a427c4ec84170f6e0ce484581510442002a13ac50d096a001c7c38047214a4f940a9841d155642849008407080611d413a96ce80cb053c85380071f0e06c458f8ebc807b053c032803d05d65b2423c966a85d7001c7c38fd105d6159228ac619214d0bae7e88065213e00f48528419000e) (q (ReplayFast.packedGroup 6 0xe740fe81750f56481440885d9166a10dc1d28b2a886f13f45444175873a2cf41eb867f02ea2caa1e8cb3507ea1f9c1e88b2f086e111459692d10b9a2cfa222c6ef0a7510de1e88b2f29e6091496885c7167d0f461fa8b330be61c5c21f8b29086e2ce43d891fb26360e3c58783d1165510de74b81fd161d0fd61fa8411848a0d269688349167d0fd66a58b2f0f66361c3028b3b161e2cd49688391167e2cac1f4c6df0ead0f7622092e521ee40fc969871d0f110f5e5a083d72a762ce21ebcb2916822cf497083a5167e1dd42ba92372dc62bc4190837d04e90f4e5c0803f17a90f463ab86dd048205f427e89cd2f36117a1e5c1c5038e00943508742879319ecb3e8676877f3d94860840f219108261c682088777032438c913687670ce402983b3078e09d456588f910ee0e9ca7482c502d20d9c96c90bc87670ce41bd80530d3e1d0c1d987d88773506c00043b380a621dc1d383c511fa629a1c4d05720e60a34760404180a60dec020435b8ba609120bac2c104821c340fe92792f6a224448581a322ad014e0ba805281f703ec88e404b8096012482d414b80fa052a1aac39b23850d1e1ce87a4846f0d5411b421b808a086a17dc08305f502363b0808c861b1f9c1ee42eb911a35ba159c6d7137d0aa638b917085331fa44574275877e00941e0423786be0d6a10dc7e7278507de024912483cf1be443441d5942e44ba038c0711d71014e01281d500a60adc15a81e703ee4e6c30792c4842b16a42d5808483ef00940ea87d90e7210bc15b82b503ce014c27741e78f4e0acc3ec41d5856a0adc01281d50f8a0adc2a186a903aa1cd41d783b525a2079c1b08769250657aa0f3c339076a0ac418541d586820ed402982b5004a21bc46a805e80a70adc15a89710f5e4a62012c1d500a600948d641cd96862d5c1b88af2835f2d0c594836f16ad055e71a90b880a7014c0b480252801025e18693f080a70ee41dd83b3012e014caa4811b22c64fc208dc01105d503c6664857b1969014e1dc9123012e0eec1d9908f0772001c587809700a600941dc83bb076603c40d782d7196632dc16b811b197247ec89393a916cd046e16b81bf0f4659b42f6895910a6046c82c8215061e07f4a1d81bb16ce46840608cac82370a740fb92bf22c6453c81a802d039608f49be85d129c63e44a37811a81e3014c16b8157161e025c01280f1076607340f3821b257e458c81a802d039608749be8f9114422114423885f1132538c199825102fe2ff210dc2d702ae416410a821703fa0044a1d937d1fb2009c53a80c5108e3b0c44c833302fe33948d080c11985079e8fd912720b207f46718cdd0b8e32820e6c09707720eec1d981af945604e410a419d9102469204bc39d161d014e029802501e229f2029c3b31e363b741dd8c72804b2c3c1d983bb01e20ee4154802500a655248b1862f012e004410d83b30552014c3fa8b5702a760745a440978fea0d9429e928680a70a641d9805314e250ec0c381cc80a7054c012862d038a014c1dc83bb2246394c3f281e700a60aa4012862d038a4af41d98f3b1e3642dc28b8f7080b34d9c04b4025838a014c15483bb076606749ed8025208e4af407887a70fb221042bb8ad900b100961d9819d27b64b440e2805305524af41dc80f107760aac11782370fb2166c1048025000e411c13a895f166617fc50c419d80a60ee40ce82ab035e0c2e8918208833b07141a382a900a60ee41dd83b3062e3d1c1c483c90b322354216842728760c2c1e5954926e6443c16691990066024c0ce43cb838a014c15492bd07760ecc74a90af211e3c6c8598f912156076407d94ba861747ec9c58019224e2d4c7fb830a879318cc0e28871068e3d1c1548389250d06760ce863310e24a1a0d7d2e107660ee49c5954900a603c41dd80252cae06bc003438787460e7468c4347855207141dc872b056a21bc86e86332db24a1a02cd08f1e3642dc85590af2166057c28c83c900b242e210ac2151f210cae84790b70f7642ea17dc78f07d2570cb2842a98766014c15496c9038a049c0788027018a015436442a985520c5c1f482a9062e168c29642f98ec663d2154c3b92a0a014c0e283b305560be410482a90ede20a41b042f9ad92049c082836304110aa61dd823725d608bc15583b92a0a014c07883b304120aa400381af004b580c01242eb86c60b349be42a9a7164e34316852e84eb3bcc55342099ca6001a094c1ab1d85014e02981c507720eec13a82a907665fd410483bb0772014c0e280f102723a5426280c5004e04a41818e3905d61dbc3b4937b15090bae14c8fb121710aa61d98209077203c440991fb27b646dc3b489650c3a0ae2104c3bb077204e402981c5041209d6a3f8a6d030d08261dc87910c5a014c07883bb07660a74bfa81cd04121f543ec876529f6591c4f686c884130a6458785d9037e3ceca77940d0e221b244ab8959017a50dc43a88530c0651340dd878d015507361d9917523ea1b22029c79107720eec1d9820904ea048c9e380530c5a18bc9a3902d0a560294a2b830112ca1dac18b81cd27861b220e6c6150d9227b42518647086d014e1dd83b9041209d49e39505038a0ecc02985a30e6614842d287e50d1e2594a7d82c50ffe204c31082110399014e1dd83b9041209d49e38123076640b4052863328ae25941b18813062e) (ReplayFast.packedGroup 6 0x34ea7f80eb048e566c28d95bf0dfa536c008828504a24afc36194e90a4204443fb93752592637c18b840d07ce001c00091dd0076148c06981d9a12e41840ec82a48a473b1475c8ecb00e2396c28c82d7193d034e73080d303623b7478893d9143d1486a1994fe8a3705bc1d8823126da0d0a142d4ff01d6091c28d8285076251149b694652b350a16142851f8dee5a12142c17129fe03ac12387e9050a0d94b74836729b64afc1d298a50ec61da4988823b08ba2c3c00380011e823ec416b9096850b09d4a7f94db2b7e146c0b883a531460a1411d8995105e2584c2f4285a9fe56fc0b898a3050a54ccc5e801113b62d4c11d91c717590a1611982848a3705c4a7f80eb048e146c1b3959b314607bc3d3451ba9fe03ac28d87cf0a8610b49db451b8ed21d8c968851b0b4a16b42d796850dfa4a1a28dd8bb29fd14567948f9f212e3d448304509a39a273a281d8e12d950a1eb768edb1ca2066c1434363a2824c64082836289e30d94bfa911e89df05b43958435056a235415b90e3004a13bc27884cb2aaa48842818613008a2ab2281c2b709e2132caaa8025258913c60b6802528fe554474444ef817e523c0b6872b004a0ad446a863913260adc8718435244213bc022861489df555471540878fce021a265c5970b261caa263c053078913062608d650bb63572260c5e30bba3632251cc0d1705124e536849185ae01aa247c8f90c7a13a4273854283f323e424781f90b4a18f427484e70f0a1bac94c956f0d4652ba247c1f90d3e4baa240c8f9104a0d0419f848110de570431e448d8a2e4602240c34110de199a1e8d6ff07da10ac319435d8b4a18f2176c0e101b2392a0a5d3cd029503b61ae8b0b05020bb4582916d16120fac1eb87170fce5d8c36080ed00b10f2697283eb0dea4bcc238843329690bb617683d105010bb617692f715f10bb6aa68b0908ea4be4972867d15a61e3c1ae8b0b00320fac2958505014a49a487b847505021c6c97183c9160e073c17686f9103911e63ab8b0e86bb0a042fc835d160a0a04aa68b0915824b9433e845f160e115c9718af91606171c12e824525f22bf222fd2e50cfa43dc1f587030f2e5e8c3ba895712aa244447d87270f7a0b7c25a85790a0a4bcc235852d0df21fac0f5812688a7171c140435d86ba0fac9358af92a0e2c1c3cb946d16064b9433e828108a61dd4b89825d12aa2bf447d850105bd114e2ec85f52d5a2be21e8c2450b8e0d76aa68b0885030a0418dd2d117790c26aa783c885032c3c57f83d117720c245dd835d177e0a041b8837316c601ac18d85ea85030a7c11e87750502096a1aec3d117722bfc1848bbb0e061e5caa68bbd0eea0d7422f8fab0a02114c03590f5129223ec16f445f8e061e5c3fe895712224b9433e88d7161d0d765de87fb15fe2d8c6278a2e86130f445dc8aff06ba2efc22b830886bb0f445dc87ab06ba440c1ae87ab0fce4f441a0958d24310c265c487052a9a2ef422f824512c616945db8b4d22762d8c1848ba714160972184c7850f5e1204184445f8dc64b8c9728bb70cfa17a21e8c3d1099e4bd21e8c3d122da2ef21e8caff0dce2e241e88bbf0e1e143422f806b06e643d44a190df232a2e9c23c8bbb2bf2176462484e100e618ca23cc5010f0a28143d7851324661d7c0b5445f97120f445df870f15fe117c5d38b0f169a2674a368bb688bf2efc2298b6322762d32229c973161e2d345db8a0b22610f4657f871707a2091427086c1017e009431e43d190ee2eec9688bbd0c2e0f443ba8b4d0c1a4d74a978b6287a34b445de887717761dd45a687b326364d745b143498f664c6a140c1db21ed09263c892690dfa1e449b282810492267c091897c85031bf49b2827d050207b405780b10d961e4a035c06b16820d24597870f08ba2cac208845f16624b4459f8453165a0f4459e8b292276206457843f58822114c596845d165601ac5a0806707e9117e59a85cb1bce2cfc22e8b2b00d62d043c083f487a30f4422ecb0f08be4b8459f8b3508ba172c59885cd165a0d24597843f00d62d04bf7895712a6233c40f847915e2460c37387490fde0dacb41892c88f3091c1be968306ce0b349d08ea9120a12d41f789272959117e9708b3f166a171c12285cb16621734596806b16820d2459785f5087e05dc22f8b3b00ce2cf4b89895712a646742e0875508f2460c1be8af088f32cd41a48b2f00d62d042fa817725c22cfc2e68b2d0b8e09142e58b3108ba117c59d8067167a5c4c4aa88fb0eea1bbc27096c52d061b2c16f445f80d62d0459a8349165e10fc27892f91665115e97187888693115c595834925c22cfa1a4c349048a2cd42e685cb165a4bdc598445d80d6351c5a04457868a01ac5a08b3508ab061c1cd8c7a88a7518c2e68b3487eb2c6459e43d78b8e09120ebc1d72e9d0f4603598b9168105d615082a323ad052ebf083410df656340a5406ba5a22cfc3ee8175165e0fd41e88b3b00322ccc3fd84530eba1e543d587b1167a0f5c5948b39188a4ce43ba8b2b0c7e241c59882c1106224d4666806a88a70f4459d92d1167e1b7c0ba83f5165e1fec58780c108a6091459a87570b962cac59883d72a525f84594871b151a2ce2229cb2f161e030459d8b330bfa185c25e86ff25be18347674175965205d4a79841082eb2c3c59c871f07ea0f4459d8b330ff6))) (q (ReplayFast.packedGroup 6 0xc401480fc85cf0b9c93f430ba7ea0c2c1b444ad8fce3104b0f84cf250a586c25682b7008a10a405082748a230e9c13a4509955a4c5440342e1a3420b8444e444f847a21ac2278c1e89d30e54b3490f31245139e31f8709118d0c2687b95630611136e26b924f24ba499a246c48d23a6430226ac0e50d911346381955b0e4d131632d8d670bf235ea24fcb830bfe2dd2236c7d70d4e0c5a202c91923fa54c21fec37d0c6e0fe6012801e83330af43bc87e10f3a04ec27e9421111646740cc892a87db133428841b3836616fc80d41b3836606847ab40118022529431b43d5886603cc04243d18cfa162a1dfc59100310e0e160839307050e264f5888b28410e0e27e911b139a13f4bd2416182c20e22169c833098a0b4c74141d1a932341202ec26d045e51ec02e88db0f0e1cdc23181d086cb1eb433c434982e61f3c9a5400d801a547219bc14d130103b60768afa866b066c709430796ee00fc5dc42f78f6a0ff42b98678851f5e5c894428b87921344979411f8b22185207bc6030802175cbbb856f29b218d2020c017008203dc0ac90bd023e0a2c19b93408517010400b8383051503de0208017070603dc145c63d085e581207bc041058a005c0ac90bd06ce1d0c37586a10e824a0498a80f701260a2c181830703d619343658d2b27910a2e162801702b242f472c40ff810601ec13d8a4a8083005c0ac943d058a005c0ac8041217a0d9c08191df058a005c0ac8041217a0d9ca5287f9058a005c85e83670fd227543c8915901fd09ee04288b7291103fe3a186152332526c613404182b23c3402082c5002e42f41b387431f3a1e443f48303149605cc991808501fe47848ac8551303e4c543fc40ff802e056485e88a701fe164431c849f0c2903fe0ac8f0d00820b1400b87430f221fa413d830302e603fcb2c427b82da59640b685b722b218e2125c88d290105660ac8017008209ec0b6824a84f7056416282b70082005c3c8899106ce4ca4277824b8c7a10bc1884159858a1e441819523066e2642050c337066a021200bc0a1049609343c887f3002e0b1413d915f04ea25949cb83371172137cbbc802502b109ee13d80a10496005c14583b100bd0a2e13d80a10496005c536989d00bd09ee050824b049a1e443f9827b002e0b1426b84e709c2266c31b882f06020c5c1198508849b52ac307424b81420b141d2952f04ea25949cb83371336021426a860c82b318dc8cb40a18692005c0ac82c506ce092c07984e909b60284959824d0c221522126d8df0c223e9a125c0a1058a05641b392b3002e092c19a886714da62dcb3592d909ae1522125c0a1058a05641b392b3002e21bc042842509aa10120acc0a10f22264416286d30d9a0284145828f02b203cc1d8808529125de20acc2c501420564433886e82b31b4c05086cd051e092c03d815884970b14366824b0f221fcc126801709be5de41e382f7060e64044628a3a85ef0bdc32693f2851f10cc39e4159858a02840ac428b81420a2c43792d907850a2e050807b293a07244cd827482c30a3c752828b1d5d028619b827501420acc1af833729d205840b48e8881430b141b387e9066e53a40b48e1f01421e1a08fc2c506ce4c8c0b08a6c81430cdca74811f01410c2e126803284f709ec19e8a6d02d2010213dc33904f6005c35587d884f703cc0204017858a09ec8828431058a09ec1818173060e08c404280f3002e21bc3c887e9116a16e48ac87590ff109ee3c8816d04f6137c43787f3232d0b6e36c824d04960f5213dc2c524b6219a115c22b076e448a115c22b27221edc11583b7000e05bc0128001076209143cb87fb06420d0c168879103924e0c2f68f59019a03944008df321723914761895513e2095c04488fb1f22029c53d8839247a22b478d837505ee0d1413d821084571fec01c411d85022e0a048c86f11fe21c45eb803f170500e682383b7000e0ec40e380250122552408e806b06c63c6c16d90351b1208c401c94fe823b55241628b0f277250fc1484091876e001c01280010762071c1158339023a023c12b8e452b7a580c048802726421b2208ec025076e071c1d8822b066a047401cd4db161e00e4148422b9be60c2c1b294db161e0a44115803886cb09ec7bf8b0f257e4e0414842fb9e360b6c81a42dd85222c3a152c6ab0e8507b66a2846c83b303b458485d315ed07569e3938681a70094000402b87f206cc0da81ad1cb9007ea7f8247050a007c01580eb2b7e034c13a87d70a85034ea7f8247050a007c01583b10d86585c4b594ff048e0a1400f802b01d6566c1d887d904664b4435283172bd500ae1b28367076249fa00fc01f03de147a00fd4ff01a60a14123801f06ce1da4b7487e90ec64ba497094d50a3e03ac05a802b0ede1d8c0ea95c303b20bec16e41d987da0f448dc41d58c9a0be494340d3850a091c00f83670ed20b349be896d2dd21fa43b192e925c21dbc1b283b129aa53fc37e80af0a5e24144368033257e034c1f084430ad610a433586ad088a52c2069d39129b6001c31984cd2b9a1a0458780c10a45007ea7f80eb048e566c28d80d3010601fc119822703da628cb6494ff29b656fc0498011050a03ac1239199003e0d841d294ff0126061408891992a661bf4123959b0fd2094400380010c661334ae689bb0a4600ec0ea87212fb61a5c41783bf03b1) (q (ReplayFast.packedGroup 6 0x2d542b989b3136a1c0ca7791a9102a08f41b98957167a21d44888a2b2ffe0a54396850b017a034410c841f105a60c2322c36b278e29b459e83730ae5096e128825b0e46034c32280011dfa07b49598aac8c8b1c8c000844f9dfa58dc073988f100d0e1ec2783871939096e00383ab000107763ef823d0e0e0a7c37190f50efa252c9ab825b10d621d4488874f0f3e077460f829711ae1cb422795dd0db61a1a2b5c56b01e6162e5e2885b0ae516263c8838a8ad70114000853d853e2c3a293c20f0001136e229931a841f011407941f18c8a2e62079ca7122ea03cc92681f102864c54a1b880681e7083c8fd8a7122ea2c3c5c78bcb175a03cc5a9420f94e200648ba852123f609a426d9515004a083a26dca71003245d42908187088907c6538844503e2061a24fcbb90aca17345be4469a6465af4990429387d20a4a229c3a503e109a6a6b81ec83e307c41348453004a45d498a87b12a2a083e10782dc88a707c48ba8269262a1ecca6b426983e245d43d9876904d211160f6943b0d91087e84795391f2107c610f81f10cc90e761e18b1f052107c63b4839d03e2109e22990368807174c87a85d103a507c63d585730806202c0f887b30afa101c22284272a7211662b2801913ed11163d984030c1a1ec43f3844506da171418d44278f66425400c8564880f0c84191827506f61042201d52f03e21eac3d985650ae600642be85e721a90e761d2940686771bc4141913709b509a69b7931506d107c60f887b30ed20e94a038afc843f1eac18841f183e21ec43d587b3043e340c5e28d93190e0e7488881371b29087e3d9821f16ea09a43d887ab175a2d2c5878baf246e2eaa134c7b30e2e1b0427080250c7a02fc134421f83e21eac18886e9074a1ec43d9917516960cec29e858b043e162411e87e127d50cee19d85cd19090cee3ee86e9047a2eac9f58b86864b19fc36f97ab08d2241c49e862310c907c63d583a50f621ecc5d78617161e2eac5a581fd073a41649c997ad041a4bfc19541518ee215ac9aa8658825f17bc122411f8eea1e8c3288a3909a22054192815f0c465432079c1fd0e1a116206ec693023e606a06ac825297218f203ec5e11b6d00be017807d02d203540e385b881ab00bc06a85a50a4e03cc075858681ab00bc0e39114805f05a4c5080d50b4a16b4017812f2e225334b1e833b070a2392017d8a101aa1694a66802f0c6216b43d3816922ba4f1408294cf111a11ac98181f10f86576a06ad8a10c6218b406a80252aaa03742358e4700020db45ba8b7f13161dd43cd84032a022df400c80391706127c84b8703218643447268f9f15de105c12b81511fa9100e06a98a10c620374723846b004a18b40b48f0d0e8642f4201808504663ec4c34978d15ed100e01298a10c6250f206ed8a12aaa0354318862d0d860374340946b08fe2e1c5c485f303473f9c7cf81a31d9d037621380dd080e100c775880f0d9e590c38e96de8d03203c25545efa4e2467a2c3c46b206d13062608da50bde3652041c08300fa1f1421993f680c7018c16b883d0b0e4da233dc7171351114e122845323f119e60b688d482e710d40b980848cef1f544c687d088173cb42058fce8ce31f749ea44c5a5a213120ecd2d103b1082696882088ccf4b44c424211a5a208420e6d2d1039906be96881ae87a74b441e94665a5a2472a04fd2d1013d196e9688f728ca74b447294645a5a2343a310d2d12929187e9688a188c3b4b44674461ba5a2491230cd2d1217d17ae9688cde8bd34b447fb45e3a5a242c22eed2d11581176e9688bf88baf4b4477b45cfa5a241922dfd2d1139d160e96885828b6f4b443ad45b3a5a230ea2d8d2d117f916be96898868b574b44b7c45a9a5a257a22d1d2d1137116669688a5a8b2b4b4464c458fa5a231322c5d2d1191516269688d5e8aef4b446604573a5a22f622b8d2d1161115be9688ba28acf4b445e74565a5a22f522afd2d11379155e9688c828aab4b446884553a5a231822a4d2d11a3515169688d748a7b4b446ce453ba5a236fa1c6d2d107190cd69688bec832b4b446ad401b803614ec0ca83348a77386c0c78e208a6b036491c452f859a00ca1e6d2d114690ef6111868883430f3451981a1035a3ed20c9c1930d761f2c1de852f0f22532408c95b100f203220c9c1930a6a06840d68fa88a6b400c0ca8fca877b4b4435d87cb0a5e4f6c55493b901920ef4729452f8d76347c35d87cb208e031401392350c6e3fb41224193a1363f3c0c99004877b56c4a648149077a14a601380c48a0f05a4736940126b50fa63028d4b26be08ec3d981c50a0e18ca03ac17100e903c69688b3d01e23b641f4857b0b96329a1f4d2d10b9632da078d2d1167a14bc29485350f6632bc6658c9f0a7658146c392d51db203c465d83e9188514ee9688ccb0b8e3b6229acb3d198a4b4477b8ccb0fba327c657879d07062e62297cb3d0a5e634c64f452fa5a214d42978cb68a6b4b44332852f8b963b62294cca91971148e11282190f1501061bd80408a434b7c8bc446fa5a2273c2378bd28813155c3b6433d88821fa43c786f508121e22184c78f06110c165b8803f171d0b9e19e85ab024a0b9c3ec83051bfd147e2f284e88a3700fc57b44cfa2d20a5a011c6e90045074e0768af681b7036c96f4107820e074c3b842ad855a587c94080b481fb) (ReplayFast.packedGroup 6 0x10dc0de828d0a4d097608b86170a6e0974321809f06a20dac1b7806b095a40da149c36b06de5324035425d84ba045c30b87e70a6e2e3c04f871706a22d1c1b5836f06e22be409d806b05621bc4a64936500022c9c34c8f1084bb030423a85e70c2e14dc0c3860d1d9e050ca1b80b6831b166c149412d848a37e48f7895b0ba246a45d295070b062e0a04fc1f9025a21dc8cf82bb0f46014c1228117161e0ecc035818d0156179449f89690ca6255c378890724be159c04f859d24f1063643b919f05760e543d182c10636177c2e189690ade25542b1922d12ba159a096c877025a07e49388244825b07e41228117234e2af41d9806a822f117c122800b03f2019e005806716de117c122818d022e04b4bef8b69007e00645ad868b049318f426e86fa80cf045c096800b08be091412480670f8e18f4247833f06822da4438803f16b5019e0c680ab001609243d68b67025a2d741f98b430bf6117c122920900ce2da4ba2825d0cd2255433e831325d62d7a124c12d04922d6c01f806716d10c3624785a50901092622f82450016482408b98d701071694bf080830df50636904845f048a002c09697df0b3620943d78b6916c600fc5ad85cb16be4d1c1f289ac822f002c22f82452fbe23e45b4818d16de03cc3d583e90032045a0c6c12d0016117c12288f916d200fc5ad81c7038a2d74bef87fb0c0200e41778b6723d2255412488e10c5a06343ec87af0cfa097405542498016117c12282490b5a137431942ef8f5a1a6c3e94249825a2d740058b6723d22554470818d0f5e2514055418d825a2d74005845f048a5f7cbf087d516be15e42cd928f015504b622f82450016482409685a531ad04b622f824500160c34055812d259e11d43db898312fe18f40df81c5004a00e45a1814702763e0454d80011492057c11080e1083a5b3c71e920e825b117c1229209099a13aa005d20916d61dd422f824500ce2da40c68b5d049200fcc1f8b5b1296250c48390df001602ac8ca8c4516de2d9c096806b04121bf4340412d831a2d7422f82452412019c5b48b6b0eea0924c1f894321be002c055919516de252c4838c4516ce1c6c3d889490bfa151c5af8007003200fca7c8b5a801748240338b6916d61dd422f8245031a0924c1f894321be2d74bef8b630b9617dc5af80732e2614045b79387158a1ecc302812d05de002a0c6c18d01560c365b1845f048a48242e585cd16be0fb45ad418d80ce2da40c68b6f0e062dac3cb92090dbe1dd422f82450bfe2bbc0fb92f731ad06360338b6908be0914bef86071a9606345a180ab061a04ec7cf85f316c5019e904845f048a11645b78b630b9a019c5ad44598e46482422f845909d5117ec6c920880cf019c5b5879724122d8c22f8b5d0b965fbc5af895712aa23ec5b1843f2412019c5b58775161e11e43df8af488f348243ee86e7047a5c54a368b6688bf48245b184e10e325aa447785cb1b0111665b4824509c21bbc33d80f2879f02c404243bf879e0efc0fb83cf05020d6c1e8d0f900d50f3e1eb824983ee0d6c035836b079e2d741e88b6f0a4e083c587829f15ea112412491f087a32d8c36f81f706b601ac2e585f516be43e422f43cf8f6e11e4232897703ee0dc422c835b00d63a5487c8f3b02fe25ec1e883ce88f307dc1b884590dbe0d6c035836b041e2c3c12484490eae485a22ccaf30af603b2224c20f03ee0d6c035836b04920efebf18b9884930efc12443cf8f2e1dd436f84d11472205432884bf097623aa0fbc1f7007e2d6c39183050c3211e418341f7879e1edc0fb84a30b9a2d346c28b6283ef07dc2d083ce83ef533c1ad806b06d607dc12283e31a9602aa1f1c53702760064a6492a683ef2c3c1ad806b06d6181ca798527077e061c31b851d053e0a4ca1d80ab027629247888f431eda15fc2c094db03ee38721e7d20905761c8c1e987b70cb60e4c1ad806b06d60f3c2b88b0f22220a7c310852705c20914a0894c908b10f3e39183d30f6e196c38f87e7299e0d6c035836b03e64de437b967707c6112446283ce86b719141b7835b09d7481c5ad435b85a2194c322836f0ad62d9c1ad85b316ba635c5b185c725ee13aa2d9c2d10ca61bf4322836f0ad62d9c1ad85b30f2e5f7c3bc98d909d61964055919512aa23ec3df8b5f2d9a0b5c46e465996c6172c97c8b5e86b70d6c5ad86fd0cb21a04a8498da8d032d7438d87e701562d0c5938b0f064652f232cc7b125aa636a1adc7b1007e4b541ad46458ad6159c9048645071e19642d982bb161e205c12088a10b564d6232cc7b70c35191616886530f6e196c904831b01e6091458786452b62061c4f285ab072e030473e84bd25be3f4a322c0190b8a0db42e1856f0aeb1e3c1f58ceb11be14aa2b5c2d10ad60b443bc9335161e07f40d7456b864606ba299c5670cfe1edc3fd82bb0cb644c42ba448593d6254c1b783878ea647ac87742eb95fe15c42e585cd03a506de45288531142238453b8625036d0a562428b7f177608641be9683053a091ca6880af0ae6172c5d086cb052a0d9c3b18769059a1c0449382eb0a650a565d086c3131d06de09d85e7036d0866583853d0431096e1d78000843315ac1c3825104b60dac10c80d3000209d4391984701ce5fa46f98a1d155a1e444f8421981a615ac1d3825b00020ebc322836b0ad60e1c3718bdb161e))))) (q (q (q (ReplayFast.packedGroup 6 0xe72070c171280200043a18df3216642ec6a4838b01c2107c1118b531f22011ca008001026a628c5678e44825700043c88743047204ac6f990b3217635241c580e1083e088c5a98a03140e3e4409a82a682571e4474a87e92776457c16291590aa22c7c259847f18a60e8409542398f221f9caa287b31022153c36382e90ca9067607e98a52fd2144c8fc4173a01616c207ec23902e6039421a81710f9e16ec1a483d907620674a5383b70686001c8fd87b512e6002c16e8e950422081c6f980fc833b08e40b981710f9e10d41a483d9076212c4b0e8f9d164212641cf8001076e001c9ad834326c2199c2f581cd033a42cc722825715f212dc5ff428394da0ec49dd427f80820dec00b83ca84bb08e413f84e1016205cc31e424385f6001a107c37d0c5a0a1203bc68d00ee4afcb1641f78b4a4b9430a846d0c6d07ce1d280f2836706cc4b341bd813246c20c0c6050b220fa431b41798e86191c3a0415394da01aa097cecb0c523b22055c4a71fbd005600a80aa81230054055812f076602440268bd68123005405583b3025e4f5c08b809102a605e4579823f07360aec5a986df0e061d1a0bcc01501564f5c0978091039a054e12281172cda054c4a990f1037a0dc4287831a82a70914b36895321e259a49618afe825f38449e8409186720e14288404d802a02ac0268bdb27ae04ba026d19f022e1dd40268b0b0cce08fc618894322262d6474a89aa809b467c3ba87b70dbe05e408b4015809a0054048853716b23cec3bf815282f32c3c5ac8f3b1d2a0b0487c81f705e5024600a804d025e013400a853701222d64a1d815382760054026988b030e3d0a048c1f9002a01340488bd702f200fc5c1881902a505e629b81530b4a0d7431b84970efe0bd20a9c04d002a274205ec63f1252159a026c0bd0636045c02680bd8f42005408b80bd02a601ac0d782bf0efa3a54b2e4153817a02440bc90f902a505e62d080bd817a045c55e806b02f20ecca8094cf03022df42e68bb8830302f408b8abd00d60ce40488385072a1e84381918d12ae24444fc4179817a045c55e806b067202441c283950f420ecc0c092510e06463436f8957122205e20c0c091022e2af41e841798f2207cc0c0953d0ce502f605e8091022e2c3c1cc87a10e22462c4a980150cb627ac035838502f20e9c10240bd822e2c3c1cc87a10e22462c00a865b12ae21d412080910a6e0a741588025289a3df405e86df0e8e0a4c1d381871c55081613a80390785062e08b806b127e17a41ad85ce82f3091408b818b0b8e53f2096c5330ae5024608b8091040a04b489f8b0e825b05e40968015011d08160bc812d0317005432d417982f2024408b820503160db40268280831708142b2811701220c6c0be818a840b05e40db8205022e0dc400a8ede840b024408b870313dd06de286857103a6173457f417982f206dc2b280910e06045c2b8823f04b906de0bc8091022e06dc57d8b9f0e0644ec5a441b782f202443d080150a6e045c3bd85cb17722bfc38186df06e23ec457741798122045c09694cf161e05e46c0913f302905e658787a107325db44aa88fb0ae615bc6738178825b07e40964091802a199c585919f025a045c1078209000e0ce40db9453174a4bac3538205062e0b9c048835c836f00543338b0b1286444c5ac8117047e06dc4d5420f822e00540ddcb0b233e2f6c3ba935d16b104b600a812f041e07ec0968245022e0a0c12187750ef62e842e381ba8507005432d820f822e07ec11f812d002a083c8cf85650e06097615d85ab128d083e0968015022e07ec1078243047e0dc46188943222609145ac91af1355090e1b88c311286437c12297fb2e9a2d4a107c12d084e15942ee81170fc61d240fd823f002a467c38182452e9a255c48b91f9063610fc2db845713c907ee12281bd8dca15c2096c1bd025a2c3a0dec1bd048a005408b81fb013e08420fdc015022e07ec1d9820883f72d5428f8bda825b06f400a81170ae22bcc583812d0766194a0dec245002a045c3db865b025e05fc8d341bb850235420dbc01523490476122919f0b8e160c08e85ae82f32c3c1cc89e52a16254c8ce90f104860c6a026c3530575005629b8117002a01340bc92b1161e01ac1cb9839057505e60268015022e05e41228527161e0aec5aa89df053e01ac5798385000e0efc224860702fa17cc9ee41798cca013608b8b0f002a05e436f83930a6e06ec02692b12ce601aa026c2c1072604ec58781b7008a2eec0be85f3009906ee08b801505820e4c09d8179161e1b7c3d487e30eea0e241c1935d05e601ac57f836b08920f8c12241b78dbe14dc00c80f3048a277c03592b10b161dd42be82f305263e2a0bdc38503a505e60bc8116802b045c00a82bb02f30b041c98b0f04820c6c2d585f3080a25440de843d087e06dc05e836d13ca39fc1224015961e09741898245041e1c5c36085a10e2e09143f38537022e00542ec85fd0be64d7c5c4833b176e2bfc1b88346802b091410787170d82027c08b839704821f9c026817d02f605e44d089a517761dd42938015129e4ed4a05836b15fe01ac39f82a9050624e42e48872802b04ec3d482c1072e1f8c45088a5245a13fc42993ad063207ec1468327002a12240dd404d84824d640de88a1245a01349d6431384ba091408b839704822d4c5dc817d0be6) (ReplayFast.packedGroup 6 0x461d78025200200440b9817113ea189484a4171a002425c23d819f02e100461d78025002205ce7c090013062063cb1b8fc880230ebc1d58007004a400406b817b0386215490f817304b240ac117825110b200d402293c7074e29b495f965726aa413401694d503160044122418b829237a493985610ad242443b891910c9642620bdcfc1278e532a0b9d553014e3f240448171ac6e3ae20b0c16d0fc905369ff8eee803b007415c412f847618f208ec27500160f1207ec12f1d31037e06f87ab01e65e5206fc7ab10221c7c08e80fd01be0edc28440fd823a1eac408871f23f609d49c980fd0786086c55640fda86e03f206fc0f30016037c1e2411da7b61f9c18f80f323f1037e1db8783242102b656a8c49045a5e82054c38d000d01f6b4d80c480cf0394294937c8017002c0a6806706fa0472033c067001605345b7807d03760e145eb919f1d2a2c3cc1c841080fb2dbc15881ba80cf002c0a6807d076a16bc919860e801702a4056802507560ed400584c700cd002e05680a9001502b61da83ab06f60df4056805307ea091458783a3301e423c4a9881f080615cc20382ba815b0df41bd807d0bb20eac012829d06d602b4188845d01be0e845a987030bba0aec0aad5f916a9037e06f8bd30aca2c14bc4942481bf2ac438185dd12ae244406f872c815b0df41bd807d0bb20ed41d58025053a117412280ad07421e8c4918953103e100c2b285dd00de037e25a8538815b0dac5a982bb0e061b7c3be816113a627a2054c07d01521edc0bf879707360d142ec83b50756009414e836b211e403c2ad94251222254c8788155015a1c8c381917702e2037c09a81ed216e05dc3dd834f0d6e642a06fc723211e056c6f9829d2f0627b482c86dd0092085c39687292dc2037c20f820310c6166440d40ad86d60a742ec83ab004a0e6c8078155284a254c40f8df3015a1d34a8f90eb0fde05dc36e89ed03d905561cd855b10ea09048868191052d02b6a12895321e21e5c1b58d830d5e0d2c35e823f2bf215941588334815305cc2b9839b076a0eac8478025201e056c0b9807d098e02a41228565015a0afc16182c1065e40d41358570815b17641b5839b0ab6244414e87450e060d344a9817721e2201c1a586b70e5a12d40aa9008815300941d583b5098e01f42ec836b0736156c6f8900f211e05cc0a6829d047e13a40568555038202a2056c39b2f3a1f048f7870312b602b2054c91110d61f7c1b5832d1126487c2b287030dc62dccb5c9087015102b649480ac82e705cc1cd807d0bb212140c58bc5167a5fe42e9817a831701f42ec839b090a0d14048841082e70e6c03e85d906d613944a9838682e30e140c58b0e82c31b7c1b58e1124221f643b9867d307e464cc85414d87560534b0e8156829b0eac0b087b31022352c8fa807d004a04d40a6824482c31f9c03e83ab004a09a4227827313d9055e15b802504d258dc062942d100d053603e87e70756009436386d30da21c7c4f681ed04e210bc07a8a59100904d6556956103d901f601283ab03420eac012807d037a287203ec3ab004a06ca00cc02f007600940b883ad1c224b640e493911aaa039407581350032091416e8b0f041a1c54b5481d9051e04741d18254803300ec01781710392039496c8265029a00642ae84ab08fe2e3a00cc14d00760064012802f075a4e440b881c901ca04d41328b5300fa055a0a6c03b005e0eb40b881c901ca3844ac88d5504ca156412285650d92174c56b8b7d0812263a09ad1fb041a0b72095c1a51f3d01f6430807d1b6102e616b8f251e2502b65e588f50a7500c64498332805f00bc01d8025003205c400a94e9082201d496c81c923724e44a2180cd01ca03ac9cd80b9075a2c3c018820729fe07d40568a450e763c42018cb0f002a1fa43c2939b0a1a00c401482cb29aa195c3e187710a4a3dbcac4820d1fea000478895fb1e8102e603a803b02e207240729391004a02e207ec02505b902e600a8d91218a3ec4a8a820701c101d601d89d880a328dc628403b807608ec00a404b836a3a1201dc23b009600ec1d6802f004a083c0f981c70c5a18c400c80511f6250ec05c8075163e03860b08b0e81731d0c4ed8b5317ae46d45d64051a87653a403581f3004a4fd47d882eb00a2553c98e83cb13b62d4c5eb83a12081014678c8e011b160694707404b80760eb4012820f038e5804a6d844480770094107802f003218c431681f329d250ec01d831700d63ec4003800115d6089c28a403b881a10d42168f0d00d62c3c003861f007615948068879160900ee0008f2501724c1c15082a32449006600c83b101e600e200cd8a701c227641db8051003205c4a00800101c200bc07e83b106421edc3e68339067e067404290e3042a1034216803b02e60d94095804b29b64ee417683cd043e42ec6a48f1b225642bc0a6865f077904aea1d80010e860c84148812b026a4c1c956831518aa316a0b9c08527264afc103867507f658c4aa486130b6205cc2ed85ed21710676072841105ba411c95f82428033038400c83b123f603f40b894010e860674b40871f286e09e409a419d81c2276209ad43b27262d4c1488c971ae63222095c21f216642ec78d8047066d03860ce8791076e05c4a0080fd07620144095813501c247ec6a59393286e0a42070d03301c104d644f93bb2726)) (q (ReplayFast.packedGroup 6 0x3a9c10b80251d32056c0098dc90756001c02283af00664f1c1d38e5b14da0b5cb2b8021005a48d476540339cc601749b84031805a595a010c03700124214768864d1d8a106428c93ca802700440128e9902b60024006801d045e0eac0038251055e09b47318e07257e3a9c10b80131d8e490c76593c71cb60b5c7d280632906161401840138022007495f8ea7042e09b470380251cc6094474c815b0756001c0078e5b05ae00247d28415081e063c768400fa78e003600e822f00220eac00383af004a012412882af04da09bc01092c50026065c01989ed001a398c4418f03257e089401a8047288e385403880fb029a003c763804f1d961084c3c404f82da438a007c0352312080441a800e80673724b1b82ce801b00840098197004a012415792c5003a09bc13682b104a20044a2383ab000e01141d789ed1cc63a2444192bf1c2a01c410b80fb029a03340738ecb1d8e085c01a804708261504027882b0019004e0128049055e4b14010801d04de09b415882510022511c11783ab000e01141d78dd7013a38c44f680351cc63a2474c8089014e20d44588843109a28847778033203a033480b80d7027a004c073901308262a3c1fb82170cba44a47f940e781ce128498040e7820609bc52e40d79bae14dc9998429028a4534bf240cd886a0582019c047044a4904a2890150cf2405a010c0251eae0074024826d1c3a035c01a8dcf04c209bc15882af04a20044a2383ab000e011496289ed001239d404480a7106a20e490f88ad10aa070c30b8021039e3db410b882b081a1f941d3834524923b740b684f90cda12540ce40218756001c0088025003a01241378dcf055e4b144f68e8904da38741288f5701ae39d404480a7106a210c0738021288e487c42a81c30c2e011406680332fca111c30840e781f2040cab28edc819b009400894471eae0074024826d1c3a035c128826f1b9e0abc96289ed1cea0224053921f10aa070c30b8839115a20d4004803505620eac0038045019a20ac20687e5074e0d149248edd02da13e424a866c8043009400894471eae0074024826d1c3a035c128826f1b9e0abc96289ed1cea0224053921f10aa070c30b88351d12002401a82b1008a0ebc014962f019a20ac20687e50c22128424a8ff50c1e4b040108172819b089410b8fa125823db2024c01d045e03346e781a5002203340738f6d042e01240128f5702f6387406b80351b9e511c00e8e750ff23a2407e88271aa6487c30b95dd089a062cb15906901ea3e843918431084a3e6c79987bb0d11062e12f8f5681eb03d483484ed0e6e1cc4245962f0f0e0d7cc1540fd808a0e9c0128e89019a3d5c0bd8e1d01ae0044a23801d06be062c90f88550386066c12f8dcf045e03d4b1582b901fa3e84398845b08363e4a0cdcf9b034213e20c5c0251d120d7c0668e7502f6387400e95dd089a066c0c580fd1f323e6c0d0d62b08423e820cdc0251cea03d4aef8b9681fb1fe46e7822f0572062c7cc891b0f0d039e95f801c819b007495f8011019a085c0128e150022033410b822520c6377400e822f01ce0ae4b2383ba819b0684023817b004a0044a23801d045e03f477e8bf7057236a406680f5032e220c5cb80350336189c0e1419ba88e215c42c92412bae3c0c0c7c64d1d8903f60128011003a0adc37580fd061e4afc6ee83bb1c2903f60d0804702f6009400894470756001c07d818f1cc6066c8ea81971106053401a84ef2aea3b2c07e84212c563c0a0cdc1a10756001c022838f053a2bcc1b985530a92065c0cd9409047a133a0c7c2b72c6e063c6ea83ba834305ec0128011288e007411783af1bae02740d081a581ce0ae437583ba8343009400e80110342085c95f8ff28343009471880351cc6068480a8e990112011c00e81a5203a06d420b81b2836b00d4413921f2b6e06ce3269010834b009480a8e311d32398c01a8011248220d477495dc8343011c00e822f00220eac00383af004a03d4b1582b9203a089407d8eef09de405c987842122c906762068dcf227a13d47ca845b081e3e4a0c5c41f082e3c0c3268f9280bb58ac02e417b804a536c0bd409da4aa142a00ec3ab004a02741d7818b06020bfc16397cb003a4f1c285401d87560ebc0c58301058a001c00e81cc83170044012809d1fde0eac00382d500d5027600883ab000e027416a806b07560ebc18082c502e105eeb1c8e8882e74bf4905409d813a407c0088fdd003a01141d38173056e05ec74d818b004a010400883ab000e4f1c0d0417b8e4601246ec963723ea536c87e80c51f7211d471b9039004e063c01a8f5f099248d481d41739dfa05cc74d80e72c6e03147dc8027031e05047af4173832e3d7c95981911f71027600e83ab22c600b40b894d52c6e3a6c04e8efd0282062a04ec3ab22c605c4a6a96371d3600b4114820d032e067c7af903d029249ccbe9401d80220eac00383af004a09440b883450906007404e817302f606740d0cef905ae11720ced3c70317065c7af417b800e0b5410e8375115221740f24173800e3a6c16a8375115221740b9944903965f2c753409d800e3fbc16a8375115221740b9944903965f2c7f9401d82e20ac415782ab07560314a6d801d013a46120b9c2d5043a077a0b8c045074d00461d780111c7e009480094db1d7206447e483af004a05cc0088ee51c7d) (q (ReplayFast.packedGroup 6 0x9141eb8b4d176e2eec3cc8324814b180446840a3a21e13c202bc25300ad028696a9794813b185c213409b8022497a04ac37b002d02363b5808c81130e8c2cf4085802254ca040c453072101b64cc8b0f173e0a8c15094c480bb54942da40458fc62c4a014c0450052127a022c045173d014e3738fd680930d140e381c508ba1ffc01c960f06f61f64352827a803b00741e34045ae421592014c029008a43dc0f488df131d01160148049008a43dc972823307d6014cc7b852d0b4a169c7cb887114f1014e2138564805343dc97282330052014c22b92b5042a15d2029c02925ca43dc119805d0d5a1c74220804900da15943e487e900a602a2036c02925ca43dc119805d256a02140b6857480bb00a402483eb25ca43dc37a808108661a44ba5878904ee099c0939143020a01b2014d2e50052017421a857480db0d9c2f4800680bb43dc01481e925ca08cc1f5878f00ba237c295816d079e225a02ed2e521ee08cc02e86ad005207a402280490f1e13040368095011219ac482801480db4b9487b82330d5a19741f5844d0a1a1ec433795550c16022486590c302424b742dc806c8053011402e804921ee4b9411983eb0f1e113428695632cfa00a4260809b0d5a197404e860b2196430c96e95551c5a01b204ec7b10e360c2204dd0f725ca08cc024938e805343dc972823300920174022938f21ee4b9411983eb0d5a00a4052816d110d00a687b92e5046607d401483eb061229e414484e301650176024804521ee4b94119805d254a130440c81f5005a4c6437996c080bb011497292e329621f5c02490f704660fac3c7805d1032022408081210206021405880950f5611ac30583d501d23eba04ac2990029022687b81e907d6249c99d890080c70e9406f405d809214342b2805d00c603b41b9845c80c70bac02e804908ba1594373805d21ee4b94119804903ea00b4aa78f4525c6045402281db0f1e1df40318089064222241724089a96219f404a860b179615943be86e721ea4184865894b1286198c330890721be2bbc0448da0812b1fa422985030d15018e2b2877d25c6012402292e50cfa018c481895326321bcc0448da123d2366a044c565011235dca488d70811320248ca8dbc80c71df4a89405da5c6012402292e50cfa1594029805d16ce32d46978c191a4a20243be821280bb4b8c08a8049008a4b9433e90f703b615943ee805d0dce08fc0318cd119ae338465f863f0e16202421f918e80c71b9c08a90f703b61df415f8c3480bb15945fd8c37184630a43be82bf05c6484c404405398220dbc1b88bfa809f43dc0f583eb0dea1e3c23989010c9e0b2428294dd0225012687b81eb25ca08cc1f586f50092263c296876b0a0a1b2c21a86f925e611c40778095042a02147cb85a72292093a024d0f703d64b94119878f0246049437c814f0515011687b92e504660fac37a878f008a1fa402482c521f207ac4b98b230f121ab47cb91ed111e10cca2c82db12260bf4480809306cd012602287e90a024b941f5878f00921ebc45f958d02d64bf2024c0450a0243dc972823307d61e3c0248531009e1da43da86ad0102221c8a1824706fa0d9a027c3eb0a021e3c024853100aa1fa4972931305321dc47fe80810596192433581e680931fa497c850121ee4b9411983eb0dea1e3c2c985971f2e02143da82990ee20b2c397935507fe079c99e80b10e3a52b4a7f8ced06b2028a022c43b1efa10ec97290f70f1e0fac024804f1f2e1ed43f38044809f14042988f7d0fce1ecc08340498a020fac87b8049009e1ebc17888be809f014c87c90f725ca08cc1f5878f0d5a223c17e804e80a7012487b90f90a021ed48b0804f8bc6001a024d0f925f21b541e4853707d611342868789080219746fb92dd1be9011628083eb0f1e263c78a9346807b04d450e403781fe0f52019cb49303a0aea018c5a10575004ea08813b057500460098011000a00940ab823b0c7a1384a67402189b6587400a4013a3f200460128011001602fc31e84e10e7200141da805301e6411c19585be8023004400282b5056e004c02182748027004c0028025100d0076002827480230044029800527c609d2009c0050026587401283c100220ac40358b0f2282001c104861f2a92595c1d182428027001400a8013003a46fc1b0882927110076002801100a60ad40128f8e80270014008801506c609d2008c2b100a60adc002802504ea05640508011031210ac00a852d2c3a045c00a82110079004601281590022132c00a4011800a09d40088025085e04da008c025017e266c31e400f9d6a0b5c143400d822e18740d7817f0b9d0016006801d008a0eac1d780052c6e29cc8fa8029004e026c1d393c702921fa453683672cae09bc230849d247d001600e800d075601141d78025002600c400283a700420e2ca5282612881001601283ab000e00440068045075e00149e383a709263bba002c3ab000e0044002811505ae01141d583af02a60e9a002c00d001e00149e38f26801f0044006801d24aa085c9e38f00800b004c0cf819101a200440ad83ab001a007400483af001e3b8c794810902e229b42da92730a6e3c8c20986250386354c91488590066001419180c113c100ce42b8859112a55a41988f210c9a3caa018cdd703222b5c6ea402182ce48d409980308027004400e800d24aa) (ReplayFast.packedGroup 6 0x40da004c0cb048e411c02182450fd2001c06b8275003a001400f91b92722000414a81a901be39b40758a7d001206cc0824009800211d41c0806b048e1fa400486fd2292040405c8e0a80130024adf86191266130c3928b4506da2e0c4c3811e81bf032c06f82748353536ca7f40d781960e04bf480d729b64ee406fc00529fd035e1c097e92f864f8c1239047008609140cf800504b60a5406b80df0dfa4394436849504624e8c7d3419f88d22ab206bc06b0ef20c84383824501ae2d649738579085d035e035877906421c1c12296e3085e15e4a4f947d25ce22745e84043848a0e0403580b3161e010c0cf97e927c6035c06495ff168e27945ca8b9103ca17447828b850af215d20cfc0b3161e032c122838100d609d400e800503f246e40cf80012bfe0a545a38b951e0a0c8c311909280872c3c065838100d6091c0b38191257e536c021819d8022032c0038001003a079c7a082d7284d010e06582470322536c0b380b307025fa49f182312706010c30887f8831b276c56d81a7260d055638186df02a904c69c494ce81c74b143fc80e329fd03f61dc8eb881970e14065409181220032065c37d0019023e1d382751d2a42dc84787b90f6e00341c2865b022e023c9ae880c817f180458780c107623b3c98a80cb2a5602da00bc005161e005c000829f15f20df412381f90312007c3fc932300a7528c9904017968e2e540028b0f00a601ac16281eb06f6005c020969d172202fc0d0822b0272007c1b38f1d06062be400380011e221b0c038825703623932029cb0f172a2d1c4f280050efa03f40c48af906e6014a07ecb47057a2e540028b0f071e0ec40c6895712aa241c91680fd026106365a38b9508ee02248dd8b91170e2a5c624418986fa007c00e4131972a1e8c1c7832107620c6409887f881fb2c3c38894db25be065c05f80730cfa03f45c6407393ca2be44e28b9080d33aac0d68e78804342e40d48ece801b045c03582bf001a027c010818d0efa0dbc034807307ad01a65dd8069177d01ce08b806b031a0dbc010800d002a172c0398b0f0b9a4b0c5c181f303122e540df8a82831b008400680828043003408b806b057e005409b82451a962c3c01085ab0636279415d858d0182170c1b68a930ade06742b34021801a005408b8137161e00841c7806b057e1df41b7940b0412228481b91f9110a234a041c09f0cb501a61cd8068801b00340358117002a061c041818d0b560c6c2b9835b2586467c1f482452372087410a860913ca067c25e8fcc831b01ac10981168107045c0358213030e00340358117002a16ac18d8083048a08740c682170411063618d8015022e01ac0068083048a178410e82110c22194c8fc9037140a4ad4c5040838f5e0fa401d81c7038a00e48cf92330faa1f6405e87030bf215bc3b9869b09f6159c3cf932c801b086c00a800d0b3601ac08b8637031a1ebc15f85d90c0600fc10f839b090a600418d81c312a6020c1aa856e843f467c5df8b830b96020c5d2400d8436005410f86050019087e10d83db0029003608b806b057e003474a865b0efa1b7c7df934d12865cdca779518843701ac08b821b0426087608b8187048a16ac34e831a843717640c38245022e01ac15f8015042a001c329836f0b56085c30e8777161d085e3f3860913ca070c58784bd0dfa03047f080db1d0908562ec8245022e01ac00a836b0422182410985ab13ca0c6c10a88cb21e24c5c1c982ba842b12f425c421393be2c3a108c5ef057e3d2c2d5834c841f0014000420d961e0a7c2b842038e061b7c88c835d0bb212d426984d92e8a150c4ab953725d507de97b81f6840306bc30841f9800a51aca7f41f3802203ec0ab40618e460182036c72300d900a612e802880ef01dc01441ed84fe00a2028c72300a102e639180b88043008401440d581aa00a20bcc1790051037606e802883d70ecc014409f813e00a204dc09b005107a615680288083010401441e78a0e00a20f2c7230609077e0fc802883b70c340144095812a00a200bc0170051021e043802883b30a9401441d7849a00a20e7c723060d07360eb8028839721dc01441c9879600a20e1c72307a5070614d8028837b1cfc0144085810a00a20ddc825005106d6aa080288023004401441b38e464eca0d7ce7b005106967028028834342f4014419f8e46353a0ced46d0051016602c802883373e740144197a40600a20c8d1f30051063e26f8028831749ac0144189b03600a20bdc7231df905ce3918bf682e323e4014416d91e200a20b5c8e30051059e532802882c31c8c4b7415b8e465e0a0acd3ed0051055e360802882a7136c014414faee600a20a2d259005104f61bc8028826f361c01441358e2600a2099ca570051049e883802882471c8cb5d4121ad5a00a208ad6a90051044eb2f8028820f587c01441058e4652ca081d2970051040639186ac81ff1a3401440fd8d2a00a207dc719005103de38b802881eb1bc401440ef8dde00a2076c6eb0051039e391872081bf1c8c27a40d78e4613ca068c4e10051033626b8028817f1d0c01440b389b60182054c0f7113a12d46b4867d09a101860308b0e814f0c8c2b940a1859614ba031c147029201e4294406180c6018422983a5014207cc22983a510261834030c02908a60e944d381f323f601ac0538567057615cc33f8060814f)))) (q (q (ReplayFast.packedGroup 6 0x3141b386d30b7a00c414081308043006401a93c7004a00841d88037075a06249be80272b7a279a01bc021006a0064029800c8043006401a802b00ce008201ac02b025642e400c83ad000e068c00c83b1212e00640128001006e057c00c8a670056088402380350116095c29a841d082650dc99290d0808f536c72640378032003c01d90d48063533c2338002805f0e941f4801480573f9c015802f159a3f62017c02b005a3f640258fe6805b019c00c402b80320eb41d88025001e071c0e2803b0c2e00ac3b48fe31f9200047f38633005a4f1c7a18047036214fc74294db00fa388c006803501b200dc24d8fe8805b001c7e4830309223b8a015c019075a0ec4012800f038e071401d86331fc63f24000800702be00ac01687bb1fd2078c1ea82331f763ee416a8057061e3d0c029806a805b08840af86170b7e11340688295001a0b4419988931136487c476923b1fb6118c71180d9254100ae0038fe30f6e19dc8ae8ee30a2e271a00dc7e70ed61d943f48019001e005401c803b0122006c2b683ef0056000c4e1802d1d2a3742016c7e9022e1f9c0d6988b02fa37b46f294f117761eec49d402b801e006400d87e9022e1f9c6f78dd30736622a00dc7e9002a00343f3803900760eb409c80ce80333894007863700323ebc007823b2735006600c83db001d006600c8639001d006600c800d132e00ac00d806301b61b1c007929d01d245ac17580051eee2c3c064829f0199006ea1487ca8033003c00c8635002a0b1406d86cd304d006600a96e90f22536c1c587cb003600141758f7704ae0dec205400f801e0064018400f805a00343c8800f005e0e2a016c019001e00b49cd80319f4e0912016d1f9258e00b41bd80cb016600641228ed700d600c435d83a9084e1994053847a806347e42868019001e4f1ca6d8fe7203639347948487319d00b60598031005a47e2018c019001e4e6c02f402d9046003c01793c7005a4c840b2810b258e00c45358589295d00c61b386cd0012208ca6a86c51b125bea016c01d0033003c9e39391004a46e40b1854b2092126401680b3009e0064a6a94ff03ea050408d810b07620d9c36986d9095e3124575806a8033003c8fc8019076e0eb4018878f03a9013e1bd8282805b003c01791f902c6152c9c8800d009e00940a38141005a042c997820b01c2014e1d883ad0271013e0278791278e2b542c49386809f1e4408c402f9bfa1f9c76b40298f224b64c5e9402801f02dc007800d23f200bc01492d9317a04940b78262805300bc05b91b9004a4e448fc8055031a00a4228806d15ce014c027406d8202068c9af80ac809f2b540d14029a3f2003c00680b7272246e401483b1004a063403683030ed2013c81b406d918239b418182ff0c9a0be202ac0b7005e00a401281a10336003c02a80ef206d015604383a6805302dc014827501ca5f0a017c0b7001e47e400c83ad0052114490e8014801f02dc007802f23f22b9c004939123720ec41d694d500aa62f4460806d29d224b481b406d9e1e161a02ac00f005e0eb400291f915ce1404bed944f06ce01540b498a125b206840b0818c80ab14049bb8236805f47e43e5802901ca1144c528fb726ee513c185400f805e003c00280551f5e3ddc20594db003653fc12b81fa80ab02cc017800f000a2b541d881a329b611444f3400f832600a400793b8805f01b48fc80550f9600a40178451237e14b448f83df206d01561bd800b01960eb41d4805480db47e441180c3000a0eb41d480cb06f6015605b800108f605240318147005a0fc403f820703ea4abc0358b0f05b20a3474d405383964ac4030800c806350ec08e402b8da61b649b782b3095100a601582d2801f01e40a384d48013026400485d901960014a7f94db001e091c00e802900a63eba014c381001e032c00e97e90012176499192c4801f032c00485d907f100260658099000a06a404c8005019653fc01480550132001406580090702091c007807b00fe02d43599143257e08c411980851c3e001458780cb070201ac00f98af000e02e407e400f813200a402a80050166032c0048381048e1fa4b4181851dca1b0c07c81110062003c01c93a31daa18f41fe8985099a074406886410c2a039c12d8ffb0cd6053424682951e061a0c036400f81965a0c10380290d863b9404c8005161e0e040358075003e003c545407581965a0c1c08099000a002402a80291dca1b0c0c2811100621bf405882071cc205dc58780b30c2e07844e894ef281a255c4888075081a13741f38fc72db6476421c81150c2a108c052823b05ee03040dc84bf025a395c0df88b31aa61b7c2918ad12e2d01d618b8e1e806302d4adf955e8053015404c8005019600241c0824706ce535405081a900ea024c01480b52fd200c2014c2cd0ede1da43b180cb0702091c3f486fd120a02c413e844307c2054433595a50852048c0e280290039024e065807b03de1aca03ac0cb29fd015604c8005019600240d480cb0126009c00280b32b8e03ac018803926423a22018c0cb048e0d9c1c087e90ed21d8c0358031299e16fc1918055027e46fcaac80751cc9015602a91011cc903ae7de95f481270014065809329fd02660658009048e443ca038d1d0132037e059820504ea00940cf40d780220812021c0250a1100260598b0f0086091c3f48009020e) (q (ReplayFast.packedGroup 6 0xfe017800b002a002410c837b06d600c40b9817b053a009401680610fd200fc8cf89e3017613345e8863d07ba1c742f89348807f002c00a80611f6200bc004821906f601ac3bc8031076a0dac14e80250bba39dc58787070c2e1ff41d1806f22ee2554807908f102a157c2d188fb065202aa018c02f0016005400482190bba2c3c0308001040a0a7c106836b1f62012a012c02f0016005403080251f620004102836b007d00be587800b002a018401781c5004a00e401d81c7000208143ec829f019619f434d8b0b160644c4579402f8016005403087e91f62411c134900f2172018c9a291df2c4e58dc08781110c7a1f0c6a4402d80160054030802d105e00c41b5802f000200fe0058015001217740308b0f0432014c106402f80620dac0168005076a0094005801500c220bc00485dd04d201540a1802e806300c4005801500c220bc01680091cee001c30f803f040a09d414e8025046a011425a93a30c7900fe381800b002a01840168e77105e1ff44ab8875006201ac004838f00e62c3ca0f805e8063002c00a802d001201841bd8b0f299200c4000829f006b017c5854031800a010a017c15b012d00b6005801500c200b4017939b0c2a00c2017c00b002a0184a5b402d961e002c00a8061105e00b43db81bf038a009401c803b038e50eca1b80010fb20a84151867d0d36390c02d8ab92962410c0288f1112ae241c89a80c1037201c4765884f1d8d00b601f85a50a1a002c00a80610fd22c3c290802d004a000414f81d30c2a0ff2016c78506ba446402389b11d11002e0058091005a002c3f480610d722742016cb0f00161edc01783a3005a001c0c180cb00d61df40ee97cd15e500b6005836b005a01acb418b0f074600d4002802504ea0cfc1b182432cae09840519637033d00d600587e90d722c3c017800b00c20dac016806b06e60bac123800121b647e4a678035047602bc05894db0d6618ec95f84231e82030416b8eb90072092201ac2eb29a2533a016c7e90f5e1e441628a6b2612200c125960e801700bc36f802d001200d400585f90b9a2c3c10c83a308ee5e442e5895706d601744888879053e235c03580012dc2001444f86e0801700b40048061005e2c2c026806b0c3e43d4003894b12222c3c01786df0e0e0a7c396800101a612d4097800a809b00b4004806116162f6c1bd8b59161e411c14f911100022f44002889e806b00b40048061005e2eec57f8bbf0dbe411c5a68b0f047a0a7c888842712822edc0548b88805b003408b802d009a00d4a7e402b8c0600aa01ac00d005a013422a8116805b045c6a5802d001a00d46a5802f0b8e073c87c8280805f0c6c02b8d4b00c2279408b8091005d015e02b806503060032032c7e900ae019435c91f880af467c02b865a80cb467c032861b00af15cc0968797001215c402b8b0e80cb166c3d7919f06364f5c31d809100d60aec0e184c50fd21e8ca0982bd029625542b78aa1017a1f5c37d405f802a00245838af3036e2bf4bc08afa80bb60540e9402f82fa00bc0164057af3e0e8c4ab82e110ea507c4f2405596b22d54bb082ba80a70a7c025d7911615011e315862f008e012c01380d48097061c025829d0c5e387c02980470096061c14e8341067e032c4388d0529fd014e023818700960a7431780531c3e0d0419f88ff10e2146a029c53d0095011e0c3804b0012011c027c53d05d5011e0c3804b053a18bc70f80952282011a025c00100965914317800500ba2ab2025c04b278e5914317820f1559012e10780f3030e591431784b50bb259ec0238aad021251c49b0804b06d6037a025c00900962efc8cf89d10b9a24b45c1404b8012177403787970f4605542b940478c56009c06881d7018e533a022c5dd00de187c003402f80c200bc00a803583020912017c061030e12f47f08b0f25be2a52016c02d005e01843f3803502fa011c07993cf07d2181431b838f0e3600c42bc85890bae011436f935101e101160be804b009e06542a280450aed013e2fb93e08097155c2ca858f008b13ec02240478b5200d201bc5c30add00d603081f1005e2e642bd8cf5005e2e6435f85370fce185c9e783e90c0a1c6c31b80310b1200d46238c8f13fe27f41b781fe806b1b7c0309787196100c63fc9315016d00be016857300c2061c00c860512f100b603080148057061c00c4027816604dc00a4019805600840d381ab004e006473a401b86d20eb41b34019803250dc00d8019001e00ec0668632804f00b401393c7001e006c00c802500760eb4029800d26fa042c08683670da6055c098401b8032006c006803100a6006401883ad0762006c012800f038a00ec0158021034e06ac73a80011f02001ca6d8e1d20a600bc08b801501223b740be808d2fb6023c5dd4031803600640158021035a069c0078f9101e600341688025278e000478d811700720814026817d211e032c3818aff0636088489d8064804f00ac01081ad0251006e00c8025005600840d580810036443c0138069161e0a7c58585f915fd009e00d8019005600840d681a700ce3e4200dc019075a003c0e381c5005600840d381ab0036009c9e38e7500fa1d8c3b482c52621009e00c83ad001e02040e3803b005600840d381ab004e39d403e944f1f61009e00c83b1001e00ec0128189075a02040e3802b00424df4013810b021a) (ReplayFast.packedGroup 5 0x740b8803b00161b9c58797911776272c0f98615003500765878001000a1fec0018015002e0dec03580110e220e8c00e83c503b6002c4e28bbb0b9a2dfc2e581f301ba2e8200ec0050e22000c00a801706d63eac3fd800106ae006430a81f329c257e40ef85be802f000400180051f5600543fd80d7071e2c3c8218711281a2554916801700820074035832103b6002c4e28baf283a2d5200bc0050006005400087fb01ae410c5878011037e008400c8177163e06e400b80cd0349008600081710016071c00287fb0006005400887e90c2a075c07d817900b22912009cfad0265002e001801500120baa001c00b07ae004c08b8001013e002c00287fb0056000c0be839b161e1d44232824102fa10fc3ab87ed22cd006e00485f90002008431b86332332580c068844b08dd004e0058001002600240dd83d68027002c00285f900020f5c1758b0f10f2004a005c0050002002c12281bb17761f6c0028001001609140dd8bbb00122bfc5a683a1161e1c444e2801383da01aa005cb4d0016045c04e80050bda504c4aa922d0742185c000801101ea0024123819702ce07ac04d94db257e2c3c035819d057a0c8419f83410ba62afc0fe8b7b0162063c0ec400b800a00041a2817f013e2eea002c001000a009c07b82450016003404f8117002a0f5c5dd8b4d0ba61dd4bf1935d16ee074c5cc8159037a140401481350369002e0598004800f00040088095027900165df800100220f5c2e689d1170603440cd92f280030004122800b13d2005403086650c1e00642da847c8003002c00a80610fd200b45878025000a000414f802f009e0df41238007233e2ecc5df8b59027617342e58b83174a4394a688785136258c495f94db1e21001e0058015004a0014000804f06fa001c587829f05460a840308fb1071e1c1c1a290430ffa25544ac922d11c2214c00d855f0b4650441bb831b0576004c53b84fd115222ac2a68413151e05d418e815d30fd006e587800b002a0094030800500020a7c017801b006207dc0194031801600b400a8061004a2c3c00280010036133402790e50e3a0df4b1892bf006a172c14f802f006207dc5ce4035969a2edc018d13103fa4aaa00dcb0f0e0e002c00a8025208600b40308fb10ffa256442980050002013c123829f005e00c45d38b4d16ee17545cc85a5040606fc01c90fb24fe05dc00d4031961e1c1c0058015004a410c01680611f621ff44aa800500020a7c01785cd094a2dd45a287850b4a080c27e8049038a00e40e3867105de2dea017c00b002a01840048034804b00b40058015005e0024012803102f605cc01f8275046a23fc6d4803d0c79))) (q (ReplayFast.packedGroup 4 0x2c8cf831b0bf2001c0bb8019001a183ca12800f12ad00460e6836c801f00245878001000600142b8814f0ace008c1b6833d0b510036000800702ee0064001831b0016467c0028571019a180ca08800d0d9a2c3c0448957001e159c011801306d9003e000801102790036001800b233e1e5c18d85f91002000c002857100121fa4000810706da1ba418d800702ee0034066800b233e255c43584e70ace533c07d80ed0f1e03fc0b6836b024d003600180050ae208f4587400780060c6c0008007001a091481b85c303160fac2b7400d8002004411d8603019a18f400c8b1f0349001e003806b0006002c8cf831b0bf250440cc82ba800f000c005919f063617e400480050ae2000404a800705762c3c2b391bb0382255a004c0030012002e00580b30029002e001800b1a962792005c00b0166045a005c00300020c6c1a2809f0ae62c3c15d80c10af62a4c2b780770acd00160008005028a0032004c0010105001612380090fd2000407a800502a600440d7820103761852002c00300020024089919f048e1fa407a8011019606440c4801f078607a405f89e48007002c00287fb0006183c0078015000216d42138011048e062406581912706038a005c003002a0004005816b0011005e0bb80188017000c0028fab002a1fec000801706d6) (q (ReplayFast.packedGroup 3 0x1c2b9800b233e0c6c2fc80090fd200142b88001161e0e8c007800d0c22040c2b388f512ae008c008400d801e000c12280070ae60c6c0068008801f000c18d82450016467c58783a306fe208400280010c1e003c2e2812106d900369638036800f000c005919f063617e43cb800713ca1c3c21f800d048a18442e189f3003215bc4aa895302ee23ec8ce85c10b6e13dc3a582de801b000c18d800713ca002c8cf879700020034bf9895712a6233c8ce800f161e4e8425a823b039218f2007c0030636279421f800b233e17e4a088615002e54c2006c003001600348cf40078006002c8cf8007001b0e8415d40078006) (ReplayFast.packedGroup 0 0x30002001c2b981df0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36715 : (runProg 6 (evenMask 217) (s36715,get4 s36715 0) p36715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h79 h87 h91 h96 h109 h114 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s36715 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3234 u64 64),(R (R Z7443 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z941,(R Z4226 u87 87),Z941,Z941⟩,⟨Z1808,(R Z5091 u91 91),Z1808,Z1808⟩,⟨(R u15 Z2421 15),Z6715,(R u15 Z2421 15),(R u15 Z2421 15)⟩⟩,⟨⟨(R u68 Z172 68),Z3563,(R (R Z7687 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1126,Z4478,Z1126,Z1126⟩,⟨Z1998,(R Z5270 u87 87),Z1998,Z1998⟩,⟨Z2672,Z6926,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z415 65),Z3784,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1336,(R (R Z4761 u14 14) u78 78),Z1336,Z1336⟩,⟨(R u121 Z2112 121),(R Z5470 u91 91),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u53 Z2807 53),(R (R Z7106 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z619,(R (R Z3994 u14 14) u78 78),Z619,Z619⟩,⟨Z1531,(R (R Z4847 u14 14) u78 78),Z1531,Z1531⟩,⟨Z2252,(R Z5764 u109 109),Z2252,Z2252⟩,⟨(R u121 Z2973 121),(R (R Z7247 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3337,Z7501,(R u65 Z25 65)⟩,⟨(R u4 Z987 4),Z4277,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1838 4),Z5139,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2463,Z6776,Z2463,Z2463⟩⟩,⟨⟨(R u65 Z219 65),Z3593,(R (R Z7753 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1189,Z4546,Z1189,Z1189⟩,⟨Z2020,(R (R Z5319 u91 91) u109 109),Z2020,Z2020⟩,⟨(R u114 Z2704 114),Z6964,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨Z470,Z3828,Z470,Z470⟩,⟨Z1394,(R (R (R Z4780 u14 14) u78 78) u87 87),Z1394,Z1394⟩,⟨Z2166,Z5528,Z2166,Z2166⟩,⟨(R Z2857 u87 87),(R (R Z7151 u64 64) u128 128),(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R u15 Z715 15),(R (R (R Z4017 u14 14) u78 78) u109 109),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u15 Z1572 15),(R (R Z4865 u14 14) u78 78),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2278,Z5813,Z2278,Z2278⟩,⟨(R u57 Z3011 57),(R (R Z7292 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3413,Z7575,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4322 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1900 117),(R Z5197 u87 87),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6847 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u15 Z301 15),Z3647,(R (R Z7811 u64 64) u128 128),(R u15 Z301 15)⟩,⟨(R u57 Z1248 57),Z4594,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2042,Z5371,Z2042,Z2042⟩,⟨(R u53 Z2732 53),Z7006,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3868,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 Z1439 96),(R (R Z4798 u14 14) u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2198,Z5582,Z2198,Z2198⟩,⟨(R Z2909 u128 128),Z7186,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4045 u14 14) u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z4884 u14 14) u78 78),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2321,(R (R Z6028 u64 64) u128 128),Z2321,Z2321⟩,⟨(R Z3075 u64 64),Z7340,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3495,(R (R Z7631 u64 64) u128 128),(R u4 Z151 4)⟩,⟨Z1103,(R Z4366 u91 91),Z1103,Z1103⟩,⟨Z1962,(R (R Z5220 u87 87) u91 91),Z1962,Z1962⟩,⟨Z2632,Z6904,Z2632,Z2632⟩⟩,⟨⟨(R u4 Z353 4),Z3719,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1312,Z4704,Z1312,Z1312⟩,⟨Z2070,Z5408,Z2070,Z2070⟩,⟨(R u53 Z2756 53),Z7065,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3935,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1495,(R (R Z4817 u14 14) u78 78),Z1495,Z1495⟩,⟨Z2228,Z5724,Z2228,Z2228⟩,⟨(R u121 Z2933 121),Z7215,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z887 u50 50),(R Z4189 u87 87),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u114 Z1744 114),(R (R Z5058 u87 87) u91 91),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u15 Z2405 15),(R (R Z6491 u64 64) u128 128),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7387 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3255,Z7455,(R u1 Z9 1)⟩,⟨(R Z966 u87 87),(R Z4242 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1816,(R Z5095 u91 91),Z1816,Z1816⟩,⟨Z2444,Z6733,Z2444,Z2444⟩⟩,⟨⟨(R u1 Z176 1),Z3570,Z7692,(R u1 Z176 1)⟩,⟨Z1132,Z4497,Z1132,Z1132⟩,⟨Z2004,(R Z5281 u87 87),Z2004,Z2004⟩,⟨Z2691,Z6934,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z424 65),Z3791,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1340,(R (R Z4766 u14 14) u78 78),Z1340,Z1340⟩,⟨(R u121 Z2125 121),(R Z5479 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2817 53),Z7118,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z4002 u14 14) u78 78),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1541 96),(R (R (R Z4851 u14 14) u78 78) u109 109),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2264,Z5784,Z2264,Z2264⟩,⟨(R u121 (R u114 Z2977 114) 121),Z7259,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3352,Z7516,(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),Z4286,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1854 68),Z5161,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2472,Z6781,Z2472,Z2472⟩⟩,⟨⟨(R Z250 u14 14),Z3601,(R (R Z7768 u64 64) u128 128),(R Z250 u14 14)⟩,⟨(R Z1208 u32 32),(R Z4558 u109 109),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2024,(R Z5326 u91 91),Z2024,Z2024⟩,⟨Z2709,Z6971,Z2709,Z2709⟩⟩,⟨⟨(R Z488 u78 78),Z3833,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1409,(R (R (R Z4784 u14 14) u78 78) u91 91),Z1409,Z1409⟩,⟨Z2178,Z5540,Z2178,Z2178⟩,⟨(R Z2881 u64 64),(R (R Z7171 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4024 u14 14) u78 78),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 Z1633 96),(R (R Z4869 u14 14) u78 78),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2282,(R Z5822 u109 109),Z2282,Z2282⟩,⟨(R u57 Z3015 57),Z7297,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3420,Z7579,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),(R Z4330 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1913 117),(R Z5203 u87 87),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u114 Z2600 114),(R (R Z6868 u64 64) u128 128),(R u114 Z2600 114),(R u114 Z2600 114)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z3680,(R (R Z7826 u64 64) u128 128),(R (R Z332 u79 79) u87 87)⟩,⟨(R u121 Z1271 121),Z4617,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2055,Z5378,Z2055,Z2055⟩,⟨(R u117 Z2739 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z3876,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1455,(R (R (R Z4803 u14 14) u78 78) u91 91),Z1455,Z1455⟩,⟨Z2212,(R Z5664 u109 109),Z2212,Z2212⟩,⟨(R u57 Z2916 57),Z7192,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4126,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u1 Z1663 1),(R (R Z4888 u14 14) u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u46 Z2353 46),(R (R Z6100 u64 64) u128 128),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3092,(R (R Z7352 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3528,Z7641,(R u68 Z160 68)⟩,⟨Z1110,Z4385,Z1110,Z1110⟩,⟨(R Z1971 u110 110),(R (R Z5227 u87 87) u109 109),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2639,Z6908,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z367 68),Z3727,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1316,Z4722,Z1316,Z1316⟩,⟨Z2076,Z5417,Z2076,Z2076⟩,⟨(R u53 Z2763 53),Z7072,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3970,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1499,(R (R Z4822 u14 14) u78 78),Z1499,Z1499⟩,⟨Z2234,(R Z5731 u109 109),Z2234,Z2234⟩,⟨(R u121 Z2938 121),Z7220,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u114 Z897 114),(R Z4200 u87 87),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u114 Z1752 114),(R Z5069 u87 87),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2409,(R (R Z6532 u64 64) u128 128),Z2409,Z2409⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7397 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3259 u128 128),(R (R Z7467 u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z970,(R Z4249 u87 87),Z970,Z970⟩,⟨(R u4 Z1825 4),Z5105,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2451 u79 79) u109 109),(R (R Z6747 u64 64) u128 128),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩⟩,⟨⟨(R u65 Z202 65),Z3579,(R (R Z7717 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1146,Z4509,Z1146,Z1146⟩,⟨Z2009,(R (R Z5288 u87 87) u109 109),Z2009,Z2009⟩,⟨(R u114 Z2695 114),Z6938,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u65 Z431 65),Z3799,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1352,(R (R (R Z4770 u14 14) u78 78) u87 87),Z1352,Z1352⟩,⟨Z2140,(R Z5492 u91 91),Z2140,Z2140⟩,⟨(R u53 Z2821 53),(R (R Z7127 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4006 u14 14) u78 78),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1564,(R (R Z4856 u14 14) u78 78),Z1564,Z1564⟩,⟨Z2269,(R Z5795 u109 109),Z2269,Z2269⟩,⟨(R u121 (R u114 Z2981 114) 121),(R (R Z7264 u64 64) u128 128),(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3359,(R (R Z7530 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),Z4302,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1862 68),(R Z5171 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2498,(R (R Z6792 u64 64) u128 128),Z2498,Z2498⟩⟩,⟨⟨Z270,Z3620,Z7782,Z270⟩,⟨(R u96 Z1223 96),Z4573,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2028,(R Z5332 u109 109),Z2028,Z2028⟩,⟨(R u53 Z2722 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z493,Z3841,Z493,Z493⟩,⟨(R Z1419 u32 32),(R (R Z4789 u14 14) u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2186,Z5556,Z2186,Z2186⟩,⟨Z2895,Z7176,Z2895,Z2895⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4036 u14 14) u78 78),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u96 Z1638 96),(R (R Z4874 u14 14) u78 78),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2289,(R Z5834 u109 109),Z2289,Z2289⟩,⟨(R u121 Z3036 121),Z7304,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3462,Z7589,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1076,(R (R Z4338 u91 91) u109 109),Z1076,Z1076⟩,⟨(R u46 Z1935 46),(R (R Z5208 u87 87) u91 91),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u114 Z2606 114),Z6884,(R u114 Z2606 114),(R u114 Z2606 114)⟩⟩,⟨⟨(R u4 Z339 4),Z3686,(R (R Z7841 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1288,(R Z4638 u109 109),Z1288,Z1288⟩,⟨Z2060,Z5386,Z2060,Z2060⟩,⟨(R u117 Z2744 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3881,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1472,(R (R (R Z4808 u14 14) u78 78) u91 91),Z1472,Z1472⟩,⟨Z2217,(R Z5684 u109 109),Z2217,Z2217⟩,⟨(R u57 Z2921 57),Z7197,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4150,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),(R (R Z4897 u14 14) u78 78),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u46 Z2360 46),Z6260,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R Z3099 u128 128),(R (R Z7361 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3538,(R (R Z7651 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1116,Z4394,Z1116,Z1116⟩,⟨(R Z1975 u110 110),(R Z5233 u87 87),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2649,Z6914,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z377 68),Z3735,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1322,(R (R Z4752 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2080,(R Z5447 u91 91),Z2080,Z2080⟩,⟨(R u117 Z2783 117),Z7083,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z3984 u14 14) u78 78) u87 87),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1509,(R (R Z4838 u14 14) u78 78),Z1509,Z1509⟩,⟨Z2238,Z5743,Z2238,Z2238⟩,⟨(R u121 (R Z2945 u113 113) 121),Z7229,(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u114 Z905 114),(R Z4210 u87 87),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨Z1771,Z5077,Z1771,Z1771⟩,⟨Z2413,(R (R Z6597 u64 64) u128 128),Z2413,Z2413⟩,⟨(R (R Z3205 u110 110) u128 128),Z7412,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,Z7486,(R u65 Z21 65)⟩,⟨(R u4 Z980 4),Z4266,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1833 4),Z5111,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u46 Z2455 46),Z6753,(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨(R u65 Z212 65),Z3586,(R (R Z7732 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1154,Z4526,Z1154,Z1154⟩,⟨Z2013,(R Z5305 u87 87),Z2013,Z2013⟩,⟨Z2699,(R (R Z6945 u64 64) u128 128),Z2699,Z2699⟩⟩,⟨⟨(R Z462 u14 14),Z3809,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1364,(R (R (R Z4775 u14 14) u78 78) u87 87),Z1364,Z1364⟩,⟨Z2151,(R Z5507 u91 91),Z2151,Z2151⟩,⟨(R u117 Z2835 117),Z7142,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4011 u14 14) u78 78),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1568,(R (R (R Z4860 u14 14) u78 78) u109 109),Z1568,Z1568⟩,⟨Z2273,Z5801,Z2273,Z2273⟩,⟨(R u57 Z3001 57),(R (R Z7282 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3378,(R (R Z7556 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),Z4310,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1871,Z5188,Z1871,Z1871⟩,⟨(R (R Z2504 u110 110) u128 128),Z6823,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R Z279 u78 78),Z3641,(R (R Z7795 u64 64) u128 128),(R Z279 u78 78)⟩,⟨(R Z1231 u87 87),Z4582,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2033,Z5339,Z2033,Z2033⟩,⟨(R u53 Z2726 53),(R (R Z6991 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u15 Z506 15),Z3860,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u96 Z1433 96),(R (R Z4794 u14 14) u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2191,(R Z5564 u109 109),Z2191,Z2191⟩,⟨Z2904,Z7180,Z2904,Z2904⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z4041 u14 14) u78 78),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u96 Z1646 96),(R (R (R Z4879 u14 14) u78 78) u109 109),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2293,Z5852,Z2293,Z2293⟩,⟨Z3068,(R (R Z7319 u64 64) u128 128),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3472,(R (R Z7604 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1093,(R Z4358 u91 91),Z1093,Z1093⟩,⟨Z1947,(R (R (R Z5214 u87 87) u91 91) u109 109),Z1947,Z1947⟩,⟨(R u114 (R Z2610 u113 113) 114),Z6898,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨(R u4 Z346 4),Z3696,(R (R Z7852 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1302,Z4694,Z1302,Z1302⟩,⟨Z2065,(R Z5394 u109 109),Z2065,Z2065⟩,⟨(R u117 Z2751 117),Z7048,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3885,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1479,(R (R (R Z4812 u14 14) u78 78) u91 91),Z1479,Z1479⟩,⟨Z2222,Z5708,Z2222,Z2222⟩,⟨(R u57 Z2928 57),Z7204,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4178,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1734,(R (R Z4901 u14 14) u78 78),Z1734,Z1734⟩,⟨Z2401,(R (R Z6400 u64 64) u128 128),Z2401,Z2401⟩,⟨(R Z3103 u128 128),(R (R Z7369 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3543,(R (R Z7672 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1120,Z4414,Z1120,Z1120⟩,⟨Z1982,(R Z5265 u87 87),Z1982,Z1982⟩,⟨(R Z2663 u113 113),Z6920,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨Z387,Z3741,Z387,Z387⟩,⟨Z1329,(R (R Z4757 u14 14) u78 78),Z1329,Z1329⟩,⟨(R u57 Z2086 57),(R Z5461 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2787 117),(R (R Z7094 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u15 Z611 15),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z4842 u14 14) u78 78),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2242,Z5750,Z2242,Z2242⟩,⟨(R u57 Z2950 57),Z7242,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z922,(R Z4217 u87 87),Z922,Z922⟩,⟨Z1790,Z5081,Z1790,Z1790⟩,⟨(R u15 Z2417 15),(R (R Z6669 u64 64) u128 128),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R Z3209 u110 110),(R (R Z7433 u64 64) u128 128),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3235 u64 64),Z7444,(R u1 Z5 1)⟩,⟨Z942,(R Z4237 u87 87),Z942,Z942⟩,⟨Z1813,(R Z5092 u91 91),Z1813,Z1813⟩,⟨Z2432,Z6716,Z2432,Z2432⟩⟩,⟨⟨(R u68 Z173 68),Z3564,Z7688,(R u68 Z173 68)⟩,⟨Z1127,(R Z4482 u109 109),Z1127,Z1127⟩,⟨Z2000,(R Z5275 u87 87),Z2000,Z2000⟩,⟨Z2683,Z6929,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z418 65),Z3786,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1337,(R (R Z4763 u14 14) u78 78),Z1337,Z1337⟩,⟨(R u121 Z2117 121),(R Z5474 u91 91),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u53 Z2808 53),Z7107,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z3995 u14 14) u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1533,(R (R Z4848 u14 14) u78 78),Z1533,Z1533⟩,⟨Z2254,(R Z5766 u109 109),Z2254,Z2254⟩,⟨(R u121 (R u114 Z2974 114) 121),Z7248,(R u121 (R u114 Z2974 114) 121),(R u121 (R u114 Z2974 114) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3339,Z7502,(R u65 Z26 65)⟩,⟨(R u4 Z989 4),(R Z4281 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1848 68),Z5144,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u46 Z2465 46),(R (R Z6778 u64 64) u128 128),(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨Z225,Z3594,(R (R Z7758 u64 64) u128 128),Z225⟩,⟨Z1192,Z4549,Z1192,Z1192⟩,⟨Z2021,(R Z5320 u91 91),Z2021,Z2021⟩,⟨(R u114 Z2705 114),Z6965,(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨Z476,Z3829,Z476,Z476⟩,⟨Z1398,(R (R (R Z4781 u14 14) u78 78) u87 87),Z1398,Z1398⟩,⟨Z2171,Z5535,Z2171,Z2171⟩,⟨Z2859,(R (R Z7157 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z716 15),(R (R (R Z4018 u14 14) u78 78) u109 109),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u15 Z1573 15),(R (R Z4866 u14 14) u78 78),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2279,Z5814,Z2279,Z2279⟩,⟨(R u57 Z3012 57),Z7294,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3415,Z7576,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4325 u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1903 117),(R Z5198 u87 87),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6853,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z304,Z3651,(R (R Z7816 u64 64) u128 128),Z304⟩,⟨(R u57 Z1253 57),Z4605,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2044,Z5372,Z2044,Z2044⟩,⟨(R u53 Z2735 53),(R (R Z7008 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z541 u79 79),Z3873,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1444 u91 91),(R (R (R Z4799 u14 14) u78 78) u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2204,Z5586,Z2204,Z2204⟩,⟨(R Z2910 u128 128),(R (R Z7187 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4046 u14 14) u78 78),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z4885 u14 14) u78 78),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u46 Z2349 46),Z6033,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3086,(R (R Z7342 u64 64) u128 128),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3498,(R (R Z7632 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1105,Z4374,Z1105,Z1105⟩,⟨Z1963,(R Z5224 u87 87),Z1963,Z1963⟩,⟨Z2633,Z6905,Z2633,Z2633⟩⟩,⟨⟨(R u68 Z361 68),Z3721,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1313,Z4706,Z1313,Z1313⟩,⟨Z2071,Z5410,Z2071,Z2071⟩,⟨(R u53 Z2757 53),(R (R Z7067 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z577 68),(R Z3942 u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1496,(R (R (R Z4818 u14 14) u78 78) u109 109),Z1496,Z1496⟩,⟨Z2230,(R Z5725 u109 109),Z2230,Z2230⟩,⟨(R u121 Z2934 121),Z7216,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z888 u50 50),(R Z4190 u87 87),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u114 Z1746 114),(R Z5059 u87 87),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2406,(R (R Z6492 u64 64) u128 128),Z2406,Z2406⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7391 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3256,Z7456,(R u1 Z11 1)⟩,⟨(R Z967 u91 91),(R Z4244 u87 87),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1817,(R Z5097 u91 91),Z1817,Z1817⟩,⟨(R Z2448 u109 109),Z6734,(R Z2448 u109 109),(R Z2448 u109 109)⟩⟩,⟨⟨(R u1 Z180 1),Z3574,(R (R Z7696 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1134,Z4498,Z1134,Z1134⟩,⟨Z2005,(R Z5283 u87 87),Z2005,Z2005⟩,⟨(R Z2692 u50 50),Z6935,(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨(R u65 Z427 65),Z3792,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1346,(R (R Z4767 u14 14) u78 78),Z1346,Z1346⟩,⟨(R Z2131 u109 109),(R (R Z5481 u91 91) u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u53 Z2818 53),Z7119,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4003 u14 14) u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1544,(R (R Z4852 u14 14) u78 78),Z1544,Z1544⟩,⟨Z2266,(R Z5789 u109 109),Z2266,Z2266⟩,⟨(R u121 Z2978 121),Z7260,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3353,(R (R Z7521 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),Z4296,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1857 68),(R Z5165 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2485,Z6782,Z2485,Z2485⟩⟩,⟨⟨(R Z253 u14 14),Z3602,(R (R Z7775 u64 64) u128 128),(R Z253 u14 14)⟩,⟨(R u96 Z1219 96),Z4562,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2025,Z5328,Z2025,Z2025⟩,⟨Z2710,Z6973,Z2710,Z2710⟩⟩,⟨⟨Z490,Z3835,Z490,Z490⟩,⟨(R Z1415 u32 32),(R (R Z4785 u14 14) u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2183 u110 110),Z5544,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2882,(R (R Z7172 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4029 u14 14) u78 78),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u96 Z1634 96),(R (R Z4871 u14 14) u78 78),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2284,(R Z5828 u109 109),Z2284,Z2284⟩,⟨(R u121 Z3026 121),Z7298,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3422,Z7586,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4333 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1919 u109 109),(R Z5205 u87 87),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u114 Z2601 114),(R (R Z6873 u64 64) u128 128),(R u114 Z2601 114),(R u114 Z2601 114)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z3682,(R (R Z7831 u64 64) u128 128),(R (R Z333 u79 79) u87 87)⟩,⟨(R u121 Z1279 121),(R Z4622 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2056,Z5380,Z2056,Z2056⟩,⟨(R u117 Z2740 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z546,Z3877,Z546,Z546⟩,⟨Z1469,(R (R (R Z4804 u14 14) u78 78) u91 91),Z1469,Z1469⟩,⟨Z2214,Z5665,Z2214,Z2214⟩,⟨(R u57 Z2917 57),Z7193,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z811,(R Z4130 u91 91),Z811,Z811⟩,⟨(R u65 Z1689 65),(R (R Z4894 u14 14) u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u46 Z2354 46),Z6221,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3093,Z7353,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3531,(R (R Z7642 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1113,Z4386,Z1113,Z1113⟩,⟨(R Z1972 u110 110),(R Z5228 u87 87),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2645,Z6909,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z371 68),Z3729,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1317,Z4727,Z1317,Z1317⟩,⟨Z2077,(R Z5424 u91 91),Z2077,Z2077⟩,⟨(R u117 (R u114 Z2780 114) 117),Z7077,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z3978 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1500,(R (R Z4823 u14 14) u78 78),Z1500,Z1500⟩,⟨Z2235,Z5734,Z2235,Z2235⟩,⟨(R u121 Z2940 121),Z7224,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u114 Z899 114),(R Z4205 u87 87),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u114 Z1755 114),(R Z5070 u87 87),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u15 Z2410 15),(R (R Z6568 u64 64) u128 128),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3158,Z7400,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3260 u128 128),(R (R Z7473 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u4 Z973 4),(R Z4250 u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1827 4),Z5106,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2452 u79 79),Z6748,(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨(R u65 Z206 65),Z3582,(R (R Z7722 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1150,Z4513,Z1150,Z1150⟩,⟨Z2010,(R (R Z5290 u87 87) u109 109),Z2010,Z2010⟩,⟨(R u114 Z2696 114),Z6940,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨Z436,Z3801,Z436,Z436⟩,⟨Z1355,(R (R (R Z4772 u14 14) u78 78) u87 87),Z1355,Z1355⟩,⟨Z2145,(R Z5493 u91 91),Z2145,Z2145⟩,⟨(R u53 Z2822 53),Z7128,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4008 u14 14) u78 78),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u15 Z1565 15),(R (R Z4857 u14 14) u78 78),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2270,Z5797,Z2270,Z2270⟩,⟨(R u121 Z2982 121),(R (R Z7271 u64 64) u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3373,Z7536,(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),Z4303,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1863 68),Z5174,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6800,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R Z275 u78 78),Z3633,(R (R Z7786 u64 64) u128 128),(R Z275 u78 78)⟩,⟨Z1224,Z4574,Z1224,Z1224⟩,⟨Z2029,Z5333,Z2029,Z2029⟩,⟨(R u53 Z2723 53),Z6983,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u15 Z494 15),Z3854,(R u15 Z494 15),(R u15 Z494 15)⟩,⟨(R Z1420 u32 32),(R (R Z4790 u14 14) u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2187 u110 110),Z5557,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z2897,Z7177,Z2897,Z2897⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z4037 u14 14) u78 78),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u96 Z1640 96),(R (R Z4875 u14 14) u78 78),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2290,(R Z5835 u109 109),Z2290,Z2290⟩,⟨(R u121 Z3037 121),Z7305,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3465,Z7594,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1087,(R Z4342 u91 91),Z1087,Z1087⟩,⟨Z1937,(R (R Z5211 u87 87) u91 91),Z1937,Z1937⟩,⟨(R u114 (R Z2607 u113 113) 114),Z6885,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨(R u4 Z340 4),Z3690,(R (R Z7842 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1294,(R Z4642 u109 109),Z1294,Z1294⟩,⟨Z2061,(R Z5390 u109 109),Z2061,Z2061⟩,⟨(R u117 Z2745 117),Z7037,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3882,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1473,(R (R (R Z4809 u14 14) u78 78) u91 91),Z1473,Z1473⟩,⟨Z2219,(R Z5685 u109 109),Z2219,Z2219⟩,⟨(R u57 Z2922 57),Z7199,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4158 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),(R (R Z4898 u14 14) u78 78),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u46 Z2362 46),Z6284,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R Z3100 u128 128),Z7364,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3539,Z7657,(R u68 Z165 68)⟩,⟨Z1117,Z4402,Z1117,Z1117⟩,⟨(R Z1976 u110 110),(R Z5234 u87 87),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2659,Z6915,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z378 68),Z3737,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1325,(R (R (R Z4753 u14 14) u78 78) u91 91),Z1325,Z1325⟩,⟨Z2081,(R Z5454 u91 91),Z2081,Z2081⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7086,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z3986 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1518,(R (R Z4839 u14 14) u78 78),Z1518,Z1518⟩,⟨Z2239,Z5744,Z2239,Z2239⟩,⟨Z2946,Z7235,Z2946,Z2946⟩⟩,⟨⟨(R u114 Z908 114),(R Z4213 u87 87),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1782,Z5078,Z1782,Z1782⟩,⟨(R u15 Z2414 15),(R (R Z6600 u64 64) u128 128),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R Z3206 u128 128),(R (R Z7422 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3323,(R (R Z7487 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),Z4269,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1834 4),Z5113,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u46 Z2458 46),Z6761,(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u65 Z213 65),Z3587,Z7738,(R u65 Z213 65)⟩,⟨Z1155,Z4537,Z1155,Z1155⟩,⟨Z2014,(R Z5308 u87 87),Z2014,Z2014⟩,⟨Z2700,(R (R Z6958 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨Z464,Z3823,Z464,Z464⟩,⟨Z1365,(R (R (R (R Z4776 u14 14) u78 78) u87 87) u109 109),Z1365,Z1365⟩,⟨(R u46 Z2154 46),(R Z5508 u91 91),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u117 Z2843 117),(R (R Z7144 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4012 u14 14) u78 78),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u15 Z1569 15),(R (R Z4861 u14 14) u78 78),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2274,Z5807,Z2274,Z2274⟩,⟨(R u57 Z3002 57),(R (R Z7286 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3380,(R (R Z7560 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1018,(R Z4314 u91 91),Z1018,Z1018⟩,⟨(R u53 Z1874 53),Z5192,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2505 u128 128),(R (R Z6828 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R Z280 u78 78),Z3642,(R (R Z7796 u64 64) u128 128),(R Z280 u78 78)⟩,⟨Z1235,Z4583,Z1235,Z1235⟩,⟨Z2036,Z5363,Z2036,Z2036⟩,⟨(R u53 Z2728 53),Z6998,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u15 Z512 15),Z3861,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1435,(R (R Z4795 u14 14) u78 78),Z1435,Z1435⟩,⟨Z2193,Z5568,Z2193,Z2193⟩,⟨(R Z2906 u128 128),Z7181,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4042 u14 14) u78 78),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u96 Z1649 96),(R (R (R Z4880 u14 14) u78 78) u109 109),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2294,Z5864,Z2294,Z2294⟩,⟨Z3072,(R (R Z7331 u64 64) u128 128),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3489,(R (R Z7617 u64 64) u128 128),(R u4 Z148 4)⟩,⟨Z1098,(R Z4361 u91 91),Z1098,Z1098⟩,⟨Z1951,(R (R Z5215 u87 87) u91 91),Z1951,Z1951⟩,⟨(R u114 (R Z2611 u113 113) 114),(R (R Z6900 u64 64) u128 128),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨(R u4 Z347 4),Z3707,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1305,Z4698,Z1305,Z1305⟩,⟨Z2066,(R Z5395 u109 109),Z2066,Z2066⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7050,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3886,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1484,(R (R Z4814 u14 14) u78 78),Z1484,Z1484⟩,⟨Z2223,Z5715,Z2223,Z2223⟩,⟨(R u57 Z2929 57),Z7205,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z864,Z4182,Z864,Z864⟩,⟨(R Z1736 u50 50),(R (R Z4902 u14 14) u78 78),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2402,Z6425,Z2402,Z2402⟩,⟨(R Z3104 u128 128),(R (R Z7376 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3546,(R (R Z7677 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1123,Z4473,Z1123,Z1123⟩,⟨Z1984,(R Z5266 u87 87),Z1984,Z1984⟩,⟨(R Z2665 u113 113),Z6921,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u1 Z389 1),Z3749,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1330,(R (R Z4758 u14 14) u78 78),Z1330,Z1330⟩,⟨(R u57 Z2089 57),(R Z5462 u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2788 117),Z7097,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u15 Z613 15),(R (R (R Z3991 u14 14) u78 78) u91 91),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u96 Z1527 96),(R (R Z4844 u14 14) u78 78),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2245,Z5752,Z2245,Z2245⟩,⟨(R u57 Z2952 57),Z7243,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z928,(R Z4218 u87 87),Z928,Z928⟩,⟨Z1797,Z5084,Z1797,Z1797⟩,⟨Z2418,(R (R Z6685 u64 64) u128 128),Z2418,Z2418⟩,⟨Z3211,Z7434,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3237,Z7450,(R u1 Z7 1)⟩,⟨Z947,(R Z4238 u87 87),Z947,Z947⟩,⟨Z1814,(R Z5093 u91 91),Z1814,Z1814⟩,⟨Z2433,Z6719,Z2433,Z2433⟩⟩,⟨⟨(R u68 Z174 68),Z3566,Z7689,(R u68 Z174 68)⟩,⟨Z1128,Z4486,Z1128,Z1128⟩,⟨Z2001,(R (R Z5277 u87 87) u109 109),Z2001,Z2001⟩,⟨Z2684,(R (R Z6931 u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z421 65),Z3787,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1338,(R (R Z4764 u14 14) u78 78),Z1338,Z1338⟩,⟨(R u121 Z2119 121),(R Z5476 u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u53 Z2809 53),Z7108,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z3996 u14 14) u78 78),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1537 96),(R (R Z4849 u14 14) u78 78),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2256,Z5772,Z2256,Z2256⟩,⟨(R u121 Z2975 121),Z7254,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3341,(R (R Z7511 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),(R Z4282 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1851 68),Z5145,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u46 Z2467 46),Z6779,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨Z228,Z3595,(R (R Z7762 u64 64) u128 128),Z228⟩,⟨(R Z1203 u32 32),Z4553,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2022,(R Z5322 u91 91),Z2022,Z2022⟩,⟨(R u114 Z2706 114),Z6968,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z482,Z3830,Z482,Z482⟩,⟨Z1403,(R (R (R Z4782 u14 14) u78 78) u87 87),Z1403,Z1403⟩,⟨Z2176,Z5538,Z2176,Z2176⟩,⟨Z2878,(R (R Z7162 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z717 15),(R (R (R Z4019 u14 14) u78 78) u109 109),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 Z1583 96),(R (R Z4867 u14 14) u78 78),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2280,(R Z5819 u109 109),Z2280,Z2280⟩,⟨(R u57 Z3013 57),Z7295,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3417,(R (R Z7577 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4326 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1907 117),(R Z5199 u87 87),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u114 Z2598 114),(R (R Z6855 u64 64) u128 128),(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3671,(R (R Z7817 u64 64) u128 128),(R (R Z328 u79 79) u87 87)⟩,⟨(R u121 Z1268 121),Z4606,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2046,Z5373,Z2046,Z2046⟩,⟨(R u53 Z2736 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z543 u91 91),Z3874,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1447,(R (R (R Z4801 u14 14) u78 78) u91 91),Z1447,Z1447⟩,⟨Z2207,Z5658,Z2207,Z2207⟩,⟨(R Z2911 u128 128),Z7190,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4048 u14 14) u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z4886 u14 14) u78 78),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u46 Z2350 46),Z6077,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3087,Z7350,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3505,Z7633,(R u4 Z158 4)⟩,⟨Z1107,Z4378,Z1107,Z1107⟩,⟨Z1966,(R Z5225 u87 87),Z1966,Z1966⟩,⟨Z2634,Z6906,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z365 68),Z3722,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1314,Z4714,Z1314,Z1314⟩,⟨Z2072,Z5411,Z2072,Z2072⟩,⟨(R u53 Z2761 53),Z7068,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3958,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1497,(R (R Z4819 u14 14) u78 78),Z1497,Z1497⟩,⟨Z2232,(R Z5728 u109 109),Z2232,Z2232⟩,⟨(R u121 Z2935 121),Z7217,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z890 u50 50),(R (R Z4194 u87 87) u91 91),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨Z1749,(R Z5062 u87 87),Z1749,Z1749⟩,⟨Z2407,Z6500,Z2407,Z2407⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7395,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3257,Z7458,(R u1 Z12 1)⟩,⟨(R (R Z968 u87 87) u91 91),(R Z4246 u87 87),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1818,Z5103,Z1818,Z1818⟩,⟨(R (R Z2449 u79 79) u109 109),Z6742,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩⟩,⟨⟨(R u1 Z181 1),Z3575,Z7702,(R u1 Z181 1)⟩,⟨Z1135,Z4502,Z1135,Z1135⟩,⟨Z2007,(R (R Z5285 u87 87) u109 109),Z2007,Z2007⟩,⟨(R u114 Z2693 114),Z6936,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u65 Z428 65),Z3794,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1347,(R (R (R Z4768 u14 14) u78 78) u87 87),Z1347,Z1347⟩,⟨Z2136,(R (R Z5485 u91 91) u109 109),Z2136,Z2136⟩,⟨(R u53 Z2819 53),Z7122,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4004 u14 14) u78 78),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R Z1551 u78 78),(R (R Z4854 u14 14) u78 78),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2267,(R Z5792 u109 109),Z2267,Z2267⟩,⟨(R u121 Z2979 121),Z7262,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3355,Z7522,(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),Z4297,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1859 68),(R Z5168 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2487,Z6787,Z2487,Z2487⟩⟩,⟨⟨(R Z254 u14 14),Z3603,Z7779,(R Z254 u14 14)⟩,⟨Z1221,Z4570,Z1221,Z1221⟩,⟨Z2026,Z5329,Z2026,Z2026⟩,⟨Z2717,Z6976,Z2717,Z2717⟩⟩,⟨⟨(R Z491 u78 78),Z3837,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1417 u32 32),(R (R Z4787 u14 14) u78 78),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R Z2184 u110 110),Z5547,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R Z2883 u64 64),Z7173,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4032 u14 14) u78 78),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u96 Z1635 96),(R (R Z4872 u14 14) u78 78),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2285,(R Z5830 u109 109),Z2285,Z2285⟩,⟨(R u121 Z3027 121),Z7299,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3425,(R (R Z7587 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4334 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1924,(R Z5206 u87 87),Z1924,Z1924⟩,⟨(R u114 Z2602 114),(R (R Z6882 u64 64) u128 128),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z334,Z3683,(R (R Z7832 u64 64) u128 128),Z334⟩,⟨(R u121 Z1280 121),(R Z4633 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2058,Z5381,Z2058,Z2058⟩,⟨(R u117 Z2741 117),Z7034,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3879,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1470,(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),Z1470,Z1470⟩,⟨Z2215,Z5670,Z2215,Z2215⟩,⟨(R u57 Z2918 57),Z7194,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4134,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R (R Z4895 u14 14) u78 78),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u46 Z2356 46),(R (R Z6229 u64 64) u128 128),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3094,Z7356,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3534,Z7644,(R u68 Z162 68)⟩,⟨Z1114,(R Z4390 u109 109),Z1114,Z1114⟩,⟨Z1973,(R Z5231 u87 87),Z1973,Z1973⟩,⟨Z2646,Z6910,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z372 68),Z3732,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1319,Z4730,Z1319,Z1319⟩,⟨Z2078,(R Z5430 u91 91),Z2078,Z2078⟩,⟨(R u117 Z2781 117),Z7079,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z3980 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1505,(R (R Z4824 u14 14) u78 78),Z1505,Z1505⟩,⟨Z2236,Z5736,Z2236,Z2236⟩,⟨(R u121 Z2941 121),(R (R Z7226 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z901,(R Z4206 u87 87),Z901,Z901⟩,⟨Z1760,(R Z5071 u87 87),Z1760,Z1760⟩,⟨(R u15 Z2411 15),Z6584,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u46 Z3178 46),Z7401,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3261 u128 128),(R (R Z7478 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R Z4254 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1828 4),(R Z5107 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2453 u79 79) u109 109),Z6749,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩⟩,⟨⟨(R u65 Z207 65),Z3583,(R (R Z7726 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1151,(R Z4521 u109 109),Z1151,Z1151⟩,⟨Z2011,(R Z5296 u87 87),Z2011,Z2011⟩,⟨Z2697,Z6943,Z2697,Z2697⟩⟩,⟨⟨Z440,Z3803,Z440,Z440⟩,⟨Z1358,(R (R (R Z4773 u14 14) u78 78) u87 87),Z1358,Z1358⟩,⟨(R u46 Z2147 46),(R Z5501 u91 91),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u117 Z2833 117),Z7131,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4009 u14 14) u78 78),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1566,(R (R Z4858 u14 14) u78 78),Z1566,Z1566⟩,⟨Z2271,Z5798,Z2271,Z2271⟩,⟨Z2999,(R (R Z7277 u64 64) u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3375,(R (R Z7538 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),Z4306,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1864 68),Z5176,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2502 u110 110),Z6803,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R Z276 u78 78),Z3635,Z7788,(R Z276 u78 78)⟩,⟨(R u96 Z1226 96),Z4578,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2030,Z5336,Z2030,Z2030⟩,⟨(R u53 Z2724 53),Z6989,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u15 Z499 15),Z3858,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R u96 Z1431 96),(R (R (R Z4791 u14 14) u78 78) u109 109),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2188 u110 110),(R Z5559 u109 109),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z2898,Z7178,Z2898,Z2898⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4039 u14 14) u78 78),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u96 Z1643 96),(R (R (R Z4876 u14 14) u78 78) u109 109),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2291,(R Z5837 u109 109),Z2291,Z2291⟩,⟨(R u121 Z3039 121),(R (R Z7306 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3470,(R (R Z7596 u64 64) u128 128),(R u4 Z145 4)⟩,⟨Z1088,(R Z4353 u91 91),Z1088,Z1088⟩,⟨(R u46 Z1939 46),(R (R Z5212 u87 87) u91 91),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u114 (R Z2608 u113 113) 114),Z6886,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨(R u4 Z341 4),Z3691,(R (R Z7847 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1299,(R Z4645 u109 109),Z1299,Z1299⟩,⟨Z2062,(R Z5392 u109 109),Z2062,Z2062⟩,⟨(R u117 Z2749 117),Z7038,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3883,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1475,(R (R (R Z4810 u14 14) u78 78) u91 91),Z1475,Z1475⟩,⟨Z2220,Z5691,Z2220,Z2220⟩,⟨(R u57 Z2926 57),Z7200,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4162,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1706 u113 113),(R (R Z4899 u14 14) u78 78),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u46 Z2365 46),(R (R Z6292 u64 64) u128 128),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R Z3101 u128 128),Z7367,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3540,(R (R Z7659 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1118,Z4406,Z1118,Z1118⟩,⟨Z1977,(R Z5258 u87 87),Z1977,Z1977⟩,⟨(R Z2660 u113 113),(R (R Z6916 u64 64) u128 128),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u68 Z379 68),Z3738,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1326,(R (R Z4754 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2082,(R (R Z5456 u91 91) u109 109),Z2082,Z2082⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7088,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨Z595,(R (R Z3988 u14 14) u78 78),Z595,Z595⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z4840 u14 14) u78 78),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2240,Z5745,Z2240,Z2240⟩,⟨(R u57 Z2947 57),(R (R Z7237 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z911,(R Z4214 u87 87),Z911,Z911⟩,⟨Z1787,Z5079,Z1787,Z1787⟩,⟨Z2415,(R (R Z6628 u64 64) u128 128),Z2415,Z2415⟩,⟨(R (R Z3207 u110 110) u128 128),Z7428,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,(R (R Z7488 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u4 Z984 4),Z4274,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1836 4),Z5114,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2459,(R (R Z6763 u64 64) u128 128),Z2459,Z2459⟩⟩,⟨⟨(R u65 Z214 65),Z3589,(R (R Z7740 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1182,Z4538,Z1182,Z1182⟩,⟨Z2016,(R Z5311 u87 87),Z2016,Z2016⟩,⟨Z2701,Z6960,Z2701,Z2701⟩⟩,⟨⟨(R Z466 u14 14),Z3826,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1366,(R (R (R Z4777 u14 14) u78 78) u87 87),Z1366,Z1366⟩,⟨Z2160,Z5521,Z2160,Z2160⟩,⟨(R u117 Z2844 117),Z7145,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4013 u14 14) u78 78),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u15 Z1570 15),(R (R Z4863 u14 14) u78 78),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2275,Z5809,Z2275,Z2275⟩,⟨(R u57 Z3003 57),Z7290,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3382,(R (R Z7565 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4316 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1879 53),(R (R Z5193 u87 87) u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6836,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨Z281,Z3644,(R (R Z7802 u64 64) u128 128),Z281⟩,⟨(R u57 Z1239 57),Z4585,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2038,(R Z5365 u109 109),Z2038,Z2038⟩,⟨(R u53 Z2729 53),(R (R Z7000 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z517,Z3862,Z517,Z517⟩,⟨Z1436,(R (R Z4796 u14 14) u78 78),Z1436,Z1436⟩,⟨Z2194,Z5570,Z2194,Z2194⟩,⟨(R Z2907 u128 128),Z7182,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4043 u14 14) u78 78),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u96 Z1653 96),(R (R (R Z4881 u14 14) u78 78) u109 109),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u46 Z2299 46),Z5865,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R Z3073 u64 64),Z7332,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3491,(R (R Z7622 u64 64) u128 128),(R u4 Z149 4)⟩,⟨Z1099,(R Z4362 u91 91),Z1099,Z1099⟩,⟨Z1954,(R (R Z5217 u87 87) u91 91),Z1954,Z1954⟩,⟨Z2613,Z6901,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z351 4),Z3710,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1310,Z4700,Z1310,Z1310⟩,⟨Z2067,Z5398,Z2067,Z2067⟩,⟨Z2753,(R (R Z7052 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z564 4),(R Z3914 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1485,(R (R Z4815 u14 14) u78 78),Z1485,Z1485⟩,⟨Z2224,Z5721,Z2224,Z2224⟩,⟨(R u121 Z2930 121),Z7212,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z875,Z4185,Z875,Z875⟩,⟨(R Z1738 u50 50),(R (R Z4903 u14 14) u78 78),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2403,(R (R Z6448 u64 64) u128 128),Z2403,Z2403⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7380,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3548,(R (R Z7681 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1124,Z4474,Z1124,Z1124⟩,⟨Z1986,(R Z5267 u87 87),Z1986,Z1986⟩,⟨Z2666,Z6923,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z392 1),Z3756,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1331,(R (R Z4759 u14 14) u78 78),Z1331,Z1331⟩,⟨(R u57 Z2095 57),(R Z5463 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2789 117),Z7098,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u15 Z615 15),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 Z1528 96),(R (R Z4845 u14 14) u78 78),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2248,Z5759,Z2248,Z2248⟩,⟨(R u57 Z2953 57),Z7245,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z935,(R (R Z4221 u87 87) u109 109),Z935,Z935⟩,⟨Z1799,Z5087,Z1799,Z1799⟩,⟨(R u15 Z2419 15),(R (R Z6708 u64 64) u128 128),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R Z3232 u64 64),Z7439,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3254,(R (R Z7452 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z4239 u87 87),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1815,(R (R Z5094 u91 91) u109 109),Z1815,Z1815⟩,⟨Z2435,(R (R Z6730 u64 64) u128 128),Z2435,Z2435⟩⟩,⟨⟨Z175,Z3568,Z7691,Z175⟩,⟨Z1130,Z4494,Z1130,Z1130⟩,⟨Z2003,(R Z5278 u87 87),Z2003,Z2003⟩,⟨(R Z2690 u50 50),Z6933,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u65 Z422 65),Z3789,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1339,(R (R Z4765 u14 14) u78 78),Z1339,Z1339⟩,⟨(R u121 Z2123 121),(R Z5478 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2810 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z4001 u14 14) u78 78),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1539 96),(R (R Z4850 u14 14) u78 78),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2259,Z5781,Z2259,Z2259⟩,⟨(R u121 Z2976 121),(R (R Z7256 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3351,Z7513,(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R Z4283 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1853 68),Z5155,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u46 Z2469 46),Z6780,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R Z249 u14 14),Z3596,(R (R Z7767 u64 64) u128 128),(R Z249 u14 14)⟩,⟨(R Z1207 u32 32),(R Z4557 u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2023,(R Z5325 u91 91),Z2023,Z2023⟩,⟨(R u114 Z2707 114),(R (R Z6970 u64 64) u128 128),(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨(R Z487 u78 78),Z3832,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1404,(R (R (R Z4783 u14 14) u78 78) u87 87),Z1404,Z1404⟩,⟨Z2177,Z5539,Z2177,Z2177⟩,⟨(R Z2880 u64 64),(R (R Z7166 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 Z718 15),(R (R (R Z4020 u14 14) u78 78) u109 109),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z4868 u14 14) u78 78) u109 109),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2281,(R Z5821 u109 109),Z2281,Z2281⟩,⟨(R u57 Z3014 57),Z7296,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3418,Z7578,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4329 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1909 117),(R (R Z5200 u87 87) u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u114 Z2599 114),(R (R Z6862 u64 64) u128 128),(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R Z329 u79 79),Z3675,(R (R Z7822 u64 64) u128 128),(R Z329 u79 79)⟩,⟨(R u121 Z1270 121),Z4614,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2052,(R Z5374 u109 109),Z2052,Z2052⟩,⟨(R u117 Z2737 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z3875,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1450,(R (R (R Z4802 u14 14) u78 78) u91 91),Z1450,Z1450⟩,⟨Z2210,Z5660,Z2210,Z2210⟩,⟨(R u57 Z2914 57),Z7191,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4122 u87 87),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z4887 u14 14) u78 78),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u46 Z2351 46),(R (R Z6097 u64 64) u128 128),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3088,Z7351,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3527,Z7640,(R u68 Z159 68)⟩,⟨Z1108,Z4382,Z1108,Z1108⟩,⟨Z1969,(R Z5226 u87 87),Z1969,Z1969⟩,⟨Z2635,Z6907,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z366 68),Z3726,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1315,Z4717,Z1315,Z1315⟩,⟨Z2073,Z5415,Z2073,Z2073⟩,⟨(R u53 Z2762 53),Z7071,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3963,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1498,(R (R Z4821 u14 14) u78 78),Z1498,Z1498⟩,⟨Z2233,(R Z5730 u109 109),Z2233,Z2233⟩,⟨(R u121 Z2937 121),Z7218,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z895,(R Z4198 u87 87),Z895,Z895⟩,⟨(R u114 Z1750 114),(R Z5064 u87 87),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u15 Z2408 15),(R (R Z6529 u64 64) u128 128),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7396 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3258 u128 128),(R (R Z7460 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z4248 u87 87),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u4 Z1822 4),Z5104,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R Z2450 u79 79) u109 109),Z6745,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩⟩,⟨⟨(R u1 Z182 1),Z3577,(R (R Z7704 u64 64) u128 128),(R u1 Z182 1)⟩,⟨Z1137,Z4506,Z1137,Z1137⟩,⟨Z2008,(R (R Z5287 u87 87) u109 109),Z2008,Z2008⟩,⟨(R u114 Z2694 114),Z6937,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u65 Z430 65),Z3797,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1349,(R (R (R (R Z4769 u14 14) u78 78) u87 87) u91 91),Z1349,Z1349⟩,⟨(R u46 Z2137 46),(R (R Z5486 u91 91) u109 109),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u53 Z2820 53),Z7123,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4005 u14 14) u78 78),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1553,(R (R Z4855 u14 14) u78 78),Z1553,Z1553⟩,⟨Z2268,(R Z5794 u109 109),Z2268,Z2268⟩,⟨(R u121 (R u114 Z2980 114) 121),Z7263,(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3357,Z7525,(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),Z4298,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1860 68),(R Z5170 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2489,Z6790,Z2489,Z2489⟩⟩,⟨⟨Z264,Z3613,(R (R Z7781 u64 64) u128 128),Z264⟩,⟨(R u96 Z1222 96),Z4572,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2027,Z5330,Z2027,Z2027⟩,⟨(R u53 Z2721 53),Z6979,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z492 u78 78),Z3839,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1418,(R (R Z4788 u14 14) u78 78),Z1418,Z1418⟩,⟨(R Z2185 u110 110),Z5555,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z2892,Z7175,Z2892,Z2892⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4033 u14 14) u78 78),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 Z1637 96),(R (R Z4873 u14 14) u78 78),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2287,(R Z5833 u109 109),Z2287,Z2287⟩,⟨(R u121 Z3028 121),Z7301,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3427,Z7588,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1070 u87 87),(R (R Z4337 u91 91) u109 109),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1928,(R Z5207 u87 87),Z1928,Z1928⟩,⟨(R u114 Z2605 114),(R (R Z6883 u64 64) u128 128),(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u4 Z335 4),Z3684,(R (R Z7836 u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R Z1282 u91 91),(R Z4634 u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2059,(R Z5382 u109 109),Z2059,Z2059⟩,⟨(R u117 Z2743 117),(R (R Z7035 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3880,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1471,(R (R (R Z4806 u14 14) u78 78) u91 91),Z1471,Z1471⟩,⟨Z2216,(R Z5680 u109 109),Z2216,Z2216⟩,⟨(R u57 Z2920 57),Z7196,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4142,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),(R (R Z4896 u14 14) u78 78),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u46 Z2359 46),(R (R Z6232 u64 64) u128 128),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3098,Z7359,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3536,Z7649,(R u68 Z163 68)⟩,⟨Z1115,Z4393,Z1115,Z1115⟩,⟨(R Z1974 u110 110),(R Z5232 u87 87),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2647,Z6911,Z2647,Z2647⟩⟩,⟨⟨(R u68 Z373 68),Z3733,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1320,(R (R (R Z4751 u14 14) u78 78) u87 87),Z1320,Z1320⟩,⟨Z2079,(R Z5443 u91 91),Z2079,Z2079⟩,⟨(R u117 Z2782 117),(R (R Z7081 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z3982 u14 14) u78 78) u87 87),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1507,(R (R Z4825 u14 14) u78 78),Z1507,Z1507⟩,⟨Z2237,Z5737,Z2237,Z2237⟩,⟨(R u121 Z2944 121),Z7227,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u114 Z903 114),(R Z4209 u87 87),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1765,Z5074,Z1765,Z1765⟩,⟨Z2412,Z6592,Z2412,Z2412⟩,⟨(R Z3180 u64 64),(R (R Z7410 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3263,(R (R Z7482 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),Z4265,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1831 4),Z5108,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2454,Z6751,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z208 65),Z3585,(R (R Z7731 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1153,(R Z4522 u109 109),Z1153,Z1153⟩,⟨Z2012,(R Z5303 u87 87),Z2012,Z2012⟩,⟨Z2698,Z6944,Z2698,Z2698⟩⟩,⟨⟨(R Z461 u14 14),Z3806,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1363,(R (R (R Z4774 u14 14) u78 78) u87 87),Z1363,Z1363⟩,⟨(R u46 Z2149 46),(R Z5506 u91 91),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u117 Z2834 117),(R (R Z7136 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4010 u14 14) u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u15 Z1567 15),(R (R Z4859 u14 14) u78 78),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2272,Z5800,Z2272,Z2272⟩,⟨(R u57 Z3000 57),Z7280,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3376,Z7540,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),Z4309,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1865,Z5183,Z1865,Z1865⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z6805 u64 64) u128 128),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨Z277,Z3637,(R (R Z7790 u64 64) u128 128),Z277⟩,⟨(R u96 Z1228 96),Z4579,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2032,Z5338,Z2032,Z2032⟩,⟨(R u53 Z2725 53),Z6990,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u15 Z505 15),Z3859,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R u96 Z1432 96),(R (R Z4792 u14 14) u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2189,(R Z5562 u109 109),Z2189,Z2189⟩,⟨Z2901,Z7179,Z2901,Z2901⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4040 u14 14) u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u96 Z1644 96),(R (R (R Z4878 u14 14) u78 78) u109 109),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2292,Z5849,Z2292,Z2292⟩,⟨Z3052,Z7317,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3471,Z7602,(R u4 Z146 4)⟩,⟨Z1090,(R Z4354 u91 91),Z1090,Z1090⟩,⟨(R u46 Z1942 46),(R (R Z5213 u87 87) u91 91),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z6893,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R u4 Z345 4),Z3692,(R (R Z7848 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1300,Z4658,Z1300,Z1300⟩,⟨Z2064,(R Z5393 u109 109),Z2064,Z2064⟩,⟨(R u117 Z2750 117),Z7042,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3884,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1476,(R (R (R Z4811 u14 14) u78 78) u91 91),Z1476,Z1476⟩,⟨Z2221,Z5698,Z2221,Z2221⟩,⟨(R u57 Z2927 57),(R (R Z7201 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4172,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,(R (R Z4900 u14 14) u78 78),Z1712,Z1712⟩,⟨(R u46 (R Z2370 u14 14) 46),(R (R Z6348 u64 64) u128 128),(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨Z3102,Z7368,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3542,(R (R Z7666 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1119,Z4410,Z1119,Z1119⟩,⟨Z1978,(R (R Z5260 u87 87) u109 109),Z1978,Z1978⟩,⟨(R Z2661 u113 113),Z6917,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨Z384,Z3739,Z384,Z384⟩,⟨Z1328,(R (R Z4756 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2083,(R Z5457 u91 91),Z2083,Z2083⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7089,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨Z599,(R (R (R Z3989 u14 14) u78 78) u91 91),Z599,Z599⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R (R Z4841 u14 14) u78 78) u109 109),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2241,Z5749,Z2241,Z2241⟩,⟨(R u57 Z2949 57),Z7238,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z917,(R Z4216 u87 87),Z917,Z917⟩,⟨Z1789,(R Z5080 u109 109),Z1789,Z1789⟩,⟨(R u15 Z2416 15),(R (R Z6652 u64 64) u128 128),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R (R Z3208 u110 110) u128 128),Z7431,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3331,(R (R Z7500 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),Z4275,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1837 4),Z5135,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2461,Z6764,Z2461,Z2461⟩⟩,⟨⟨(R u65 Z218 65),Z3591,(R (R Z7747 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1186,Z4543,Z1186,Z1186⟩,⟨Z2018,(R Z5317 u91 91),Z2018,Z2018⟩,⟨(R u114 Z2703 114),Z6962,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨Z469,Z3827,Z469,Z469⟩,⟨Z1367,(R (R (R Z4779 u14 14) u78 78) u87 87),Z1367,Z1367⟩,⟨Z2164,Z5525,Z2164,Z2164⟩,⟨(R u117 Z2846 117),Z7146,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4016 u14 14) u78 78),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1571,(R (R Z4864 u14 14) u78 78),Z1571,Z1571⟩,⟨Z2276,Z5812,Z2276,Z2276⟩,⟨(R u57 Z3010 57),(R (R Z7291 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3412,Z7567,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4321 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1885 53),(R Z5194 u87 87),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6838 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u15 Z289 15),Z3645,(R (R Z7807 u64 64) u128 128),(R u15 Z289 15)⟩,⟨(R u57 Z1242 57),(R Z4589 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2040,Z5369,Z2040,Z2040⟩,⟨(R u53 Z2731 53),Z7003,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z523,Z3866,Z523,Z523⟩,⟨(R u96 Z1438 96),(R (R Z4797 u14 14) u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2196,Z5571,Z2196,Z2196⟩,⟨Z2908,Z7185,Z2908,Z2908⟩⟩,⟨⟨Z758,(R (R Z4044 u14 14) u78 78),Z758,Z758⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R (R Z4882 u14 14) u78 78) u109 109),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u46 Z2304 46),Z5871,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R Z3074 u64 64),Z7334,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3493,(R (R Z7626 u64 64) u128 128),(R u4 Z150 4)⟩,⟨Z1100,(R Z4365 u91 91),Z1100,Z1100⟩,⟨Z1957,(R (R Z5219 u87 87) u91 91),Z1957,Z1957⟩,⟨Z2623,Z6902,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z352 4),Z3718,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1311,Z4702,Z1311,Z1311⟩,⟨Z2068,Z5401,Z2068,Z2068⟩,⟨(R u53 Z2755 53),Z7053,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3934,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1487,(R (R Z4816 u14 14) u78 78),Z1487,Z1487⟩,⟨Z2225,Z5723,Z2225,Z2225⟩,⟨(R u121 Z2931 121),(R (R Z7214 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z885,Z4186,Z885,Z885⟩,⟨Z1743,(R Z5057 u87 87),Z1743,Z1743⟩,⟨Z2404,(R (R Z6489 u64 64) u128 128),Z2404,Z2404⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7385,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3550,(R (R Z7686 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1125,Z4477,Z1125,Z1125⟩,⟨Z1995,(R (R Z5269 u87 87) u109 109),Z1995,Z1995⟩,⟨Z2671,Z6924,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z398 1),Z3763,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1335,(R (R (R Z4760 u14 14) u78 78) u109 109),Z1335,Z1335⟩,⟨(R u57 Z2097 57),(R Z5466 u91 91),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2806,Z7100,Z2806,Z2806⟩⟩,⟨⟨Z618,(R (R Z3993 u14 14) u78 78),Z618,Z618⟩,⟨(R u96 Z1530 96),(R (R Z4846 u14 14) u78 78),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2250,(R Z5761 u109 109),Z2250,Z2250⟩,⟨(R u57 Z2956 57),Z7246,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z938,(R (R Z4223 u87 87) u109 109),Z938,Z938⟩,⟨Z1805,(R Z5090 u91 91),Z1805,Z1805⟩,⟨(R u15 Z2420 15),Z6713,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R Z3233 u64 64),Z7441,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36715 ok36715)
