import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s28695 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342675) (lf 7969930291925018607676) (lf 90117)) (node (lf 15503515811) (lf 8412724198492798189612) (lf 15503515811) (lf 15503515811)) (node (lf 13758931139) (lf 1022413883442593828) (lf 13758931139) (lf 13758931139)) (node (lf 9150634525732254580904) (lf 7010483405318030360596) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10403029131) (lf 131948911771653) (lf 10403029131) (lf 10403029131)) (node (lf 8707709974640019669132) (lf 8855464075059188760628) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062963875027697860) (lf 5903624713299868942348) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175177961) (lf 7674566193072293806102) (lf 16175177961) (lf 16175177961))) (node (node (lf 10182836929063844724740) (lf 123154362794062) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973740181) (lf 1135033563625603148) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426882121) (lf 7231970430594467725324) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905641238713) (lf 7674701303260138422298) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 18144022454295) (lf 1035930175722176542) (lf 18144022454295) (lf 18144022454295)) (node (lf 855787295844221082) (lf 1022431474018287628) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 827491) (lf 7305631307199385174030) (lf 827491) (lf 827491)) (node (lf 3293463) (lf 8560226086891635212320) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335443) (lf 3457381) (lf 891820484533469252) (lf 1335443)) (node (lf 12416524455) (lf 8412526041208705155118) (lf 12416524455) (lf 12416524455)) (node (lf 1035937878814244998) (lf 1022431476434206768) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1859755) (lf 6936768486617095995412) (lf 1859755) (lf 1859755))) (node (node (lf 918828891648401540) (lf 1080958477495304236) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015105872015) (lf 9371864826031473524794) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192783) (lf 7010438364923710062604) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023651) (lf 7010609507207108591638) (lf 2023651) (lf 2023651))) (node (node (lf 1253401) (lf 1144031962157006934) (lf 1253401) (lf 1253401)) (node (lf 12416606359) (lf 1144046255204073550) (lf 12416606359) (lf 12416606359)) (node (lf 9150593986187843141784) (lf 972854491500707852) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 14093884496544365527102) (lf 7305649331493499338784) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 34636696838159) (lf 16912072734) (lf 34636696838159) (lf 34636696838159)) (node (lf 16980091061) (lf 936826794463068174) (lf 16980091061) (lf 16980091061)) (node (lf 128108474179749) (lf 7674638246268285353998) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309863) (lf 828752497564123172) (lf 3309863) (lf 3309863)))) (node (node (node (lf 581639) (lf 3375481) (lf 1044953867785830488) (lf 581639)) (node (lf 11611234443) (lf 1008901980485697582) (lf 11611234443) (lf 11611234443)) (node (lf 14027399367) (lf 1022431477776384068) (lf 14027399367) (lf 14027399367)) (node (lf 15906676909) (lf 8560136008302017871892) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473615) (lf 98965106835508) (lf 3288473615) (lf 3288473615)) (node (lf 11879702701) (lf 8855473085556978401338) (lf 11879702701) (lf 11879702701)) (node (lf 8855446076609772716176) (lf 6936696424625011425292) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007221) (lf 999881586957320214) (lf 2007221) (lf 2007221))) (node (node (lf 12416393365) (lf 1035953267681312868) (lf 12416393365) (lf 12416393365)) (node (lf 1107989974287171734) (lf 9372026976508780085344) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 69825364418591) (lf 6493929531958414721038) (lf 69825364418591) (lf 69825364418591)) (node (lf 2072817) (lf 6936804522011184791584) (lf 2072817) (lf 2072817))) (node (node (lf 2886000675) (lf 1080990361923141662) (lf 2886000675) (lf 2886000675)) (node (lf 12819325103) (lf 1044959918052671508) (lf 12819325103) (lf 12819325103)) (node (lf 135805324288167) (lf 7674728318260832927758) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227961) (lf 6936804530807277813808) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1187973) (lf 9060335621) (lf 1187973) (lf 1187973)) (node (lf 103915460059301) (lf 1135009372758818868) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921869) (lf 1022439175700070488) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194343) (lf 6936669408524805292054) (lf 16175194343) (lf 16175194343))) (node (node (lf 14027071633) (lf 1008918475777507404) (lf 14027071633) (lf 14027071633)) (node (lf 12148170915) (lf 8486466156383682871372) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 8191093036038052151308) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023639) (lf 747682206713167898) (lf 2023639) (lf 2023639))) (node (node (lf 4093861909) (lf 139654889193477) (lf 4093861909) (lf 4093861909)) (node (lf 16711622825) (lf 9372063014101892137072) (lf 16711622825) (lf 16711622825)) (node (lf 53332555735073) (lf 6936669404126758780942) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326217) (lf 7305766425083811184672) (lf 3326217) (lf 3326217))) (node (node (lf 125906229502117) (lf 1135006073687015468) (lf 125906229502117) (lf 125906229502117)) (node (lf 12416589985) (lf 124804905271322) (lf 12416589985) (lf 12416589985)) (node (lf 66527500738633) (lf 675621314140225556) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162439) (lf 972874282710007856) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286739) (lf 3293529) (lf 1044938474623041596) (lf 286739)) (node (lf 2751782949) (lf 9371954890327439704108) (lf 2751782949) (lf 2751782949)) (node (lf 15369609413) (lf 124805576359972) (lf 15369609413) (lf 15369609413)) (node (lf 892971) (lf 720657310414012436) (lf 892971) (lf 892971))) (node (node (lf 11476787339) (lf 136348502523934) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994343) (lf 9150666023434607001652) (lf 34637904994343) (lf 34637904994343)) (node (lf 1062962225558880396) (lf 6936642381429482881036) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175145137) (lf 8560009908611962896406) (lf 16175145137) (lf 16175145137))) (node (node (lf 12147957909) (lf 16912523342) (lf 12147957909) (lf 12147957909)) (node (lf 103916265447589) (lf 1135043459230400588) (lf 103916265447589) (lf 103916265447589)) (node (lf 12691900407449987383320) (lf 846753701934104588) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16711884985) (lf 8560145018799807512602) (lf 16711884985) (lf 16711884985))) (node (node (lf 18144022421519) (lf 112155421147166) (lf 18144022421519) (lf 18144022421519)) (node (lf 1548349) (lf 1044959917515800588) (lf 1548349) (lf 1548349)) (node (lf 1892579) (lf 8191075022739054264334) (lf 1892579) (lf 1892579)) (node (lf 3490079) (lf 999887084515459104) (lf 3490079) (lf 3490079)))) (node (node (node (lf 106501) (lf 3359083) (lf 8560262135479863541828) (lf 106501)) (node (lf 15637749925) (lf 837765193437495342) (lf 15637749925) (lf 15637749925)) (node (lf 1646665) (lf 1044959919931719728) (lf 1646665) (lf 1646665)) (node (lf 7584194661) (lf 8191147083631627206676) (lf 7584194661) (lf 7584194661))) (node (node (lf 43433863667727) (lf 918829990555516974) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781442908838841073806) (lf 138550947987514) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553310987325458780586000) (lf 5903651734897633214476) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007157) (lf 7674701301061115166742) (lf 2007157) (lf 2007157))) (node (node (lf 5972893719) (lf 1035951068658057312) (lf 5972893719) (lf 5972893719)) (node (lf 12416508055) (lf 9371954913417183887446) (lf 12416508055) (lf 12416508055)) (node (lf 1654938) (lf 5682263785514463297550) (lf 1654938) (lf 1654938)) (node (lf 17114718431) (lf 6789149504627947126816) (lf 17114718431) (lf 17114718431))) (node (node (lf 86441664369572614550798358) (lf 1080981565829988382) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564735) (lf 1044959917650018318) (lf 1564735) (lf 1564735)) (node (lf 8707908163813707907236) (lf 7305739393590442262542) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3506477) (lf 846766896073637924) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1630343) (lf 3473785) (lf 1630343) (lf 1630343)) (node (lf 12550758539) (lf 8855446057362144362542) (lf 12550758539) (lf 12550758539)) (node (lf 14564270277) (lf 124807858061382) (lf 14564270277) (lf 14564270277)) (node (lf 9298240007367613317292) (lf 8560145015501272629268) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5435957261) (lf 138550545784884) (lf 5435957261) (lf 5435957261)) (node (lf 16174686383) (lf 9150666026733141884986) (lf 16174686383) (lf 16174686383)) (node (lf 14564237461) (lf 7674566187574735667212) (lf 14564237461) (lf 14564237461)) (node (lf 8523800679) (lf 6936696432321592819738) (lf 8523800679) (lf 8523800679))) (node (node (lf 14564139161) (lf 1080990363332509798) (lf 14564139161) (lf 14564139161)) (node (lf 66524279119897) (lf 8855473108646722584676) (lf 66524279119897) (lf 66524279119897)) (node (lf 17114603743) (lf 7231799294908138962958) (lf 17114603743) (lf 17114603743)) (node (lf 2040033) (lf 7969822190140798730272) (lf 2040033) (lf 2040033))) (node (node (lf 12013838499) (lf 138554572144670) (lf 12013838499) (lf 12013838499)) (node (lf 12819341489) (lf 1022425977131155478) (lf 12819341489) (lf 12819341489)) (node (lf 8781695141208057757862) (lf 7969930266636251168782) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391803) (lf 8560118009296671146032) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1253521) (lf 95660598870021) (lf 1253521) (lf 1253521)) (node (lf 97318390243469) (lf 8855355988668131672116) (lf 97318390243469) (lf 97318390243469)) (node (lf 59929625468997) (lf 1044959923018727518) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040911023) (lf 7674539171474529533974) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 1080976069681348684) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 9371909871923351961676) (lf 1466515) (lf 1466515)) (node (lf 122610110881943) (lf 747674510131773452) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496543863466164312) (lf 792718202986954778) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6241624091) (lf 918828887084204062) (lf 6241624091) (lf 6241624091)) (node (lf 94905178124558541550665770) (lf 1022398488668962828) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12986944728738332016672) (lf 7674539167076483022862) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244303) (lf 8191210140623480274976) (lf 3244303) (lf 3244303))) (node (node (lf 8412526040113556504708) (lf 1135009372221947948) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 855787295642878112) (lf 1022413883174158368) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 136904835916005) (lf 6789095454835348815892) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342663) (lf 7674701319752812838968) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 7969930293024530235454) (lf 1597573)) (node (lf 3288670245) (lf 9371972904725949218860) (lf 3288670245) (lf 3288670245)) (node (lf 56630151012419) (lf 1022425978204897318) (lf 56630151012419) (lf 56630151012419)) (node (lf 1958125) (lf 6789140490831622602772) (lf 1958125) (lf 1958125))) (node (node (lf 7453250302387237781643) (lf 16912539678) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 1144052855897833524) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523106831) (lf 7674512144379207122956) (lf 44535523106831) (lf 44535523106831)) (node (lf 958515) (lf 7010555464011580047382) (lf 958515) (lf 958515))) (node (node (lf 84023517438318590189256710) (lf 1008923973335646294) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103915996881045) (lf 138552827101262) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384921) (lf 855760901188861964) (lf 14564384921) (lf 14564384921)) (node (lf 16980549869) (lf 936833391063072794) (lf 16980549869) (lf 16980549869))) (node (node (lf 52229017165839) (lf 1080976068271767582) (lf 52229017165839) (lf 52229017165839)) (node (lf 4094074925) (lf 1022405085873045518) (lf 4094074925) (lf 4094074925)) (node (lf 57731139018789) (lf 7674584203072756809742) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326241) (lf 6936768495413189017636) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1155205) (lf 3375473) (lf 8560262136579375169606) (lf 1155205)) (node (lf 1400875) (lf 9150422825756193669166) (lf 1400875) (lf 1400875)) (node (lf 7047028807) (lf 1022439173552586808) (lf 7047028807) (lf 7047028807)) (node (lf 7315693613) (lf 7969822183543728963604) (lf 7315693613) (lf 7315693613))) (node (node (lf 96216999387275) (lf 1008901983103090734) (lf 96216999387275) (lf 96216999387275)) (node (lf 1450033) (lf 8412724206189379584058) (lf 1450033) (lf 1450033)) (node (lf 132506252353741) (lf 7010456379322219577356) (lf 132506252353741) (lf 132506252353741)) (node (lf 16712114405) (lf 8560145016600784257046) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825475609) (lf 1080987064931844192) (lf 3825475609) (lf 3825475609)) (node (lf 12013854871) (lf 9372062999808240975958) (lf 12013854871) (lf 12013854871)) (node (lf 53332690001999) (lf 6936642382528994508814) (lf 53332690001999) (lf 53332690001999)) (node (lf 17114833121) (lf 6789194540624220913696) (lf 17114833121) (lf 17114833121))) (node (node (lf 6509830175) (lf 1026943867054456862) (lf 6509830175) (lf 6509830175)) (node (lf 69823216607263) (lf 1022407285298987028) (lf 69823216607263) (lf 69823216607263)) (node (lf 57731273252903) (lf 7674692289463813898254) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211569) (lf 1044925280483508260) (lf 3211569) (lf 3211569)))) (node (node (node (lf 335897) (lf 3416479) (lf 335897) (lf 335897)) (node (lf 26941055082509) (lf 8855473078959908634670) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638143177) (lf 114355853819984) (lf 15638143177) (lf 15638143177)) (node (lf 7584211023) (lf 936830092528189460) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956877) (lf 1116994971229945914) (lf 9731956877) (lf 9731956877)) (node (lf 16174686377) (lf 9372062984415078187066) (lf 16174686377) (lf 16174686377)) (node (lf 14497120404) (lf 8560009903114404757516) (lf 14497120404) (lf 14497120404)) (node (lf 16712130791) (lf 7674566195271317061658) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627475) (lf 138553901244518) (lf 12550627475) (lf 12550627475)) (node (lf 11511308765289616048152) (lf 1135039062794436708) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332690051161) (lf 675618015605342222) (lf 53332690051161) (lf 53332690051161)) (node (lf 3416479) (lf 7010609512704666730528) (lf 3416479) (lf 3416479))) (node (node (lf 55528894308389) (lf 139654889193502) (lf 55528894308389) (lf 55528894308389)) (node (lf 1564857) (lf 1022439171270885398) (lf 1564857) (lf 1564857)) (node (lf 62129454243941) (lf 8191327224318187470862) (lf 62129454243941) (lf 62129454243941)) (node (lf 3350935) (lf 7674692308155511570480) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646745) (lf 112159246352414) (lf 1646745) (lf 1646745)) (node (lf 103915460010125) (lf 1008905279020580916) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947084) (lf 6124958620587021942796) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129454063665) (lf 8559982887014198624278) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10134659219) (lf 1117004866834595916) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579237) (lf 1135030265090670668) (lf 31339638579237) (lf 31339638579237)) (node (lf 122609976533143) (lf 7969786150348663422988) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130793) (lf 7010591495007622332442) (lf 16712130793) (lf 16712130793))) (node (node (lf 4093911053) (lf 1144008871808172062) (lf 4093911053) (lf 4093911053)) (node (lf 94905178124557991190806554) (lf 1022407284762116108) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101321425) (lf 8559982882616152113166) (lf 15101321425) (lf 15101321425)) (node (lf 3227925) (lf 882793494069411872) (lf 3227925) (lf 3227925))) (node (node (lf 10846892702916925472774) (lf 8412634126500250615852) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13356277955) (lf 1022424878290599968) (lf 13356277955) (lf 13356277955)) (node (lf 136904835915945) (lf 7674539170375017906196) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408207) (lf 936849883737489464) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 972881979291402302) (lf 1597575)) (node (lf 7046832169) (lf 9372026947921477763116) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821732469624815622) (lf 1022418282294476848) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958115) (lf 8191093040436098662420) (lf 1958115) (lf 1958115))) (node (node (lf 112711552868493) (lf 94567060324396) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015240155303) (lf 8486421110491804434490) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644900102929465358) (lf 8559955859918876213260) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 111830139851395718072385586) (lf 7010591492808599076886) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268893331) (lf 1117010364392734806) (lf 10268893331) (lf 10268893331)) (node (lf 9002857885867424759956) (lf 138553498271822) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711950553) (lf 891789698207891468) (lf 16711950553) (lf 16711950553)) (node (lf 2089087) (lf 6493992592248802672672) (lf 2089087) (lf 2089087))) (node (node (lf 52228882915351) (lf 117653516173342) (lf 52228882915351) (lf 52228882915351)) (node (lf 103916399665325) (lf 1022418280012775438) (lf 103916399665325) (lf 103916399665325)) (node (lf 130307766132933) (lf 7674593210272011567118) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227941) (lf 8191147092427720228900) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3482023) (lf 8560262142076933308496) (lf 1105927)) (node (lf 3959775267) (lf 7896125293534955274286) (lf 3959775267) (lf 3959775267)) (node (lf 5973352521) (lf 124807186972732) (lf 5973352521) (lf 5973352521)) (node (lf 16175177933) (lf 7674692292762348781588) (lf 16175177933) (lf 16175177933))) (node (node (lf 95667109314694) (lf 138550143131694) (lf 95667109314694) (lf 95667109314694)) (node (lf 11215841098488869093392) (lf 1135030263882711098) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1008921229187940496) (lf 8559982881516640485388) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2072821) (lf 8191246163922941165590) (lf 2072821) (lf 2072821))) (node (node (lf 10805780631) (lf 138553498591328) (lf 10805780631) (lf 10805780631)) (node (lf 855785096216887446) (lf 9371972933313251541088) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 53332689936415) (lf 666610816350584846) (lf 53332689936415) (lf 53332689936415)) (node (lf 2089201) (lf 7969786161343779700768) (lf 2089201) (lf 2089201))) (node (node (lf 10625756950164884619280) (lf 1144037459110920222) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 17114325179) (lf 1022424877485293588) (lf 17114325179) (lf 17114325179)) (node (lf 135805726957799) (lf 7969849201842958352398) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424565) (lf 8560081975002093977638) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1187975) (lf 3441023) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651596) (lf 1135043457217134638) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663171) (lf 1022439175163199568) (lf 1663171) (lf 1663171)) (node (lf 7449927727) (lf 1044916484390486036) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805715085) (lf 112159246368844) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 138552155947084) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 7231862344203410636812) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 8560009910810986151962) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214813709) (lf 138555109187704) (lf 2214813709) (lf 2214813709)) (node (lf 1515673) (lf 9372026979807314968678) (lf 1515673) (lf 1515673)) (node (lf 53332690018337) (lf 6051225688587089690638) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211529) (lf 846764697050382368) (lf 3211529) (lf 3211529))) (node (node (lf 125905424130211) (lf 1135002775152082988) (lf 125905424130211) (lf 125905424130211)) (node (lf 1548473) (lf 1022420479841370138) (lf 1548473) (lf 1548473)) (node (lf 66527500755017) (lf 6789077440436839301140) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227973) (lf 8560136023695180660784) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1006739467) (lf 117656804573214) (lf 1006739467) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 8855446060660679245876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323589) (lf 7674485122781442850828) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312605488242360368) (lf 6936696430122569564182) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12013723795) (lf 1144026464598868044) (lf 12013723795) (lf 12013723795)) (node (lf 33538661720085) (lf 9150611993433217990732) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108004270018969750) (lf 7674674273965792755724) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 136905775325369) (lf 7969840201240773361690) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6241296397) (lf 138550142418974) (lf 6241296397) (lf 6241296397)) (node (lf 103916399583387) (lf 1022420478901846028) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709622460577) (lf 6789122473134578204686) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162391) (lf 8191246169420499304480) (lf 3162391) (lf 3162391))) (node (node (lf 10847144907794593103878) (lf 138550008463404) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11953832472922519257092) (lf 124805307924512) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136904835899561) (lf 6051252713483388846100) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211601) (lf 855787289467928636) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 90119) (lf 3178841) (lf 936852082760745020) (lf 90119)) (node (lf 15503581351) (lf 8855446056262632734764) (lf 15503581351) (lf 15503581351)) (node (lf 15369543875) (lf 1022418281489170468) (lf 15369543875) (lf 15369543875)) (node (lf 9150666052579047833768) (lf 7305631310497920057364) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 11476770955) (lf 131950321729566) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488437388) (lf 9150611980239078457396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 936861435992506508) (lf 6051198665889813790732) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175177937) (lf 7969714098252183502870) (lf 16175177937) (lf 16175177937))) (node (node (lf 99516071190675) (lf 131948912164871) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915996995749) (lf 9150666036628746534988) (lf 103915996995749) (lf 103915996995749)) (node (lf 66526426882073) (lf 7305757406889440149516) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905641107641) (lf 7969849208440028119066) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 18144022454287) (lf 1080966172666970142) (lf 18144022454287) (lf 18144022454287)) (node (lf 855787295844155546) (lf 1022435872064864268) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 843875) (lf 7674566188674247294990) (lf 843875) (lf 843875)) (node (lf 3326231) (lf 972865486616985632) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597587) (lf 3359079) (lf 7969930296323065118788) (lf 1597587)) (node (lf 15637749927) (lf 9150395804158429397038) (lf 15637749927) (lf 15637749927)) (node (lf 8486466154191170060422) (lf 936845487771353136) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1663147) (lf 7010555462912068419604) (lf 1663147) (lf 1663147))) (node (node (lf 1171471) (lf 1080958476085460999) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 1008908577555464250) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843434513) (lf 7674521151578461880332) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023603) (lf 7674692293861860409366) (lf 2023603) (lf 2023603))) (node (node (lf 1677910037) (lf 1026943869269082208) (lf 1677910037) (lf 1677910037)) (node (lf 12819308711) (lf 138555109081166) (lf 12819308711) (lf 12819308711)) (node (lf 14966939803) (lf 999876089399181324) (lf 14966939803) (lf 14966939803)) (node (lf 115457101795695841518534718) (lf 738678305993293856) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 52228882882575) (lf 139646433083422) (lf 52228882882575) (lf 52228882882575)) (node (lf 16980091053) (lf 1022431474152505358) (lf 16980091053) (lf 16980091053)) (node (lf 134705543946405) (lf 8191147080333092323342) (lf 134705543946405) (lf 134705543946405)) (node (lf 3326247) (lf 8560118002699601379364) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1171591) (lf 3408249) (lf 1171591) (lf 1171591)) (node (lf 11745452195) (lf 138550142681134) (lf 11745452195) (lf 11745452195)) (node (lf 14564270279) (lf 124807723843652) (lf 14564270279) (lf 14564270279)) (node (lf 16980484301) (lf 7674701299961603538964) (lf 16980484301) (lf 16980484301))) (node (node (lf 5435957263) (lf 1008905281637974068) (lf 5435957263) (lf 5435957263)) (node (lf 132503030849709) (lf 9150620990736868098106) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839151171) (lf 7010483400919983849484) (lf 5839151171) (lf 5839151171)) (node (lf 8523817079) (lf 8560289131788860375062) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563877013) (lf 1117018059967332357) (lf 14563877013) (lf 14563877013)) (node (lf 1107989973884518550) (lf 1135043460572577888) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 69825364353055) (lf 6789077437138304417806) (lf 69825364353055) (lf 69825364353055)) (node (lf 2072801) (lf 7010591498306157215776) (lf 2072801) (lf 2072801))) (node (node (lf 87650737709102135901454371) (lf 1117019159478976542) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 17114325179) (lf 1022401787874983958) (lf 17114325179) (lf 17114325179)) (node (lf 128108608413863) (lf 7674737325460087685134) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277113) (lf 7010591507102250238000) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1253509) (lf 125353386082309) (lf 1253509) (lf 1253509)) (node (lf 95119232770189) (lf 918833285265195060) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132727140421) (lf 1044959922616074328) (lf 51132727140421) (lf 51132727140421)) (node (lf 17114734831) (lf 7010456384819777716246) (lf 17114734831) (lf 17114734831))) (node (node (lf 14027202705) (lf 1026932874152804428) (lf 14027202705) (lf 14027202705)) (node (lf 12148170899) (lf 8855401037858544992332) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 8560027917512914272268) (lf 52232641372183) (lf 52232641372183)) (node (lf 2039929) (lf 8560036932408750424090) (lf 2039929) (lf 2039929))) (node (node (lf 6241345557) (lf 139654889250942) (lf 6241345557) (lf 6241345557)) (node (lf 16711622809) (lf 1144052859924365424) (lf 16711622809) (lf 16711622809)) (node (lf 53332287299617) (lf 7010456380421731205134) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195149) (lf 7674701306558673305632) (lf 3195149) (lf 3195149))) (node (node (lf 6641602578041397330052) (lf 9371756731943835041836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1515697) (lf 1044959918455324698) (lf 1515697) (lf 1515697)) (node (lf 66527500738601) (lf 8191029990041315360788) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211591) (lf 7010609525898806263864) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 7674728344649111994430) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 8855464070661142249516) (lf 3288670247) (lf 3288670247)) (node (lf 8412634141899923931268) (lf 1022439172210409508) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909355) (lf 8191075026037589147668) (lf 909355) (lf 909355))) (node (node (lf 13624270987) (lf 16911679493) (lf 13624270987) (lf 13624270987)) (node (lf 26941189316623) (lf 1135039059573211188) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062963875027648652) (lf 7010429357724455305228) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132506789224625) (lf 6936714444521079078934) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 810731505810817156) (lf 16912539726) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447573) (lf 9372062994310682837068) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101272279) (lf 8191201122429109239820) (lf 15101272279) (lf 15101272279)) (node (lf 9187586568371679461560) (lf 882790195534528538) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 34636831121431) (lf 963882476215304222) (lf 34636831121431) (lf 34636831121431)) (node (lf 33539064504365) (lf 1022398488803180558) (lf 33539064504365) (lf 33539064504365)) (node (lf 1859779) (lf 8560009904213916385294) (lf 1859779) (lf 1859779)) (node (lf 3178785) (lf 1044923081460252704) (lf 3178785) (lf 3178785)))) (node (node (node (lf 172037) (lf 3391851) (lf 999906875724759108) (lf 172037)) (node (lf 12416589993) (lf 8264979110216524578862) (lf 12416589993) (lf 12416589993)) (node (lf 4899528773) (lf 1022420481854636088) (lf 4899528773) (lf 4899528773)) (node (lf 7584194637) (lf 6936804515414115024916) (lf 7584194637) (lf 7584194637))) (node (node (lf 81604190059559036492267526) (lf 95662746484741) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781505959783715651726) (lf 1144016568389845050) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 101553901283135817486237712) (lf 6493947545257412608012) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121131109) (lf 7969849206241004863510) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214797333) (lf 1080987063388209157) (lf 2214797333) (lf 2214797333)) (node (lf 16577405095) (lf 1135032464785047638) (lf 16577405095) (lf 16577405095)) (node (lf 14899822746) (lf 5903624714399380570126) (lf 14899822746) (lf 14899822746)) (node (lf 17114587327) (lf 7010510433512864399392) (lf 17114587327) (lf 17114587327))) (node (node (lf 86441664369572614550798350) (lf 1117010363385823262) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 34638576082975) (lf 1022399588717477908) (lf 34638576082975) (lf 34638576082975)) (node (lf 9003056068993060733092) (lf 7674674275065304383502) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522861) (lf 8191201135623248773156) (lf 3522861) (lf 3522861)))) (node (node (node (lf 204817) (lf 3506553) (lf 204817) (lf 204817)) (node (lf 6862972516324592599178) (lf 1135030263077404718) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638012101) (lf 1022439174492110918) (lf 15638012101) (lf 15638012101)) (node (lf 1957999) (lf 7305793440084505690132) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 138550545801268) (lf 3288604689) (lf 3288604689)) (node (lf 11879686313) (lf 1135039059975864378) (lf 11879686313) (lf 11879686313)) (node (lf 16443449493) (lf 7969714092754625363980) (lf 16443449493) (lf 16443449493)) (node (lf 8523800663) (lf 7010483408616565243930) (lf 8523800663) (lf 8523800663))) (node (node (lf 7969822190145161576596) (lf 1080990363466727526) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1405154423310975000) (lf 9150621013826612281444) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 17114587351) (lf 7305586271203111387150) (lf 17114587351) (lf 17114587351)) (node (lf 1974497) (lf 828750298540867616) (lf 1974497) (lf 1974497))) (node (node (lf 11476983971) (lf 1144046255204073502) (lf 11476983971) (lf 11476983971)) (node (lf 12819341473) (lf 1022431474689376278) (lf 12819341473) (lf 12819341473)) (node (lf 9076843046387410583718) (lf 936826793993306126) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473723) (lf 7010609521500759752752) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1384593) (lf 95666571690014) (lf 1384593) (lf 1384593)) (node (lf 130304007577765) (lf 9150503893848021368884) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132458639373) (lf 5460875833932270125068) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114718383) (lf 7969687076654419230742) (lf 17114718383) (lf 17114718383))) (node (node (lf 1812111379) (lf 1080976068271767559) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 8412724216084984234060) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415303) (lf 6936768482219049484300) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543863466164280) (lf 8191147086930162090010) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214764557) (lf 1026915279751708702) (lf 2214764557) (lf 2214764557)) (node (lf 94905178124558541550665754) (lf 1022399588180606988) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025179345) (lf 7969687072256372719630) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260687) (lf 8560145022098342395936) (lf 3260687) (lf 3260687))) (node (node (lf 8412526040113757855876) (lf 918828887218683948) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4765294659) (lf 1022418281220735008) (lf 4765294659) (lf 4765294659)) (node (lf 128108608659625) (lf 6936669407425293664276) (lf 128108608659625) (lf 128108608659625)) (node (lf 3375437) (lf 855785090444673080) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 936853182272372798) (lf 1138823)) (node (lf 3825541157) (lf 8855473077860397006892) (lf 3825541157) (lf 3825541157)) (node (lf 56630687948871) (lf 1022431475763118118) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941731) (lf 6936714443421567451156) (lf 1941731) (lf 1941731))) (node (node (lf 1155085) (lf 139646903238686) (lf 1155085) (lf 1155085)) (node (lf 91277957880799342247591950) (lf 918836583800078394) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 52232238784527) (lf 7969660049559096819724) (lf 52232238784527) (lf 52232238784527)) (node (lf 974947) (lf 792716003963699222) (lf 974947) (lf 974947))) (node (node (lf 10256777027746147745798) (lf 1026938371845161046) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 134702322458773) (lf 1144031961552699470) (lf 134702322458773) (lf 134702322458773)) (node (lf 136904298930391) (lf 8191210129628363997196) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980549821) (lf 8191291202118238208026) (lf 16980549821) (lf 16980549821))) (node (node (lf 52231030448159) (lf 1117004865827602462) (lf 52231030448159) (lf 52231030448159)) (node (lf 12685107381) (lf 1022407284896333838) (lf 12685107381) (lf 12685107381)) (node (lf 107598678076773038304280644) (lf 8191093037137563779086) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391779) (lf 7010555471708161441828) (lf 3391779) (lf 3391779)))) (node (node (node (lf 1220741) (lf 3408241) (lf 999907975236386886) (lf 1220741)) (node (lf 3154485291) (lf 1135009372356165678) (lf 3154485291) (lf 3154485291)) (node (lf 5436416069) (lf 1022424880169648188) (lf 5436416069) (lf 5436416069)) (node (lf 7315497005) (lf 828743701471100948) (lf 7315497005) (lf 7315497005))) (node (node (lf 783705509597364358) (lf 1080959575597105157) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62125695688749) (lf 8486511182484352008250) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085556881) (lf 7674539165976971395084) (lf 123709085556881) (lf 123709085556881)) (node (lf 2040053) (lf 7674728322658879438870) (lf 2040053) (lf 2040053))) (node (node (lf 5972959257) (lf 138553498271749) (lf 5972959257) (lf 5972959257)) (node (lf 16577454247) (lf 8486529217773582450784) (lf 16577454247) (lf 16577454247)) (node (lf 69825498701911) (lf 7010429358823966933006) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089213) (lf 6936768493214165762080) (lf 2089213) (lf 2089213))) (node (node (lf 53328528793625) (lf 1080987063388209182) (lf 53328528793625) (lf 53328528793625)) (node (lf 1432179320012783646) (lf 1022413882368851988) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 108203214782563847118798918) (lf 846754801445732366) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244337) (lf 6789194543922755797030) (lf 3244337) (lf 3244337)))) (node (node (node (lf 598041) (lf 3359103) (lf 598041) (lf 598041)) (node (lf 33538393350157) (lf 1135033561612337198) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663051) (lf 124808529150032) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 8560226080294565445652) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805715087) (lf 138550948438074) (lf 10805715087) (lf 10805715087)) (node (lf 16174686353) (lf 1144052856300486714) (lf 16174686353) (lf 16174686353)) (node (lf 16376332436) (lf 6493992581253686394892) (lf 16376332436) (lf 16376332436)) (node (lf 16712130775) (lf 7969714100451206758426) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627467) (lf 138554572316784) (lf 12550627467) (lf 12550627467)) (node (lf 1515701) (lf 1135043460841013348) (lf 1515701) (lf 1515701)) (node (lf 53332690051153) (lf 8191029986742780477454) (lf 53332690051153) (lf 53332690051153)) (node (lf 3514795) (lf 7305757417884556427296) (lf 3514795) (lf 3514795))) (node (node (lf 55528894341157) (lf 6862972516317008347180) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564849) (lf 1044959918186889238) (lf 1564849) (lf 1564849)) (node (lf 66527500755045) (lf 999877188910809102) (lf 66527500755045) (lf 66527500755045)) (node (lf 3547567) (lf 7969840213335401267248) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646761) (lf 8926117918) (lf 1646761) (lf 1646761)) (node (lf 130304812884133) (lf 1080962874132250676) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082885) (lf 6493893502061884063756) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312605488510992464) (lf 6051252714582900473878) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403094675) (lf 138552156397644) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286629) (lf 9371954907919625748556) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568621101254) (lf 792710506405560332) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 16712130777) (lf 828747000005984282) (lf 16712130777) (lf 16712130777))) (node (node (lf 6241394701) (lf 1008901980485435422) (lf 6241394701) (lf 6241394701)) (node (lf 105016045559963) (lf 1022408384273760268) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025113761) (lf 6051252710184853962766) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277077) (lf 7674737335355692335136) (lf 3277077) (lf 3277077))) (node (node (lf 88859811084653856798556166) (lf 9150503889449974857772) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624729795) (lf 1022425977802244128) (lf 13624729795) (lf 13624729795)) (node (lf 132506789388489) (lf 7969687075554907602964) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440975) (lf 999900278654992440) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1204363) (lf 3375461) (lf 8191327250706466537534) (lf 1204363)) (node (lf 7046897705) (lf 1135043457082916908) (lf 7046897705) (lf 7046897705)) (node (lf 118210990497987) (lf 1022420481317765168) (lf 118210990497987) (lf 118210990497987)) (node (lf 1958091) (lf 7010510426915794632724) (lf 1958091) (lf 1958091))) (node (node (lf 774698310208405636) (lf 963864887183458348) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524477583) (lf 8855355991966666555450) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 5682272791614206427148) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 7674674279463350894614) (lf 2023669) (lf 2023669))) (node (node (lf 14429659287) (lf 138552827486294) (lf 14429659287) (lf 14429659287)) (node (lf 9002839869819446395028) (lf 1144037459110920270) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272217) (lf 936825694481678348) (lf 15101272217) (lf 15101272217)) (node (lf 14093884496544902529118) (lf 6789140497428692369440) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 34636696870927) (lf 123151745400862) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100906021045) (lf 1022421578547707918) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307766132901) (lf 8191102044336818536462) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260709) (lf 8560081973902582349860) (lf 3260709) (lf 3260709)))) (node (node (node (lf 122887) (lf 3539313) (lf 999913472794525776) (lf 122887)) (node (lf 11745468587) (lf 8265060175009817395246) (lf 11745468587) (lf 11745468587)) (node (lf 7047094345) (lf 1022439173821022268) (lf 7047094345) (lf 7047094345)) (node (lf 16175177901) (lf 7969840197942238478356) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187857) (lf 138550142418951) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795126800) (lf 9371954898024021098554) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1080978823225868432) (lf 6051252709085342334988) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16980549813) (lf 936831192039817238) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416393367) (lf 1144037459580928096) (lf 12416393367) (lf 12416393367)) (node (lf 1107989974287270054) (lf 8855473106447699329120) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 69825498701855) (lf 8191020979543525720078) (lf 69825498701855) (lf 69825498701855)) (node (lf 2089185) (lf 792721501521838112) (lf 2089185) (lf 2089185))) (node (node (lf 123156108083344) (lf 1035953265466703902) (lf 123156108083344) (lf 123156108083344)) (node (lf 1564847) (lf 1022425976996937748) (lf 1564847) (lf 1564847)) (node (lf 131407277777095) (lf 855762000700489742) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473717) (lf 8560118003799113007142) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1253511) (lf 3473791) (lf 1253511) (lf 1253511)) (node (lf 90673421238057828838834188) (lf 9372062977818008420398) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663115) (lf 999913474740699216) (lf 1663115) (lf 1663115)) (node (lf 8523735119) (lf 5903651740395191353366) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879456909) (lf 963882479369502796) (lf 11879456909) (lf 11879456909)) (node (lf 3557187619) (lf 1144026463994495052) (lf 3557187619) (lf 3557187619)) (node (lf 48934106587207) (lf 7674584201973245181964) (lf 48934106587207) (lf 48934106587207)) (node (lf 2089207) (lf 6936714446720102334490) (lf 2089207) (lf 2089207))) (node (node (lf 4093911067) (lf 138555109081095) (lf 4093911067) (lf 4093911067)) (node (lf 2039993) (lf 1135043460975231078) (lf 2039993) (lf 2039993)) (node (lf 53332689952801) (lf 6125012664882062114830) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227913) (lf 8191201133424225517600) (lf 3227913) (lf 3227913))) (node (node (lf 99517413499043) (lf 8264952087519248678956) (lf 99517413499043) (lf 99517413499043)) (node (lf 12685025441) (lf 1022424877887946778) (lf 12685025441) (lf 12685025441)) (node (lf 66527500754985) (lf 6936651393026784149524) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260741) (lf 8191210149419573297200) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1812045835) (lf 123154228576286) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488486564) (lf 9150593965840568942644) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 639588119074684940) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194345) (lf 7010483406417541988374) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013756563) (lf 117656670355534) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025198314593337380) (lf 9371972922318135263308) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553853078) (lf 828739303424589836) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712114409) (lf 846761398515499034) (lf 16712114409) (lf 16712114409))) (node (node (lf 6241624085) (lf 837768490630152222) (lf 6241624085) (lf 6241624085)) (node (lf 105015911276699) (lf 1022421578413490188) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272225) (lf 6936696425724523053070) (lf 15101272225) (lf 15101272225)) (node (lf 3211543) (lf 7969930276531855818784) (lf 3211543) (lf 3211543))) (node (node (lf 11745435815) (lf 1144008871808450604) (lf 11745435815) (lf 11745435815)) (node (lf 97926681079912863791333380) (lf 1022439171941974048) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9150666052579048063176) (lf 6493974571253223391252) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3244369) (lf 8191210156016643063868) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 286727) (lf 3227993) (lf 972880879779774524) (lf 286727)) (node (lf 8486285992611741450374) (lf 9150593961442522431532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758963909) (lf 1022420480512458788) (lf 13758963909) (lf 13758963909)) (node (lf 9150666052578913616040) (lf 7674566191972782178324) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 13624254603) (lf 131950455947294) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 8855473082258443518004) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 6493920523659648335884) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177905) (lf 720658409925640214) (lf 16175177905) (lf 16175177905))) (node (node (lf 10268876947) (lf 131950455947342) (lf 10268876947) (lf 10268876947)) (node (lf 103915996995733) (lf 1135039061183823948) (lf 103915996995733) (lf 103915996995733)) (node (lf 12691792317210438467608) (lf 7674692288364302270476) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16712016089) (lf 855768597770256410) (lf 16712016089) (lf 16712016089))) (node (node (lf 34636831121435) (lf 1116994970222805022) (lf 34636831121435) (lf 34636831121435)) (node (lf 846779546229620890) (lf 124803965747212) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 811043) (lf 7969714093854136991758) (lf 811043) (lf 811043)) (node (lf 3391773) (lf 8191327234213792120864) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597603) (lf 3424615) (lf 8191291225207982391364) (lf 1597603)) (node (lf 11879653541) (lf 1135006073821233198) (lf 11879653541) (lf 11879653541)) (node (lf 1035945575462789254) (lf 124806381666352) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1071986468854513834) (lf 7674638249566820237332) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 25840603766799) (lf 138550008913964) (lf 25840603766799) (lf 25840603766799)) (node (lf 7010555477762724118670) (lf 1035930175722340410) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192781) (lf 675616916093714444) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859763) (lf 846759199492243478) (lf 1859763) (lf 1859763))) (node (node (lf 2214797335) (lf 1026943869403299936) (lf 2214797335) (lf 2214797335)) (node (lf 12819308695) (lf 1144050653250650190) (lf 12819308695) (lf 12819308695)) (node (lf 1818826) (lf 1044912086343974924) (lf 1818826) (lf 1818826)) (node (lf 17114783967) (lf 8191093047033168429088) (lf 17114783967) (lf 17114783967))) (node (node (lf 52231030431767) (lf 1008923970718318622) (lf 52231030431767) (lf 52231030431767)) (node (lf 139100905971885) (lf 1022435872199081998) (lf 139100905971885) (lf 139100905971885)) (node (lf 9003074085041039229124) (lf 6936804512115580141582) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375405) (lf 7010609514903689986084) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1237127) (lf 3424633) (lf 1237127) (lf 1237127)) (node (lf 12550791339) (lf 1135024765519183918) (lf 12550791339) (lf 12550791339)) (node (lf 15638012103) (lf 1022431477910601798) (lf 15638012103) (lf 15638012103)) (node (lf 16980484269) (lf 855765299235373076) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214731789) (lf 1116991672560844852) (lf 2214731789) (lf 2214731789)) (node (lf 11879702697) (lf 1135033562417643578) (lf 11879702697) (lf 11879702697)) (node (lf 1522263958621798418) (lf 7231844329804901122060) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 8121147495) (lf 6493974574551758274586) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416458905) (lf 138553767010404) (lf 12416458905) (lf 12416458905)) (node (lf 1515577) (lf 9372063005305799114848) (lf 1515577) (lf 1515577)) (node (lf 12913288357932668928030) (lf 6936651389728249266190) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 16712081633) (lf 7305739403486046912544) (lf 16712081633) (lf 16712081633))) (node (node (lf 11208532131) (lf 138553900974110) (lf 11208532131) (lf 11208532131)) (node (lf 140200551866543) (lf 1022405086409916438) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076870068535266394310) (lf 891790797719519246) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309881) (lf 828759094633889840) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1384581) (lf 126452897726469) (lf 1384581) (lf 1384581)) (node (lf 103915460059277) (lf 7896125296833490157620) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388872717) (lf 124809468690524) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194287) (lf 7231817313704694988822) (lf 16175194287) (lf 16175194287))) (node (node (lf 7674638256168252850316) (lf 1026932874287022156) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1532083) (lf 9150548943038434689100) (lf 1532083) (lf 1532083)) (node (lf 122610110881991) (lf 7010510422517748121612) (lf 122610110881991) (lf 122610110881991)) (node (lf 66528440295481) (lf 6936768489915630878746) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 4093861901) (lf 139654889193479) (lf 4093861901) (lf 4093861901)) (node (lf 1531963) (lf 1144052860461236344) (lf 1531963) (lf 1531963)) (node (lf 12986944728738600517712) (lf 7231817309306648477710) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244301) (lf 7969849211738563002400) (lf 3244301) (lf 3244301))) (node (node (lf 8412490009117514285188) (lf 8412553061706957799468) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1515681) (lf 1022407286104293408) (lf 1515681) (lf 1515681)) (node (lf 66528037642313) (lf 5903651739295679725588) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260743) (lf 7674692312553558081592) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3277151) (lf 891817185998585918) (lf 1138821)) (node (lf 3825541159) (lf 9150611975841031946284) (lf 3825541159) (lf 3825541159)) (node (lf 1630279) (lf 1044959919126413348) (lf 1630279) (lf 1630279)) (node (lf 614443) (lf 8560009907512451268628) (lf 614443) (lf 614443))) (node (node (lf 11476885643) (lf 16912523294) (lf 11476885643) (lf 11476885643)) (node (lf 34637904994319) (lf 1135043457619787828) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232238784587) (lf 7231790286609372577804) (lf 52232238784587) (lf 52232238784587)) (node (lf 16174948529) (lf 6789194535126662774806) (lf 16174948529) (lf 16174948529))) (node (node (lf 1237015) (lf 139646903238734) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 1144052857508446284) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384969) (lf 8560136003903971360780) (lf 14564384969) (lf 14564384969)) (node (lf 1040507) (lf 891797394789285914) (lf 1040507) (lf 1040507))) (node (node (lf 52229017165847) (lf 1008918473160097822) (lf 52229017165847) (lf 52229017165847)) (node (lf 4094124085) (lf 1022399588314824718) (lf 4094124085) (lf 4094124085)) (node (lf 1859747) (lf 6936714440123032567822) (lf 1859747) (lf 1859747)) (node (lf 3244321) (lf 8560289137286418513952) (lf 3244321) (lf 3244321)))) (node (node (node (lf 303109) (lf 3457387) (lf 8191291226307494019142) (lf 303109)) (node (lf 15637815465) (lf 8412553062806469427246) (lf 15637815465) (lf 15637815465)) (node (lf 5436416071) (lf 1022431476971077688) (lf 5436416071) (lf 5436416071)) (node (lf 7584194605) (lf 7010591491709087449108) (lf 7584194605) (lf 7584194605))) (node (node (lf 81605370651179753903570950) (lf 95666571952174) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8781505959783715618958) (lf 8486466146488078221370) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 101553901350691461164236816) (lf 6789095450437302304780) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8121131061) (lf 855766398747000854) (lf 8121131061) (lf 8121131061))) (node (node (lf 3825410069) (lf 1080987064797626464) (lf 3825410069) (lf 3825410069)) (node (lf 16577405079) (lf 1135039061854912598) (lf 16577405079) (lf 16577405079)) (node (lf 6510321741) (lf 6051198666989325418510) (lf 6510321741) (lf 6510321741)) (node (lf 1148553160883421374) (lf 747685505248051232) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 86441664369572064459407374) (lf 138552827101214) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216705583) (lf 1022401787740766228) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074083391570215076) (lf 8191183109130111352846) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457327) (lf 8191210142822503530532) (lf 3457327) (lf 3457327)))) (node (node (node (lf 335889) (lf 3187075) (lf 335889) (lf 335889)) (node (lf 1417261) (lf 9371954891426951331886) (lf 1417261) (lf 1417261)) (node (lf 14564335817) (lf 1044959921408114758) (lf 14564335817) (lf 14564335817)) (node (lf 7584211047) (lf 891794096254402580) (lf 7584211047) (lf 7584211047))) (node (node (lf 5436088337) (lf 102263641718842) (lf 5436088337) (lf 5436088337)) (node (lf 11879686289) (lf 9372026955618059157562) (lf 11879686289) (lf 11879686289)) (node (lf 16443285653) (lf 720652912367501324) (lf 16443285653) (lf 16443285653)) (node (lf 7986798679) (lf 7231844337501482516506) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 1117019159478976517) (lf 1269787) (lf 1269787)) (node (lf 11511308765289616048152) (lf 1135033565236215908) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 139653010940118) (lf 7674521152677973508110) (lf 139653010940118) (lf 139653010940118)) (node (lf 1144052860462170336) (lf 8191183119025716002848) (lf 1144052860462170336) (lf 1144052860462170336))) (node (node (lf 8338730055520019054755) (lf 138555109081118) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1564861) (lf 1022435872735952918) (lf 1564861) (lf 1564861)) (node (lf 9076870067985174806694) (lf 8191291195521168441358) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522875) (lf 7231970450385677025328) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646737) (lf 98965106622494) (lf 1646737) (lf 1646737)) (node (lf 103915728511117) (lf 1135019268363616308) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114947140) (lf 5682236762817187397644) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1144046262788341934) (lf 693636812161368086) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1812127763) (lf 1080976069815566412) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 8486511192379956658252) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 7010555458514021908492) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466033208) (lf 8560081968405024210970) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 4093911061) (lf 1116987273641295902) (lf 4093911061) (lf 4093911061)) (node (lf 94905178124558541550600218) (lf 1022401787203895308) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101321433) (lf 693632414114856974) (lf 15101321433) (lf 15101321433)) (node (lf 3178773) (lf 7305793446681575456800) (lf 3178773) (lf 3178773))) (node (node (lf 1368103) (lf 7896125292435443646508) (lf 1368103) (lf 1368103)) (node (lf 5033730115) (lf 1022420480244023328) (lf 5033730115) (lf 5033730115)) (node (lf 136905372803303) (lf 7010456383720266088468) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457357) (lf 8191210153817619808312) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 8191291221909447508030) (lf 1204359)) (node (lf 7046766629) (lf 9150666019036560490540) (lf 7046766629) (lf 7046766629)) (node (lf 98530627489893313900199942) (lf 124805710577702) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941707) (lf 7010501419716539875348) (lf 1941707) (lf 1941707))) (node (node (lf 5167751181) (lf 139647037456414) (lf 5167751181) (lf 5167751181)) (node (lf 91277957943850287122169870) (lf 7896125300132025040954) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232104501263) (lf 666609716838957068) (lf 52232104501263) (lf 52232104501263)) (node (lf 974899) (lf 8191147084731138834454) (lf 974899) (lf 974899))) (node (node (lf 10256777031044749778950) (lf 1035945571099918422) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 6936804533563976614036) (lf 1035951066443415630) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622509721) (lf 8560145011103226118156) (lf 123709622509721) (lf 123709622509721)) (node (lf 16980484285) (lf 972862188082102298) (lf 16980484285) (lf 16980484285))) (node (node (lf 17044242358287) (lf 138552155930654) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685107373) (lf 1022408384407977998) (lf 12685107373) (lf 12685107373)) (node (lf 107598678076773038304280612) (lf 6936723447322287325198) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178789) (lf 7969786163542802956324) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1351813) (lf 3441009) (lf 972891874896052304) (lf 1351813)) (node (lf 3959791659) (lf 9371783754641110941742) (lf 3959791659) (lf 3959791659)) (node (lf 5973286981) (lf 1022425979681292348) (lf 5973286981) (lf 5973286981)) (node (lf 16175177957) (lf 7010609506107596963860) (lf 16175177957) (lf 16175177957))) (node (node (lf 79174434898054) (lf 1080959577141149742) (lf 79174434898054) (lf 79174434898054)) (node (lf 62125695688745) (lf 8855446063959214129210) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178579089) (lf 7969687071156861091852) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712114357) (lf 7674737329858134196246) (lf 16712114357) (lf 16712114357))) (node (node (lf 5973155865) (lf 138553498574944) (lf 5973155865) (lf 5973155865)) (node (lf 16577454231) (lf 8855464099248444571744) (lf 16577454231) (lf 16577454231)) (node (lf 53332690001951) (lf 7305577264003856629774) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114800369) (lf 7010555469509138186272) (lf 17114800369) (lf 17114800369))) (node (node (lf 6509830169) (lf 1117015860944044062) (lf 6509830169) (lf 6509830169)) (node (lf 1564859) (lf 1022418280415428628) (lf 1564859) (lf 1564859)) (node (lf 108203214782563847118798886) (lf 8191201123528620867598) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260721) (lf 6936768496512700645414) (lf 3260721) (lf 3260721)))) (node (node (node (lf 598057) (lf 3383707) (lf 598057) (lf 598057)) (node (lf 33538124849165) (lf 1135039059170557998) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302231115) (lf 114357464432720) (lf 5302231115) (lf 5302231115)) (node (lf 8523735143) (lf 972858889547218964) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879456911) (lf 138550948454458) (lf 11879456911) (lf 11879456911)) (node (lf 8855234388183685070992) (lf 1026932871938031692) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 134154915709076) (lf 6936714439023520940044) (lf 134154915709076) (lf 134154915709076)) (node (lf 2040055) (lf 720660608948895770) (lf 2040055) (lf 2040055))) (node (node (lf 102264984453258) (lf 138554572333168) (lf 102264984453258) (lf 102264984453258)) (node (lf 16711622837) (lf 9150666050922397696102) (lf 16711622837) (lf 16711622837)) (node (lf 53332690051105) (lf 8559964868217642598414) (lf 53332690051105) (lf 53332690051105)) (node (lf 3383707) (lf 7674692299359418548256) (lf 3383707) (lf 3383707))) (node (node (lf 88253503491431971867082756) (lf 7527055302971760164908) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564833) (lf 1022405086678351898) (lf 1564833) (lf 1564833)) (node (lf 66528037642343) (lf 5903633724897170210836) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178821) (lf 846773493143404592) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7379454317793767374980) (lf 9060335646) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130303739076749) (lf 1116991671688085556) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 6936615359831718608908) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312605488510992432) (lf 6493974572352735019030) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013707411) (lf 138552155930631) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286613) (lf 8486529206778466173004) (lf 33538930286613) (lf 33538930286613)) (node (lf 999917878962077846) (lf 8191147079233580695564) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 136905775456473) (lf 7010609509406131847194) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6241624097) (lf 1080959575597105182) (lf 6241624097) (lf 6241624097)) (node (lf 103916399648939) (lf 1022413881831981068) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101321377) (lf 6125039686479826386958) (lf 15101321377) (lf 15101321377)) (node (lf 3293461) (lf 7969885240535582031904) (lf 3293461) (lf 3293461))) (node (node (lf 10847144904496058220550) (lf 9371864818334892130348) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1017924579749298371) (lf 1022431475360464928) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 132506789388457) (lf 693635712649740308) (lf 132506789388457) (lf 132506789388457)) (node (lf 3457359) (lf 1044936275599786040) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335435) (lf 3391845) (lf 999903577189875774) (lf 1335435)) (node (lf 11342766245) (lf 9372062976718496792620) (lf 11342766245) (lf 11342766245)) (node (lf 127008023044291) (lf 1022425978875985968) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958059) (lf 747678908178284564) (lf 1958059) (lf 1958059))) (node (node (lf 918813498284261508) (lf 1008900883591462956) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015240155279) (lf 9150503897146556252218) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750412365) (lf 5903633720499123699724) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007267) (lf 7969822184643240591382) (lf 2007267) (lf 2007267))) (node (node (lf 14429642899) (lf 138552827502678) (lf 14429642899) (lf 14429642899)) (node (lf 9002857884217955877012) (lf 1117024657037197390) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711885001) (lf 8191291194421656813580) (lf 16711885001) (lf 16711885001)) (node (lf 14093884496544902529086) (lf 6936714450018637217824) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 52228882915343) (lf 131948912164894) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021037) (lf 1022424877082640398) (lf 139100906021037) (lf 139100906021037)) (node (lf 134705812644037) (lf 6936768483318561112078) (lf 134705812644037) (lf 134705812644037)) (node (lf 3162407) (lf 6936804524210208047140) (lf 3162407) (lf 3162407)))) (node (node (node (lf 188423) (lf 3424627) (lf 1044949469739319376) (lf 188423)) (node (lf 11611234467) (lf 8486421103894734667822) (lf 11611234467) (lf 11611234467)) (node (lf 7047159881) (lf 1022431477373730878) (lf 7047159881) (lf 7047159881)) (node (lf 16980484325) (lf 846758099980615700) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140973581) (lf 138550143148078) (lf 1140973581) (lf 1140973581)) (node (lf 11216124826914795094032) (lf 8486529196882861523002) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1080987069898653840) (lf 6493974566855176880140) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2007269) (lf 8191291199919214952470) (lf 2007269) (lf 2007269))) (node (node (lf 14563877015) (lf 1144037459715145824) (lf 14563877015) (lf 14563877015)) (node (lf 1107989974287270038) (lf 9150666047623862812768) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 69825364418639) (lf 5682272792713718054926) (lf 69825364418639) (lf 69825364418639)) (node (lf 2072825) (lf 8191147090228696973344) (lf 2072825) (lf 2072825))) (node (node (lf 1335331) (lf 1117018059967332382) (lf 1335331) (lf 1335331)) (node (lf 2089151) (lf 1022431474555158548) (lf 2089151) (lf 2089151)) (node (lf 131407277777063) (lf 8191210130727875624974) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178809) (lf 7010609516003201613862) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1384583) (lf 3506559) (lf 1384583) (lf 1384583)) (node (lf 97318390292645) (lf 1144052855495180334) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 1044959922079203408) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 6493947550754970746902) (lf 8523735087) (lf 8523735087))) (node (node (lf 14026940557) (lf 963882479503720524) (lf 14026940557) (lf 14026940557)) (node (lf 1482931) (lf 8265105227498765598796) (lf 1482931) (lf 1482931)) (node (lf 52232775721031) (lf 7969732107153134878732) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781975) (lf 738675007458410522) (lf 16577781975) (lf 16577781975))) (node (node (lf 6241394715) (lf 138555109204088) (lf 6241394715) (lf 6241394715)) (node (lf 16711622837) (lf 9372063008604333998182) (lf 16711622837) (lf 16711622837)) (node (lf 53332555800657) (lf 6493947546356924235790) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260681) (lf 8560136014899087638560) (lf 3260681) (lf 3260681))) (node (node (lf 125906229436579) (lf 8412526040109193527340) (lf 125906229436579) (lf 125906229436579)) (node (lf 1548465) (lf 1022425977399590938) (lf 1548465) (lf 1548465)) (node (lf 66528037642341) (lf 7010438369321756573716) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293509) (lf 7969930285327948841008) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1812062219) (lf 123154362794014) (lf 1812062219) (lf 1812062219)) (node (lf 8707655931444491223180) (lf 1135030263480057908) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 8190993956846249820172) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194321) (lf 7231844335302459260950) (lf 16175194321) (lf 16175194321))) (node (node (lf 801725406134829203) (lf 117656804573262) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 93091568025196665124454420) (lf 8855473095452583051340) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777753) (lf 8191183108030599725068) (lf 1777753) (lf 1777753)) (node (lf 16712114393) (lf 8191201130125690634266) (lf 16712114393) (lf 16712114393))) (node (node (lf 6241624077) (lf 1116991671687872542) (lf 6241624077) (lf 6241624077)) (node (lf 105015911211163) (lf 1022424876948422668) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101206689) (lf 7010483402019495477262) (lf 15101206689) (lf 15101206689)) (node (lf 3227927) (lf 936836689597956128) (lf 3227927) (lf 3227927))) (node (node (lf 11745419427) (lf 8265105209906579554348) (lf 11745419427) (lf 11745419427)) (node (lf 11953940559313576148996) (lf 1044959918857977888) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9150666052579048063144) (lf 6789122476433113088020) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3293521) (lf 7305793462074738245692) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 548875) (lf 3277145) (lf 999902477678247996) (lf 548875)) (node (lf 1384489) (lf 1135030262943186988) (lf 1384489) (lf 1384489)) (node (lf 15369576645) (lf 1022431475628900388) (lf 15369576645) (lf 15369576645)) (node (lf 893003) (lf 7969714097152671875092) (lf 893003) (lf 893003))) (node (node (lf 10403045515) (lf 136347495153671) (lf 10403045515) (lf 10403045515)) (node (lf 26941189349391) (lf 9150620987438333214772) (lf 26941189349391) (lf 26941189349391)) (node (lf 1062963875027697804) (lf 6789068428839538032652) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16175145169) (lf 8191075027137100775446) (lf 16175145169) (lf 16175145169))) (node (node (lf 12147925139) (lf 136348502523982) (lf 12147925139) (lf 12147925139)) (node (lf 99517816152213) (lf 9372026965513663807564) (lf 99517816152213) (lf 99517816152213)) (node (lf 12691900403601495359512) (lf 7969840193544191967244) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712016057) (lf 8191210137324945391642) (lf 16712016057) (lf 16712016057))) (node (node (lf 52229017165851) (lf 138550947823646) (lf 52229017165851) (lf 52229017165851)) (node (lf 855786745484361882) (lf 1022439170599796748) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876195) (lf 720654011879129102) (lf 1876195) (lf 1876195)) (node (lf 3408159) (lf 8560262115688654241824) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 8560226106682844512324) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 7527109347266800336942) (lf 12416524453) (lf 12416524453)) (node (lf 1035945575395639430) (lf 1022439173015715888) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941613) (lf 792714904452071444) (lf 1941613) (lf 1941613))) (node (node (lf 43432789811215) (lf 138550008930348) (lf 43432789811215) (lf 43432789811215)) (node (lf 8781505959783715651750) (lf 1080966172667134010) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192777) (lf 8191029985643268849676) (lf 62128917192777) (lf 62128917192777)) (node (lf 135256306630834) (lf 8191201127926667378710) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 3825410071) (lf 1035951068523839584) (lf 3825410071) (lf 3825410071)) (node (lf 16577454265) (lf 8855446079352376918102) (lf 16577454265) (lf 16577454265)) (node (lf 1818778) (lf 5534689832924518449166) (lf 1818778) (lf 1818778)) (node (lf 17114783935) (lf 6494001599448057430048) (lf 17114783935) (lf 17114783935))) (node (node (lf 52231030431759) (lf 1026938369496236062) (lf 52231030431759) (lf 52231030431759)) (node (lf 1135011022429913260) (lf 124804099964942) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9003074085041039229092) (lf 7010591488410552565774) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457325) (lf 7969840206738331500580) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1368199) (lf 3449251) (lf 1368199) (lf 1368199)) (node (lf 12550758563) (lf 8412724199592309817390) (lf 12550758563) (lf 12550758563)) (node (lf 14027399365) (lf 1022435875957178438) (lf 14027399365) (lf 14027399365)) (node (lf 15906480301) (lf 8191210134026410508308) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473613) (lf 1116991672695062580) (lf 3288473613) (lf 3288473613)) (node (lf 11879702673) (lf 9371981919621785370682) (lf 11879702673) (lf 11879702673)) (node (lf 16443449541) (lf 7305631306099873546252) (lf 16443449541) (lf 16443449541)) (node (lf 8121147479) (lf 6789122479731647971354) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563942553) (lf 138553767026788) (lf 14563942553) (lf 14563942553)) (node (lf 66524279119913) (lf 1144052858850623584) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101321431) (lf 7010438366023221690382) (lf 15101321431) (lf 15101321431)) (node (lf 2040049) (lf 7674674284960909033504) (lf 2040049) (lf 2040049))) (node (node (lf 11476967587) (lf 1117024657037197342) (lf 11476967587) (lf 11476967587)) (node (lf 17114325167) (lf 1022418280549646358) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394278) (lf 8191246159524894654478) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359035) (lf 8191183127821809025072) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1646725) (lf 131950455947269) (lf 1646725) (lf 1646725)) (node (lf 103915728511141) (lf 8265060178308352278580) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132727140365) (lf 127558583386204) (lf 51132727140365) (lf 51132727140365)) (node (lf 17114718439) (lf 7305604289999667413014) (lf 17114718439) (lf 17114718439))) (node (node (lf 1204243) (lf 1035940073541779532) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 1135024767532449868) (lf 1466531) (lf 1466531)) (node (lf 135804653084887) (lf 7674593209172499939340) (lf 135804653084887) (lf 135804653084887)) (node (lf 66527500640313) (lf 7010555466210603302938) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6241345549) (lf 139654889267326) (lf 6241345549) (lf 6241345549)) (node (lf 34638710399003) (lf 1022395190134030348) (lf 34638710399003) (lf 34638710399003)) (node (lf 12986944728738600452128) (lf 7305604285601620901902) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162383) (lf 855771896305139744) (lf 3162383) (lf 3162383))) (node (node (lf 8412526037914533249156) (lf 8486340038001930223660) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1450145) (lf 1022408385615937568) (lf 1450145) (lf 1450145)) (node (lf 132506789404901) (lf 6493947549655459119124) (lf 132506789404901) (lf 132506789404901)) (node (lf 3293511) (lf 846777891189915704) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 8191246185913173721150) (lf 1204357)) (node (lf 7046766631) (lf 1135032461966475308) (lf 7046766631) (lf 7046766631)) (node (lf 47834058006599) (lf 1022413883576811558) (lf 47834058006599) (lf 47834058006599)) (node (lf 109412288176133264657432618) (lf 6493992585651732906004) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13624369291) (lf 16911679495) (lf 13624369291) (lf 13624369291)) (node (lf 34637770711055) (lf 9372062981116543303732) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232238784583) (lf 7305577262904345001996) (lf 52232238784583) (lf 52232238784583)) (node (lf 8892402629997261095088) (lf 6936768487716607623190) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10256524826167014998022) (lf 139647037456462) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 134702591025317) (lf 1008923970718318670) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711885015) (lf 7674701295563557027852) (lf 16711885015) (lf 16711885015)) (node (lf 1007675) (lf 8191246166121964421146) (lf 1007675) (lf 1007675))) (node (node (lf 34636831121423) (lf 1026932871938015262) (lf 34636831121423) (lf 34636831121423)) (node (lf 4094124077) (lf 1022401787338113038) (lf 4094124077) (lf 4094124077)) (node (lf 1876069) (lf 7305649321597894688782) (lf 1876069) (lf 1876069)) (node (lf 3277089) (lf 6789194542823244169252) (lf 3277089) (lf 3277089)))) (node (node (node (lf 565253) (lf 3285391) (lf 8191327255104513048646) (lf 565253)) (node (lf 15637881001) (lf 8855274920576303972398) (lf 15637881001) (lf 15637881001)) (node (lf 5973286983) (lf 124806918537272) (lf 5973286983) (lf 5973286983)) (node (lf 7315693645) (lf 7674674278363839266836) (lf 7315693645) (lf 7315693645))) (node (node (lf 81605370723237347941498886) (lf 963865986829303854) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959233624260750) (lf 9150548933142830039098) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132505178579145) (lf 6936669403027247153164) (lf 132505178579145) (lf 132505178579145)) (node (lf 7852564533) (lf 8191210135125922136086) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972893717) (lf 1080987063388209159) (lf 5972893717) (lf 5972893717)) (node (lf 12819259543) (lf 1135043459901489238) (lf 12819259543) (lf 12819259543)) (node (lf 1826911) (lf 6124985643284297842702) (lf 1826911) (lf 1826911)) (node (lf 17114833145) (lf 8560036935707285307424) (lf 17114833145) (lf 17114833145))) (node (node (lf 1318945) (lf 1144031961552699422) (lf 1318945) (lf 1318945)) (node (lf 69823216705567) (lf 1022405086275698708) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892455) (lf 7010609502809062080526) (lf 1892455) (lf 1892455)) (node (lf 3178801) (lf 936838888621211684) (lf 3178801) (lf 3178801)))) (node (node (node (lf 598033) (lf 3219847) (lf 598033) (lf 598033)) (node (lf 33538393350181) (lf 1135032462100693038) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638077641) (lf 1022435876628267088) (lf 15638077641) (lf 15638077641)) (node (lf 8523751535) (lf 7969930269934786052116) (lf 8523751535) (lf 8523751535))) (node (node (lf 5436219409) (lf 1008908580172857402) (lf 5436219409) (lf 5436219409)) (node (lf 16174686381) (lf 1135043458022441018) (lf 16174686381) (lf 16174686381)) (node (lf 16376332484) (lf 8191075021639542636556) (lf 16376332484) (lf 16376332484)) (node (lf 17114800375) (lf 7305631313796454940698) (lf 17114800375) (lf 17114800375))) (node (node (lf 3959676955) (lf 138553901228134) (lf 3959676955) (lf 3959676955)) (node (lf 1405189058262794264) (lf 9371981942711529554020) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1843297) (lf 7969669057857863204878) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 8560118000500578123808) (lf 3326211) (lf 3326211))) (node (node (lf 1351717) (lf 1144050653250650142) (lf 1351717) (lf 1351717)) (node (lf 12819308705) (lf 124804636835862) (lf 12819308705) (lf 12819308705)) (node (lf 1908841) (lf 972855591012335630) (lf 1908841) (lf 1908841)) (node (lf 3162431) (lf 7305757426680649449520) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1384601) (lf 102263641554974) (lf 1384601) (lf 1384601)) (node (lf 130304007577741) (lf 9371864822732938641460) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827885064449117683724) (lf 5903597691702104670220) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1974385) (lf 8191048005539336503318) (lf 1974385) (lf 1974385))) (node (node (lf 5570256915) (lf 1117004866700378188) (lf 5570256915) (lf 5570256915)) (node (lf 1482805) (lf 9150593979034708475980) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 7674638245168773726220) (lf 135804653068487) (lf 135804653068487)) (node (lf 113643491687329514818043960) (lf 6936804518712649908250) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6241394709) (lf 138550008184862) (lf 6241394709) (lf 6241394709)) (node (lf 94905178115550791936065562) (lf 1022405085738827788) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123710025179297) (lf 8191048001141289992206) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195157) (lf 7674728328156437577760) (lf 3195157) (lf 3195157))) (node (node (lf 56628003266595) (lf 8265060173910305767468) (lf 56628003266595) (lf 56628003266595)) (node (lf 5570617411) (lf 1022421579755667488) (lf 5570617411) (lf 5570617411)) (node (lf 132506789404841) (lf 7305604288900155785236) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490125) (lf 8560145035292481929272) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 8560226103384309628990) (lf 1335431)) (node (lf 3825606697) (lf 1135039059036340268) (lf 3825606697) (lf 3825606697)) (node (lf 98531217785703672605851654) (lf 1044959919260631078) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941675) (lf 7231862348601457147924) (lf 1941675) (lf 1941675))) (node (node (lf 81000834017446539126980612) (lf 94566926106668) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957943849737030778894) (lf 8265060181606887161914) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929465414) (lf 8191020978444014092300) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 811059) (lf 6936804516513626652694) (lf 811059) (lf 811059))) (node (node (lf 10256777031044682629126) (lf 1080981567373705302) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9002857885867424759972) (lf 1117015860944044110) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136903762043033) (lf 8191237151226128269324) (lf 136903762043033) (lf 136903762043033)) (node (lf 139104597409980) (lf 1044919782925369370) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 34636696870935) (lf 1144026463994478622) (lf 34636696870935) (lf 34636696870935)) (node (lf 16980091067) (lf 1022413881966198798) (lf 16980091067) (lf 16980091067)) (node (lf 107598678076771388835266596) (lf 7305658328797149446158) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195173) (lf 792723700545093668) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1613957) (lf 3457393) (lf 8191327260602071187536) (lf 1613957)) (node (lf 3959808043) (lf 918829986730311726) (lf 3959808043) (lf 3959808043)) (node (lf 7047028805) (lf 1022431477239513148) (lf 7047028805) (lf 7047028805)) (node (lf 16980517101) (lf 7231970434992514236436) (lf 16980517101) (lf 16980517101))) (node (node (lf 95667176464518) (lf 138550142418949) (lf 95667176464518) (lf 95667176464518)) (node (lf 62125695688721) (lf 9150593969139103825978) (lf 62125695688721) (lf 62125695688721)) (node (lf 1080987069898653896) (lf 693631314603229196) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16980549861) (lf 891795195766030358) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893333) (lf 138553498271751) (lf 10268893333) (lf 10268893333)) (node (lf 16577257623) (lf 1135032465456136288) (lf 16577257623) (lf 16577257623)) (node (lf 69825498701903) (lf 7674512145478718750734) (lf 69825498701903) (lf 69825498701903)) (node (lf 2089209) (lf 7674638256163890004000) (lf 2089209) (lf 2089209))) (node (node (lf 6509830161) (lf 138553498271774) (lf 6509830161) (lf 6509830161)) (node (lf 12819325103) (lf 1022420479438716948) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563297027211302) (lf 7674701296663068655630) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309873) (lf 8191147093527231856678) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760605869320014184452) (lf 3408255) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651620) (lf 9372026949020989390894) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679563) (lf 999913473130086480) (lf 1679563) (lf 1679563)) (node (lf 7449927759) (lf 999880487445692436) (lf 7449927759) (lf 7449927759))) (node (node (lf 14026940559) (lf 112159112151116) (lf 14026940559) (lf 14026940559)) (node (lf 1466419) (lf 1117004865827618892) (lf 1466419) (lf 1466419)) (node (lf 16376168596) (lf 7010501415318493364236) (lf 16376168596) (lf 16376168596)) (node (lf 17114783975) (lf 8191075029336124031002) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214813717) (lf 138555109081093) (lf 2214813717) (lf 2214813717)) (node (lf 1515689) (lf 1135039062928654438) (lf 1515689) (lf 1515689)) (node (lf 53332690018385) (lf 5903651735997144842254) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178761) (lf 7969840204539308245024) (lf 3178761) (lf 3178761))) (node (node (lf 88255274378863047984037892) (lf 9150368781461153497132) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685090977) (lf 1022407285701640218) (lf 12685090977) (lf 12685090977)) (node (lf 62129454243913) (lf 6493929535256949604372) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195205) (lf 8191201142220318539824) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1138699) (lf 117656670355486) (lf 1138699) (lf 1138699)) (node (lf 130304812884109) (lf 138550545334324) (lf 130304812884109) (lf 130304812884109)) (node (lf 112713566560397) (lf 7010402336126691033100) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488510795824) (lf 6789122477532624715798) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403111059) (lf 138552156414028) (lf 10403111059) (lf 10403111059)) (node (lf 31339638464533) (lf 8855464088253328293964) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568621101206) (lf 6936804511016068513804) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 136905775456441) (lf 7674692296060883664922) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 4093812749) (lf 1116988373152940062) (lf 4093812749) (lf 4093812749)) (node (lf 103916399648923) (lf 1022418279878557708) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101272273) (lf 6493974567954688507918) (lf 15101272273) (lf 15101272273)) (node (lf 3326229) (lf 891800693324169248) (lf 3326229) (lf 3326229))) (node (node (lf 10847144907794660253702) (lf 1008900880974069804) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1613893) (lf 1022435873407041568) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 8559982885914686996500) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178833) (lf 7674701321951836094524) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597579) (lf 3424613) (lf 1044939574134669374) (lf 1597579)) (node (lf 11879653543) (lf 1144052855360962604) (lf 11879653543) (lf 11879653543)) (node (lf 963880284776317062) (lf 936845486160740400) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1859787) (lf 6789194534027151147028) (lf 1859787) (lf 1859787))) (node (node (lf 918828891447050372) (lf 1026915281966759980) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 96218744414351) (lf 1135019268766269498) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434573) (lf 6936651388628737638412) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007219) (lf 8560117995003019984918) (lf 2007219) (lf 2007219))) (node (node (lf 963853893275631750) (lf 1144031962022789206) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002857885867424645268) (lf 138554572144718) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16711884953) (lf 8560226075896518934540) (lf 16711884953) (lf 16711884953)) (node (lf 14093884496544902398014) (lf 7010501426313609642016) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 52231030431771) (lf 136347495546910) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685058221) (lf 1022425976594284558) (lf 12685058221) (lf 12685058221)) (node (lf 134705812644005) (lf 7010555459613533536270) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211559) (lf 7010591500505180471332) (lf 3211559) (lf 3211559)))) (node (node (node (lf 319495) (lf 3252619) (lf 999917870841036888) (lf 319495)) (node (lf 12550774955) (lf 1135019267960963118) (lf 12550774955) (lf 12550774955)) (node (lf 13490512069) (lf 1022425980218163268) (lf 13490512069) (lf 13490512069)) (node (lf 15906676941) (lf 8191201126827155750932) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731791) (lf 918833289090400308) (lf 2214731791) (lf 2214731791)) (node (lf 11216124826914660876304) (lf 1135032462905999418) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1080987069898621072) (lf 6789122472035066576908) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16443547829) (lf 8560226081394077073430) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805780629) (lf 1035953267547095140) (lf 10805780629) (lf 10805780629)) (node (lf 1107986675349635222) (lf 1135039062526001248) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 52232641437727) (lf 5903633721598635327502) (lf 52232641437727) (lf 52232641437727)) (node (lf 16980517089) (lf 8560081971703559094304) (lf 16980517089) (lf 16980517089))) (node (node (lf 2617548835) (lf 138553766739998) (lf 2617548835) (lf 2617548835)) (node (lf 17114325167) (lf 124804502618132) (lf 17114325167) (lf 17114325167)) (node (lf 135805324288199) (lf 8560145012202737745934) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211577) (lf 846767995585265702) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1646727) (lf 3539327) (lf 1646727) (lf 1646727)) (node (lf 97318390292621) (lf 9150422829054728552500) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132727140427) (lf 124809066020952) (lf 51132727140427) (lf 51132727140427)) (node (lf 7449731119) (lf 6789095455934860443670) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879587985) (lf 1008918473160097799) (lf 11879587985) (lf 11879587985)) (node (lf 12550840499) (lf 8412679180088710447180) (lf 12550840499) (lf 12550840499)) (node (lf 52232775720983) (lf 738667310877016076) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023655) (lf 7010510430214329516058) (lf 2023655) (lf 2023655))) (node (node (lf 1812111373) (lf 1144050653250650119) (lf 1812111373) (lf 1812111373)) (node (lf 136901614280857) (lf 1135043461646319728) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332555800609) (lf 6789095451536813932558) (lf 53332555800609) (lf 53332555800609)) (node (lf 3293449) (lf 7231979448788838760480) (lf 3293449) (lf 3293449))) (node (node (lf 125905692598437) (lf 9150395803058917769260) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548449) (lf 1022431474957811738) (lf 1548449) (lf 1548449)) (node (lf 62129454227529) (lf 7969669061156398088212) (lf 62129454227529) (lf 62129454227529)) (node (lf 3342661) (lf 936845485690978352) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9597722763) (lf 126452897726494) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 8486529193584326639668) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 5682263784414951669772) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194289) (lf 7305631311597431685142) (lf 16175194289) (lf 16175194289))) (node (node (lf 1220629) (lf 123154228576334) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 9150621000632472748108) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526963769431) (lf 7010609501709550452748) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641238745) (lf 8560136011600552755226) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10478164998020239933452) (lf 138550545121310) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 855787295844221098) (lf 1022425976460066828) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1013431976446263456) (lf 7231844330904412749838) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277079) (lf 8191291205416773091360) (lf 3277079) (lf 3277079))) (node (node (lf 127005338427555) (lf 8412679162496524402732) (lf 127005338427555) (lf 127005338427555)) (node (lf 11953940561512800755716) (lf 1022408385884373028) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 8855486620552901755048) (lf 6936696429023057936404) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3342673) (lf 891816086486958140) (lf 3342673) (lf 3342673)))))))
set_option maxRecDepth 524288 in
private def p28695 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29ae41f87fa8f3320fc3cc4a5f829201d2415c2d305a201d2414c2c3104f199415547eb86860cec07b813b023d183e328849f0c1e20ac24b47cd8fa61f32390c2c105551c4641c882688e343e4547872114be189c30a910f151a18f431b86430c8a1c543888a83151229ac4ef85810c9e08d4292882910aa1fac4188a6b151229d422a849f08e211b433b83f704a6133c801856d096d20a638688290c1e115453a51338a8e149238ec70d0e3a1a541b4510fa21e44cc5448637151944ce53d90f90cde1d34321852d14d544c60d88566a1a7160c869512f8d92195438d512d81aa02d2895c61f0a5144a612290e2a24f104c2d947218e422a32892c69f05d6133c20080268e431c845118245076e0e5c82950f38a5a18cc04a907ca1d705740b78deca19713c41a147218e422a32462d05f21c51d4e1da83868e430e5c865865d0e1a43cc87587530e4225f40a68153050a43cc4638a75017202a40d58175076a36ba3a9d0eb02a6432c46247218f121d4c42e8720918b231454651239c8a05b47b3460985ca1822462c8c52092190c31b864514d62a244ef809f0566025468883d319e544862258074a1d7231c462905f070a14a417582ed21d5447e3ae80568f8320fc3e0482b905621443f8480990121f1640787c4a23b170c300511b8c9e1c6a416c82d0c1d4466292862306fd445e3118524a22b127c33b4383848a0edc1c15113848a1892888c4090901443e3a18a8ca21b1a7c269510b8e1a1c82884c06d00e206ea883c65b0e4144162968a6b2207115c29248178ea6205a880c2e50c12410a85fc057217e0d4287fc1fd21d943f635c84d2a1f7190c82450f98e662a3287bc6e109f543d61e19042a1e74334547897d14ea14e439d8a7a8b6f160c2db50f1844608742d347ef8b12163410247558eaa20a430747a98fde20643d450ef8a3601d2875c45b21d543b6047815121d71164013506785ca419a874c39d0c8a09ea873d0d510b143962c5858d004d438e1da82e5070d4386365853d0e351fb641c87eca1bf18b424f8455012a11c286ed04b1061425e3239096a1b71c3438e50d98b0e1adc31e85a6a1af091415550d5908e2092826d04d0c1d434e20985b68c13187483342878c12183433b8287093143462a58524a19f186c292471b8e1a1c6a866ca750a8625f2865c3b112f91eb641c87aca1931c3411b83ad052e1c8c3d6883910b5431e05c80b7003601a408f50c58daa430e1ad870aa1830d3c02b90bf8f861d76417875ca17b0ba435350bb87e2108218fc035043a07140f34315862a1a7c18f409b806209b404d50b981ea1a9a85bc2df06fd42d6370811ea1670b7419e50b180660b74174810aa08f1b7c82350af888212ea856c4e70d4d42a68548f75085a3dea79fd0ad1e62086c79f50ad842e08647a750aba1563e1c21d8f7aa15710f421c8f80a15310bc21c8f72a14f07140f250a586320c5435a86bf04521802851c6c1063108f6023823b047a0812850c5870b16102a84fcf6108623daa84ed09d085a10ac7b7509d9ee610cc7b6509b97e610b45fa5099887e11042405097847e189284ac14908a2011c1108074a12703cc0855091842e0d2a847c0f30282042a846c23b0c8e422e22b862489df13bc3535089888212fa843c049088a01d2842c5890dae1a9a841c2710fc142063f0809d0c8e09ea3f0c03101351e5e4278796879f0f3c1f083d71f95000e00380030002015c20a87570f9321343f041ad86e206b43c3c7c910a21e1a1b1c3ab015206aa1b0c36106c601d24e0c70d075e2d545ac8722835306a44e0507f88b210823e3c8550f8d12f64088564896f12dc03684bca0fb127422a8470a0f70e8c38b507985ca0e1c83bc6230a5541d624e8566a0e708fc1ca838294a318cc52850718c8a0e8c13f506f8e1a0eb432e82370e422d641b645978b021abc31885968b4b161c2d2506d8c2e1c5a835c6e10d4d2d5638683af029e0e3c11a836c835306a45aa873d16ad41a617286a69023412c4085067876a0dfa832c1e120c7161c20485aca0c30e1482fc6230a51415e22b8528a0a70b941bf4b5990ae2d2642887c894a3025412d475185b20da20d4cb5703521ab454283a116ae06a43558b490c7a1aa438b41a996b21d44560905303520ea41d88a5112930b94429c24506fd06a63a88ac120a62d5c4a481a9150a0b7c35d88530c2e190c322837f070a2bf45098153013e06c4296809507aa3332429d0530e2e2d5a0d4cb590a761b0c386871f10ba1d4c3c488530eaa21043a88ac120a62d5c82b86ed068a0ed4172838106fe053430b81b103521c5c086905d8d360cf282bc8530eaa206c27e86b90e2e133c313863d0c8a0fdc5a48a130b02165e0e98596a0a70e5c5ab475196ae2d64361853b0e1a0ebc38f88570ea21f24829814f07120db41b5823505b2284c1d28a84a0a72d6429d86c30e1a0ebc38f88570ea21f245ab905320ae05341b6836b046a0b645098a8520b7191482cc6bb0e2d415e5ac853b0d861c341d7871f10ae1d443e4814f1dea0db411b83bb14a1415624e8564a0a72d5c829838d1509414e35d87170c8a0e3c50950518896180a827c2e507014136428882aa097215442950498d721c5a0bfc09502fd411e2c4866904061732822c3f3084d410e36d872c8bfb14c422a8413092d17ee2fd80730bf9) (ReplayFast.packedGroup 6 0x29ca8f9c3770d4d47c636e86a6a3df1afc2d251ed80fe009a8e4c66b239147ae27f86eca3cf0edc8f351e983c2169a832c6bd20c9479e12291b4a3cb1fa437651e38152197c14a51e18302061475551df8152197c8b751dd8c4609fa8edca8b071a2b2a8ecc06b00de06ea8ebc5cf0b4d47565458391142d474e35e843f0815474626984d10d7a102a425c8171095473e03484c0a39b053c1b551cb85be0c62139c2730c4947261df872ca38f1dbc3ab51c58c8216b28e1c3b9237147061cd8716a37f08d41b64a75a0ae054c53a51bd847e0dfa8ddc089017146e611f91b4a36f020c3f051b5872642da8d9c3b710a546c65ac871ea35f115c31f8409230a15ac24051ad89fa1ba28d5c6690b8946a60e481e2a34f192431251a587e2107a8a5d1852296102422885210286135a8d1c6670dae110c22885c4a343199c36b85cd0b8a088c302519f8816133a8cec0f72169466e1fc87df00ad466604380b2a32f126c24b5195845e17fa8c9c7a10eb146460a0810aa31f0b641b5518d810e02e28a5c63f2295462e85c810aa3131d643d082bca30f1e4c1fc51858812133a8bfc11322f71de43a751718d7a133a888c63f222145a6043912ca2bb021c05a515981ee0552163c2c7058a01d21b8c2d906e105fe0d8817ea2a718fc35e914b881216922fec49d0bf9450e06b80b6a27b03840dd512789ca1482892c2172181432611685fea18f1d643d082bea10308dc1b84f4d81aa02da53ac2ed2249183e22a860e850f197c14341ad8e1e06b242ac04322fd21462c39170909f0ba47a647eba2721faa426c0312101211e0668a74908b1b34893483f8cba43222fec6570bf920e62c1917a906f05bc8b4482f82da454a3a8c70f0ea120b601e913c9047160c8a1481f8c76457240ec63b22b10a66023829890330b948a545178da6145a407c045218d0db6387836c8b2716042c945b38b0616ca0ebc02d03ad075601681d487f700bc1fd43f9805e0fe21fec02f07f9025e0148096822700f40894111807a044208bc03d022d045601e8114821f00f4087410180560402055c03b015502be01d80ae815b00ec05641f3807e07ca0fac03f03e907c601f81f083f300fc0fc43ff805e0ffa0fbc03f03ed105e02084168833010420c44158082105238fc70d0e3d16d62c185b4838721440e1478590a21e12405c85110391f9642a88228fb720bc3ed479b905e1e6a3dac82f0f691dae417876a8fb320bc3f247d3907e1f623bec83f0ef91dc641f87708f571f4c3d5478990321e22400c83910591ffe41c88368fd3211c42247b9908e1ee23e8c847103d13163e884c48fbf1f443ef47d78fa2202a3e7c7d10ffd1ede3e887e88f43203c3db479d901e1e823c9c84f0fad1d8642687ce8ebf21343ce44c5900213120e1c7930385015e3b080568eb31d7c02b47578eb2015a3a7c75700ad002e3a7800aa307217c39151078e1a441a1b4c70f06d10dc6387837086d71c3c1b5436f8e1e0dba391c70d0e4516562c08594a0ff012483f5177808645da896c043225945262c49148905308ec41450b5808a42d204dc0db013543c62c390f0a177012485d50e9847e43a2870c65b21c1429e10e90a6a11f00cc84750938066424a841c0812105081602382048847012421144278092109a210c0490841107e024841e884b01242125045809241120f2c03503c9027e018809e813b00c404e41cd8b1a07321fac58b07e9042e019810a8173010c05c45cd8b12173208fc045023d02de02180b68167010c05940b5808602d2050c0310141169e2c385a68b57161c2d545cb8b12172a2e4c5890b91171e2c485c68b8b16242e241e3806a078a0f5c03503d5079e01a81e683d300d40f4440b806e102a2d4c5870b5116b62c385aca2f3010c8bc51518c7645423f7c0470fdd428601b90a0a303033c860517f816602240458624a2fb1884353517b8caa16d28bcc0d722ef022c05a5175848a0f0415542a98086011c1544b11962214f42a189ac962326842a08b10a2e7012427a51718b1a18840f3827ca2df115424e8498a2db1b4c27b516b9a2239140b58f66a2d3055c0b58cb68a2f145c27c51678d661a9a7a6d139004203dc10283429caf395c0b78173192d395e72b816b1a453c967928e0b05ee3d328b2ccc31c02458e0bc8f669d9b36f480a8491201d39f67b08d7d09223d8a6bfcd7f1cfa065476651619daa3a140ca8d86a2bf412c40d515d859e0a0a8adc12d21814566167823f04f91e9e41c87a6a2af057c5ea4e499d8a37ec0af8cbc8ea308dc3a8429183da0ac41484821806600c401a88208feb20e43fa4d159c9234540b58f6aa2ab454c660815f1d91454e0ab816b195d208670a8f1f02d6335a3ddc2fb104220e43dd5151806200d4161823b04f9453e6bc82f71a5545361048c16a2970d6c1da833aa29319842e34825806600dc26b47f3904a211c3f9514785ca0cea8a2c8391041450e32a85b28eb720fc3ad805694d729ac02b429985320812401c8030ef321343bc5141892244fe27088fc8edf213c3b7513d81d2044289dc2bd069e1f043d95139808a011c1a1483d8d5e1a66423883d0d31201641f88048ecf21343b34763909e1d8a89bc045008e0cfa89ac0e100e9248e491892500e9443e284875d80ae1d744034a6b94d61d6a53ac4390266158c28484ad100a)) (q (ReplayFast.packedGroup 6 0x9a94fc7ff0ce94a7637886a6a5371b541aa90b2a533412c38d50dda1ba1c6a94bc457090147a632091e8835306a459d46ff8dfe1bd4353528b869a4a2c080529585ee0752949c0f90d4d4a4609b810b0d8242d485886a683ff090c0ff928f8cd20a9a946d2870e9d122e07481008907122c30a8482a5171f143ba52898c82169a3d1c7b70f454a1e3af81f1050a02ca942c02901921d3a941c59908f2102a940c5bf09d6108a93fc6170c46121a93ec021003a055293dc05500a212440d08415022a49e63db8782a4ef0fac1fc52758cce1cb2939c60324e301bc290526f81c61302934c0690a41497e06e84bea4af1a6c2694a738c8e29ca84fc1470a413d863af81f09ebf01cc03584be9e5710c43ad497385ba49222f8c6df0cd2080c2e3447d8c2a188c13d447588ea11f43124341842600b401e8127223d0ce61a086a30671146e09780e909c2044a0f9c5210d661b4435341d7898e1a9a0dec1bd1eca07cc79a851b01c6036c7b1843303ad146e0f98f35085217c47af843708663dac7b1868b097e146c2f88f5f08563d8421b8f6b03e63cd41169087002206f47b284290a16107a2f8c1f31e6a146c01b89731ec610b421d8f611ed608b484341f38be23d842168f6303e6330c2158f5f01ba25ce0de8f65099238047b3926924bd17c60f98cc3213e06f47b284290be23d8c2198f5f1ece495c85d850b09ca13b42dd85c31ed2154c9288f2b1cf63da41588d7d055a0a2c0d189728efb1df408945f183e6330c84f80dd037a3d9421485f10a16494a2f8c1f31986427c28d803101ba421c0de8f65085210942f885770a41427e0de8f6508523dac84f843b086e3d8c7af80dd08f6469428584b8a4db068c73d526581f61a9a931c2dd0d4d07260e481e6a4c30c1c08543138452008485c831322c7167c0f34bef8b4218120f9c1bd1eca10a45f7926122c638040f98f5f08563d8493184cb1ece05f47a883050d4e16fc2758424a4c7146c8498ecb02ce3d9a0ebc1d71ebd49867b5843703e63d7a406c5bf0c010c8619683210d4d11ce19886a683e7024c0de8f6503af13248b241bd88723d8c40680d71afa075c21c8f63101a037466180d71afa01e40718f3500d607cc73d84351ebe00dc2178f6107e2012421e8f6b00a6013c2148bef08ba11cc23c841f0842136436e85af0b76170c3128f2b24c249b404b81bd001206fc3b28f1f0efa16840f281e7022209043608195004e1a9c07d8ecaa4c309341288f1f0b42071c0f2480d886a3d7c2178f6107e2012421c8f63087a3dac28d842917de44841118229045a3cac78f8f35037e203422e847b08e611e4661825124c235f421085bb24de1892930c04f00aa0a2c03c926503e120361f89263081507ce0f98f6683af10f47b584351ebe10bc7b083f10852102c2d08f1f0b1e10e47b180550842498c2d785c301ba038c7958cc31e6a06fc14581d683e710bc7b084351ebe10a40f990ba8bdf1dac40641f3885210e47b1842f1ec210d47af83f1087a3dac02a85af0b76170c79585ef0d0e49c425980d701ba038c2058d7d19863cd42c785a105163c7c0df81d784a207cc93081d6a4e310a42178f61086a3d7c02484391ec610f47b5851b17de448425d8229045a117423d847308f23c7c79a8cc30c4a06fc128926d1afa49be04480b4a4db013c02a828b00f207cc932c0970ec61e7a2f7c42f1ec210a421a8f5f07e249947b485510bdd29361d190488bdf10bc7b0843d1ed616fc2dd842908723d8c21a8f5f07e2499439685c31e563da4024851b0bde035c0718d7d055a3cd41458a41149a150c4b945efa24217bc25f526589e2107a28dc4290a363d9421c8f6300d210f47b5926524a549ae21085e7097d49a68b2847b24cf020404e52658a363d9421a8f5f085e3d8421c8f63087a3dac037842924ca134c1f8859d0d66102c2588604a4cb146c7b284351ebe10bc7b083f108723d8c2148137083e108436e857109ed498e21085e7097549863af8794a4bf058c765525d8ef2044a92dc40924b31af426b451b8a2201a421492571ec649647af84371ed6146c92952598852144492b8f6324b2144492b8f630852469484f806f0812147c3438604a4b301a428d84b8a4af10a421684331ec246947af525585d2009a929c687097d494603f80d101691c7682587c70e39493e35286a1067d1a5e387869710021f2c42d871c8d2f1a4c34b924da1b62d641b4524b844a079a924c6d50675448601b9120a48f38847098251191149163f486eaa487030405f8f36a48303340618d769c2f00ac017802d1c2d48fe36f85cca47b10e462e523b9e763f842b18fdea4731fa442c5237837e075291ac26903c948ce1d5823706c61e1c1b65231a21648be4088566a45b0b94835522b80da06ea914c6d522cd489e06c80a0a44b034c05b52238cba1c8a910c1951af9487e172833ca43b085488f521b872e41861729060a43309141c352179006141a90ac6c30e3d484e1018342a42303dc08f4aa78466478a54dcaa7093a2a6a907c6c10d4d48361cb861720cd482e22886048d5f074c3578594a4130ec438f520187624802903c353240b0b7485152038d2a1c8a900c65d221547fe37d85c4a37b0e548de51fd8d8a1a628fdc2e7040947e611d827ea3ef08ec15551f5856206bc1f44a7384761892534ca69093a) (ReplayFast.packedGroup 6 0x3f341f583fca73f1114211539d829211443e9c7d30a414e6e17482070042306c17f86a7271f1af40f346bf87ca3cca35ac1e325de079a196c20718361ad47e08329065a3ed410782091fb24e3c7c846b58d6a306c106821304363ed47c88fd9066e1afa9ccc015001e111c89a539581b2027235fc59f25251ad607886b501f2428a35ac6bf1fb21ad41038c1b06521b7c7da938f04123e4293bc0d90fc11ad635a8fd90d7f083c10d8fb506523f0235ac2ef01e2388402a8051040e039c00d8c1b272a4a4c35f86b524ee18029cbc0b51b394e5607880f927271a6c1968318a4ef01b4222844f08963f3c7e88fcd02021dcc3ed927727231174232809d19d54e3e010929305fe458a2f7c47b0971151606184930aa602b42f78544a71b10b420a538b8f8a1e0219ad293023d0cbe19783350d4d1f4e3e9856d1fad4e260c49387a4a236723e9c7d31fa94e1603f80d101394e06078811e8fa71f4c297857b1e6605cc0ae8ceb1dca1fde88192668fa715ec79987d301a24e023e9c0bb0af63ccc2a78d9d03224e1406e8fd1092605bc71084c91f9a10cc23184a90ff61fdc3e9876707f2001c05653858af64e0e799938182e633aa9bfc525011e0552449c895112601d2795c0411e554df6007801500e90c3e006801300e90bfe18782ff0d4d4dee9499360a6f3042c35990b8a6ef01041f5919aa6eb08bc30053738616423a041c083010a18929b8c4e926d54dbe2d0840aa5db0874976536d892202b29b5c13d24214da606887e0a0b700c406c80748fc710ac1f5841507f21e4c3f143a5874a416a9b3c42900da1f5493b845d01394d962708110a6c7094404b4bef88962fba2cfc59f063d4d8609e84e9023d4d7e01f935d8eb24d6e3e2834a83eb1e740fa521d805a04a401e843d24394d66109834aa6af08bc11385a6a6ab143c35984d48f1b032c3c65353897e12e49a8c6390911469621f91a4a69f00bc21a911ea69b01f4055482f905e31fc0ad8c88981b18842c3858d181a027403580db03ce09ea9a5c4e117a531a6631855918d14bee04390e498574cfc97d4c0d8c4230325dac64f093e4aaa5d8cbb1180630ac17c8bb4a29b02fc5d14c0d8502492c13f4aff8ce22fd2541c12301d2043a540c5d115fd29fe2c3858914fe2a0c2ea8a8097ff2ffc8a68c0ca69300240ea534785f248da9a2c6890bf5305e0688c16a0f7191434e907aa68700d40188280869b447c373834ca497161c2c6924aa673033c0608ba2950f4ce45434bb1a6862edc1798bb0a6870bd417b8c04869b1f0c1a64bff842a083c5ff5341818a03345c0533f8026016404e4c29861a4c0a60bc07f0165303e6078c290416305a607c219041e303a98bc443262d4cf63388c249007200c282533b8216134a99cc5d115114cde4038508a66b424c02d92fca23b04dc88e53338ece02aa981c5870b1a4c0a998d32f1666177459d532f8ba6175459a532d80360272995c59117e14ca60928110a64f1f6c3bf53258196431a991c041007a2f22990d2fd22554c7e35085890b16108427c531da63a158c2b08c5ea63b314c2af8c4ea637161c2c693198452079a98bc5890b1613942115315888e102a89bc6a10d4a44da97ec03325f94c4e2269269097d4c4642b8b4906d54c3e2c3858900be01742ff4b6996d22e140b58bbe96d305bc0b98b68a61b4c345fc8b8502d605645df92db17c14c369868b6f02ba05bc5b692db16d14c360b9816702f22f5496d8bae97c7319c0ae8be28f1b1d6c3c65193a3260ae2985c31f054d4c2606e84b8a60f081419f53058a7a266a587c543161d4c0e11381e6a6032fac5f282f7175d2f466258c6109c22f4297fc21f04092f8e5f18c6702de05cc5e08b8925fb03cc97dc08121c9038e227868b01c612fa97cc6b70e2d4bde32786c321b547a635f91e8a16b111485a5217a42e044a3aec75d0a094bd61a788090a0d4bce3ac87c521214bc6308861705554bbe32085a4a23b03c408550b5844644723c6c78d037111ce85a8472a5db07140f152eb81b61f82974c28f1f694b9e17286df06794b960f3831f0452171a971c2eb048e0dfa970c5ad0452169296fc4a5094228da96ec61d0c2e17d434740118022415a76dcedb19aa057c7094a758c8e0a02008c01105be1a7c53a840109ae4b6e0a190928b271aac2c951ff8da247fc3534fab9a163eac1288fd6a5b3036424352d781a64662965c6b3259547968f28858a5334a64420520f85be483a96ac409215a133a969c5890dba483a422c58310894b460d08d7aa59f16cc374840d09fa13ca966c54b0e59433e2a490430a92433a965c6d520d14b2622a8496a58f177437452c58d6648b2906c397241a4122961c6430e2d4b061cb9066a57f080401352bd90b21fa437450638d7a418a95dc23f072a419a95cc6bf03c24ade1cf8316a56b151c29352b3840a0cea3d5c7ab0b294ac62a391028f631d8c3d848358fd220d2957c14d0a514ab6225840aa557104c870853d10b61fd424b52a98db6498a953c23506d14a9636f86a6859b09ec14082cd013941963239064a547115c950c45908154a7e3518316a48b4a7c42d51af8a8e13ca421c6bd235e440a41dd24510b1202e2ee85950f561baa2c9c5dd0b251eae40588428bf31eac41d45f78c7e120424485a501ba17e42fb807483b70a0c13f81db0482))) (q (q (ReplayFast.packedGroup 6 0xa0c05d917e814f000c7e980551fb210f471080a71f22164499342839c42006c37b8fd105061bfe23d809c8def01547ec80031fa6166c71086f700e21bfa37bc43d00a21c02245ce8f00361bdc0368441087e3f447e693910206000c7e98e21007a01547ec843d0b3600ac0288021223e1d5c3b9879309160ffc177858f0b22079c7c84701807a00ac38087671e651c0606687008ecf00f401581030eba153c0dd41038192040a37bce2105fe1bdc79947018ac61d7237bc6f709b23a3c37fcfd500aa3f640018fd3087a166c71080e7002a05e4675905b028a3f0437392168def008c20f46bf8dce141a1afc2ff1c4107ce06b80b4815b1bf43799292800738841af859b00aa3f640288015001e051c0fb8fd108760cac747803d03e63f3c0018fd70ade1afc82d807519d602ec06992851b3a1d9c2488079015a06841ea8fca8d7f051c915400383e63f3c1958e8f007a01547ec81f71fa210ec0a3859b1c4200ac02884e3091e000c2248fcd07d610543e485bf8e9e4a14081c0c30205000e24784e3007a014400a800f20b601d467580bb01a64a140018d9d0ece068c9b641f386563a3c01e80551fb207dc7e8843b028e166c7108051002a003c0118c1b0886416c03a8ceb0176034c9428d9d0ece01e40af8ee501f607cc7eb81a3092602b20f9c443028e13942b781f308450cae1958e2083ef11340fb459b9c4204b47e0812b0d7d146e17b83508a2b12d420543fb85ee4d6202ace2100aa0d7e79982ff82de3f52052d11f0efe043a02ace2100aa0bfc74780a506be0a0e67581791fa909e613c861705050d7e0918f9100a2039c00d801520b603643f08147028a21341268fd31f820bdc080876d0ee61de43cd92371f6a08f42e1851b1f9d0bfe00a80f71dca055c0af8f3319d604e482d405580da10a4222844f08a2112c7e78fd11fa63f34097805505fe3a3a02ac4511fa6112c7e684451f9e0fac2278fd1085201b400d84e100aa1f249c6832d89224e5a17fc02b00a2006c07b8ee502be33ac928809d1b3a117417f40a59c420294747832b81ee3b940b18fd485ff030c9bb4103a70e33aa052ce211836040c7e7832b1f9a029421a8fd308663f4422281f71e660bfc60d816b19d6003c84384450042008c20f84210a2a16ec93584b903ca098c23a42ff88663f4406e816b19d507de0a380e126f9029660d81031f9e0cac7e684451c4202942c781f70b1e111409180e700460bfc1ff87d50ef2107c26c811285ff006c22e809d19d611ac7ea41f7824600f4015805101ce005405d874f00ae1de43ef83ff05fe07dc79942ff80d2416c0708ceb08ca3f420fbc16b19d64e2408740a582063f3c2228e21024600f4086802b00a2039c01081e705de0b8c245876d0ee61de43af911f01760bfc85285af0b863ed407e810f03ee029438042ff801e02ec843802103ce111460d835f0c0216fc17f432b888a00842d081e705c61b0485186a70dee2032053c4e1024600f4015805101ce006c01083eb0656122c17781e70b1e0ff43ea87930f921de405387568657138401e805101ce006c3b687730f921de488f80a7882a4d9405d80a7272d040e081842f08563f4c1958fcc82073884091803d005601440818fd308a20cac7e683eb07f6015c3ef832d0b1e0ff2196c021065a079a1fdc01b002a003c05d8075028e3ccc05f9396865b3884081832d1fa50cce089927908310cb6171845118361b0437f8319273a4b4c300432b88a2008460d85a103ce0b8c0eb86ff0dbe1802081c12301ce008428d877b0ede040c7e685a103ce0bbc08041038a361dec3b78123264e122c2c782ef03cd0156091803d00a2006c227844b1fa23f34942936719d50146010820700aa0cb4747832b1f82084c10d8f911fb20144222845108963f3c7e98fcd020638843bb82ef03ce163c9934103865a3a3c1958fc104363f6402884451f9e11447e984e108963f341f5844f1fa201b41098f91041a3ed400d8c1b06260ccc7e5927b272d01461958fc104363f641098f91041a3ed41968e8f00aa0144026820701ce00840118c1b254a03cc1898ee50d36170459582850daa1b84199860108463f2c2c7859b0b423f3c0cb8fcd07d6043c3bd877f0f261dac1fd934d08ba367414f938519d609fc23281e31fa2040c06b937ca64f0fac28d932707f94a9619592a505c6428a952c02106563f0410d8fd904263e4410381e722c6168426b4b2b8042081417492a48fb716f410286650c051f662d086008eef0fac02a80510eee122c2c787730fb60ff23bbc4e100aa0144245876d0ee61ddc3e487db0fae141428386e3273d1c068ae8d9c8657306c174939b1f22082410a8fb51fb20cac3ec86a70e021af485a47d986b63f3c9cd8f9104123ed419582151fb20ba41968e8f00aa014410380e718362cac228939d09b2044c353877f098e1f647e683eb083216bc35e860096573f3c9cd8f9104123ed419582151fb20ba41968e8f00aa01440738c1b1fa61384089877b0efe1e0c3b787930fb21f5c28286a709f21af435c939f1f9a1334710810103a22caa9cfc055040e0fac20a841907f216bc24e8601089e3f429cdc32d1d1e0144073802327361b7c19586d50dc23ed41078fd9273a3f4c9cf8fcf09c2044c3bd876f0f264e84177830d020238829d0c055040e00840f3858f0b42) (ReplayFast.packedGroup 6 0x45aa9ddc6530ce94ee66d98f5903123a929dbc3c1129145ae9da81631d8945968b5916502de05cc64553b59bce05746fd53b39e76389c0ab8ee8a763012420e80268443088410253af81ba0bfa817c413205d4eb63f28830a757457415253a9827a047a9d3c203251d484e36f9212a74b023c0408486a7470ddc29453a1854e44b4157539f8c06169a9cdd2e100e6112c9cd50f1a1e208129cec20506714e6e0f185a6a73343c49cbc5a720a216b2970c5ad25c2078a9c8c081013d0a46330868f0522452294fc69b253d090e2e78674839b090c0fe81cca71b116c013538988b2149284bc457212d4e1e41d92f6a48b193c31492f70bba49129c0c62f0b02074c11983910eaa1e945285377847618ec312536fa08e17c49b6c445083d122e32e85430152122c39151cd85b20e348e652a785b20e2c95352f5826a4bd22fbc6b10bed040e1168102a6d3084c9ad536388564dda8ffc58923fd05fe296817e8c1f18ac30752a5826a4a929acc12526b1151603e854496571fbc5954c0d8c263032948c0f125214aae32d92aaa4e71144939514b8d7a452a428c61310a14ade09492b6a45710f49154fb5808a3ed2406c35310194d1e06393628fb7088c3ed43cf88b20f3a94ac209268d30ae0188c2aa3bf084c94a45858a72477a0e1c58503851f6611487d8a4d7111493545a184521682941c44f25051aee1cd86baa2c708a48b15367826e4e025f7c22917dd4d96225936ea46f082491b45938c52164a4b9c35512e5211632b8844a46b089491a52438186490a920c0cf2481461635e918490731b2441c482d824620b2411c6c910450a6610f829890331b5440c533381820af499987aea4eb01fc9b450bb8dae49d2853c43f21750b8e01a90a685c30b8c17052b985ba0d4c95c4a5fa08e080c865422b8456297a9a6c22503c54cbe1168604a64f10e4067874ea5f3037405052d38d7a16aa3ecc44b0fb14afe26686a6a56f13840768112a54b1b9c1a7528b8dba172a940c03d02521d6a8f7c1e323de0792003c007015d49ee02392bea4d7170c210526981ae45722d0c5a103cd497631d868ea45704d43738508a42f036c17f51d381aa4662081c68b24de040c302517f8cde12ea89ac15f193d42de8d085faa14b184430e827a8f1f1ed43c750878da613ea836c08f011a1892831c6bd00a11bfe06e86fe85c30b840134fd981ae12e27ebc6390c493f4692b84d309a2474c27c4fcf8a563f360a880269f6b04e489a4c1b81aa2152236c45508d9203616e92b68fbf110421047d589a2133c3609092855b01b493442a5855a187415247d38c7a4be235dd0b70d7641b23cdc85f22151e0e1dd833c8eef19ac1df824507ce0aaa3b6cdd109c2371a3b3c3b1015234ca02ac05509011c0e37084f8822f0b941da81168917122c0d54701a23620442b446f981a64572245c78910b90c6634d86a306310ffe1a990b2879f007c011835f82aa14a2196c69f06790cae06c82ff81021f8208bc35b067902966e89037092240ba02ac6470fc2120a029c6610b89014631a85a68007000c74780f10655000e001806f00e6306c02984d900a2048c09381291c423f047e980a50fa50146029800300e6136403780551fa61f4c37981171f82014c26c800300e601bc02a8fd30fa61b8c02880e718360bfc10e8f91065a42e471082f725150cb602984d9000601cc03780551fa61acc3e942ff822e043417f80fb067d0bfe001805309b201cc03780551fa61f4c359810d183642e417480fc822f014c26c800300e601bc02a8fd30e121f4a02ac05309b2000c039802309c2107c7e7405380a60d7c02a8f32820718fc83140558afa476400140539fa201540948fd3024638840938fc106be3ccc029810301e63b940738117032e0f3a081c003045e3f641138f9100d6006c3bd879309923f342c8939107fd015601e805101ce008c2458e2101e603d477282ff02060cb4088877f0f0601543eb8fcd1faa13247e9855d0a090cb6001806b00360cb237bc2630c49122e015803d0006014407386f70206122c88f877b08761dbc7ec8229045e3f047c882f702011bde3bf848b81ce044a1afc48b1dca03cc1af45bf837e07c22cdc475013901560178433223d000e02a8f33000603cc772848b82ba3f5220ac44300e90bfe214843b085a3f647e78c1b086610e47e684151fa501560018015027e015482d82ff19d5105626392810d4d0bfe0798ee502ce3f520fbd32f035101560368003027e01540dd40a58df21c0c85c405580aa15ec7e94055885201b40fb8fd1000603c4747803d01e63b9402880e70036008c09482ff1f9e10fc7e6802f065a105426c80550149105601780f11d1e04a401e805101ce04443bf8103223d0cb60ca939685ff000c0fb8fd105fe3f340788e8f09c204a4214806d007a014400d848b250a33ac202809c85ff03c474784e1085201b400d83eb05fe1f24196841485ff00bc0788e8f025200f402885be83ef000c09f80f11d1e005400781f701c24e647e980751f9a04a4214844f08823f647e784e107d6122c3ea82fe8917000c0788e8f01ce497217fc00300420ff42c785911f22041c0f340038656000a141c5730375029e220841e80ab107c22081031fa1000e747803d00aa3f640018fd3087a166c710802b00a2039c2458fcf09c20bfc79980a71f9a)) (q (ReplayFast.packedGroup 6 0x2acc0d8845d0a5a12943158567102a1fb43ff8aa5096e43cc22a865120fa445462a8c5113ce200404982b1046241c2a72d4e31566260429c8aa4a8af0b3ca2b54e38e862b12a70c5330d96446aa6fc6c30e3529363228a4c8b4f1af42d354dd80f202aaa6dc26d242d536613392eca9af112401b804301aa08aa1cec39d0ddd5356293857f238f04fc84940eb825e03ac8e354d3997e05e46fe52d5a206161c96a914aa9a3027c9c882490709533e00d80690215514e33f8082a88b18c4a29536fa88a4dba9efc16b27bd4a9610d92a48a8b06742a24011803200428a5c843229550ae31a942aa9171b2ca45539f87764e7a2dbc6c90b6d144e2a385128d5f18c4357528d807e4a329afc02d26bd52561609494a3af01ac30246ef8c8a412217dc7b90fd20bec8eb86ee9caf395c7c48e0b02f2333aa66c44d0971509636b9424a99708d41c7836ea9931624330868f01060b3c97554c78c864162a62ca5513922c7c0d894c3815214e46c454c180d212e282cc3a120b120d62ee92c7106a19442508672a97f3d940c48db8a97b27142ea89c8a97708dc1b451158c5644529fbc65109424fdaa5cc525296f185482442c385864972a5ac3f1081552ce35e92eea963128433b54af8c9e19ca3d8c7b1057152b62508b04a0eb14dc83a54ab8a6e4b2624e92c8a8571984a1551ad8d7a454c20485cf235a133aa54c14907d143be35e84d709a6101c87754978d82133c2698405292d529e0b68de0a94b07142d0462f8b0218bca5054a3898a002aa50c70f0cba08dc400549f836212942968566a93b164c96383f709fa133aa4dd49b02fa05d4661549b9ece05c468852c78d564b1a56ac4a1094a2b52531c4a514c5526622484d6a92f042403a5495847609ea8f5c6ad23d5524e27f8564a92308ec33282c3054d523e27b86dd214d471e8e38100a91b175442250558a6e4152a45c65b0a7a1c8aa42c65d290952261c68a2484d71b7433485c684bb09741358624a90f116c04e54858cb6290aa41c6610b91520670081751c692a9e1598aa6a8ff02a42a18dbca8fb0e44a3dc23305664faa8f8c58923e151e633086dd0bce1712a3bd3b10b991c863358720a8eb01a416a4145828a06eaa39c44f09711d5611b8754a807152ca0153e38e1e08d422a93e2a8e31b0c88d539581024e5286dc3b121b54c4632d814f075e150c9888722a8df0ebc953524d875a197411b924ca8db0ebc5aa8541236151ae8368154a8d3053c1d7931121b50bc62ca82f10dd51f1e1b787c71035519e16e83530675434659d861b21a151960c88dae8eab197c22a8754a8c70b2415254618c3a09fa2d2c6350b49517e31d827ca8bb1164295545b858209f29c6d389271a1492a2cc65b0a861c6aa2bc63b04fd5156160827f24a247da53cc2cf0c7620a411d8a78a8a7174c35745b78caa16daa28d3b725c60812a27c84f01ee0d5c19e541180de0d5ca08544d85b208dc1b74b338bba2cca979c21725e5512e22b90d0a89309e432081e6a74f0eac0548db8a73f08ec16093a6a737078c9cd939ea88f034c05a4a7195e22c6424f8b3e94cf29c453354458a960f1a92ac2e724a929e6928827e94e329e424f8a70810b027c9c880850a51510e36c854b21a2149c30f845b28010c0e18186a6a0ff13ec221907ea883152c295543f82ae38eaa1ec03500660c72a1dc65b08aa1a5a966c66b16771b649664b35966a174c59d53059e6a3a440c48d9e961f087410249a5934a150498249a5961e2692a1bc65d286d50e62c386b720d14236332908ca86f196c52051138cca444aa1ac079017a025a9bbc66526ed50ce3359112a86341b4a00542f829e48caa16c3790c4950ae2f3868ea85336ec75681891ecd475e0e786b723ad3f762b08fdca84f05dc6544a139416174c50954258cce1712a11c037006a16b2a10c23b23ee4e84928941ea1ff43fc9d0541f838a09f2a0ec6392837115c24340fd823a03f2a0cc6df067547f62c191fca2fb1b848be54178106027aa0ac61f0d4d504e31f8486a2db0b8435345138a2645b20e6c01d05ce07340fe81c70c364e82a08c11f0679503e21d875aa81b057c666540b8da21712a04c5cf0be14f1e02380490b994c9e311827c915722ac3ad4f619ec24c9a326c64d278d501e0e28204a80b19342ea86c50b69500e36c84f288ff0b9423f510187864402a00d26502a90a4636f8290a7ff429434753fd8ca24fd29fdc20306754fe619182aa8bf317e433b480b80e201bc30247bb8c5a074c2ee880b0b2a1a543dd53f78c52177433953f5893e19ca9f9c1571de50a0630a862305014fc601a803104f10f1e33583c7208511862308676a7df007c0118154a7db06446cf508b8c72422a9f5c0950c6609629f4ce231dce057c67653e79c7a34240b58f58a7cb3cf476281991ce94f8e3198800a7c335ec73c81a31eb54f7e0bb81791eb14f766c38e8503463e229edd3d71d4e4f660c88d44a7af06340c48db4a7ab4f440bb93d39baa382c0d18d2aa7a3333c63781a319394f3e0b08ec6a79b08fc16f839907094f2e0c08e98a22b194488a53c9832235029e3c5d50ce94f165af93c396a2174c5ab53c18bba2d6a23fc3c3070e187487a447788ee11fc31253bf9de63d2c0ac8cfa901718a440553bd810602729dac2cd01020a029d9c0db014145ae9d993b502de) (ReplayFast.packedGroup 6 0x557e1cf9540a663161c2c49330aabb03c4872555b81e24d82aacc2ef2239555e34385fa8e2f1a741ef8716aaab187c292554397e2543609f913caa07010caa147ef8b12162ca8647838c3218843f787830776540a3c1c6a10d4a06ec09c8782aaa709c40f454ed8b1a162c01894ecaaa3087c14d87ee8f831f041fdc12d07f5553e14e9198aa9b03fcaa5c69d09ad552603f809aaa8f02fc0658b96a9df088ca7745d18ba617444e355458086011c1575543806616342c5808701e6009a569ca91071a2b4aaa0d2fd00b20bfaa9fd53f188954f6a9e8bf2a47b48f421e843b189d48f691e8c62aa7f31742d88c12aa7b2f9c2d88bfcaa774cac5fe5539943e0e3c5695537861e1f82a9ac4512a6954a6a94816b02b22eb2a9ac22d2a0d54ce5be8467188154c62c38589045e112c300552f96de2fa41288be486130794184827eaa5b079c13e552b84460812a94d157175d549e2289506aa4b01b40359506aa47309460482511709300e60c8c0304a22ddaa90c213042e30028bac2c922e9547e350869d0d0e1c2a927c7ef249d547623d840a8a2b31242b08c4489db16242c584ed08450d8601b85870b16111c28a8360aa371a8435285890b1a0cf414c924ea6574cac5f245b58d9a16d2a8cc69d099d545e1e6833caa2b034403a533da67a319aa89c5870b1a099c11281e495ff2ff457f8be8aa2330242c88c42aa1f112426952ffa5fe0cea8c0c21723014bee07b92faaa07034c155550185ea0bdc7d454fb889a12faa6fc58729bd53be2279506a9d7415c22b86390902122425a82fea2eb19948ba54df8d7a48b22dbc4f709f214bc206912f21ce16daa6acf231e76094466654418efe0452a1dc391119141ae92a906aa7d717f43f98844a427055400e938ca06740ec6e98491206546fe36c8b02a22b0f3419c4ce788aa4aaa5b0c65b29bd2d7e33386d7278d2d160c48f7709223df259ec4911aa12c767c685b11ef117b62f6940a8647339c687832319f1144e0868513138d2c0e022804909f52b262a0853d13392af629385250a162b2426984d10d7a2af2564c50b2562447484994d509ea01a48574abd8a164ad495892a100e210fc849911509a52a262ab8f6289170ec42454a15813a028431d8082882b012420a4a0585be2af24e3c9c71606281456494ef16bd271e4e38b3d03622a2450a8095167a14b422e854f163a12dc24e8d1b244e3df2322c6450e2d2c5e7fc8d1102ee3912544cb17140b2cf45028b030a5a28145818b4516c22cf42a78b1d096e12744e383af0362404c1ea8f7c940b2d7c5a28b6108ae14944e3852f075e281442b8b4916aa47345444b3ba882186c59d513b877a410a869c21722752d163998b5e968714b481d4a5f871e46fa3dbc2e5040644a49098a5f0676105e09d9210800f015c3ad87b70ed2001c20b4b3d86da1d0c5af4b17a5762b22544ca15074a2a22577c64328352ade0b58cfe94f7060c6de4a05a20e2c724dac5370a76267a2fcc62b0ca60acc2fc93ea86db2d0ca8189b5168653ec55b9501168a2bbc58b92c30712440c82b852f029a434c42b8b4906da0dac11a82d9140a0e9453d4b1795de115ca808b4529f62adc36090570a4a29ec0a6852f05b20e341b587cd10be434a577caef29d62cf2577caef162e28145268b42962f18aca808b4529f62adc11a838f28762c5aa82c6c107420b74a82550d8882108aa85c6cb0a821c8a32bc6cd0cad45b6360861f08b645b2a0ad4150a5554263648722a9e744ac293852908b2116c2a6925529e5315611b8c54aa0f16242c38600aa0b0d4c18b49b5a9f626d455b55038e662d12a80c733168526d61d789b48b8f17342e383f326d953fe20186bd03c64b8496986150c6a180c22283f4a9fb0bac1238386a0ef41dc87154fb876a53ea698cddb031234c2a7dd4fb20a6185c8248b42a9f70e5c5a154f99b5e3d440c48ea0a9ef36940c48e96a9eb447419e54f38db61a9aa78c40309ad53be1cb90faa1a7441c58b46578cae434aa76c081004d53ae3a08b42a9d31b0401a80330635539e2ad9010a9cb0ef41ff54e39b0a068474153f58e72272294bc5d310891d562c087551062480e32892028eab1c3c3aa44b388ae4a5c24484b305fd4b3e03580b28d8b1b14967535b8c46120291cc3ad12f1436e32e90daa40717749fa425784b6031c12b5201a6b61e028d7c5770af63dfa88ac69b235d18be22a862e8f6b1f0c3da82b8a2171b0ca389239258d3efe29d920098ab0eac1b64c51875a442a563cfd51b660a2c7df43698e1a196c22a88010f96216c9018368938717444e14ac58c9e442a561c3bd21752b061dc91b50c3a1cb255ec39307012ace31c9112955b1994164868e954b25e4159896e90771b0c41d9470953317542e88b52897b51c425284bc93cf021c8ac49818886108a2b3c5671589212e079872f810e05522b3c74129ca1ae44c094e3156606c456085671532279c24d8aa528861cbc5568ac322961b1c27f8abd0ad2212c9634aa593ce126c2b38a9922062b04a7286b91302538c55981b1158e153455284d309fa143c38086c315852a96321845720ae03cc0aa80810912101425f8069298e424a4f3c567153243ec1ef90570c86440c56086b9274a055407984d301f62604a718ab303622a942508bf524ca42b4392854c8acf2b04a72898129c6)))) (q (q (q (ReplayFast.packedGroup 6 0x161c2c495070bfe1b8c337884697cb2df4225810301aa2f2498e861f17ca302e97e852897cb313c02e804300924c3ca838ba5188e12443a2890086c3112c2c38589232a0d84a98478f8f1e0ae25e6c4ed17122e0c5c28b710266157c10a875c975f032c0628b7495ff2e0c2af8b84950f04cc0928bcc950b13843ae4a7f8ce22e5c2488c1c9147010401f8c108e0f30c462444ed805a00a45b84137819a4532082cc6326963132078c6a50d420cf2071c58914fe2a1c2e885dd1509035606a8b7d0c3e038c29285751875038e2c3858b00da426a06ac0e316fa1a745c880d501e208b4082813709a508b63839530820b2df40718b9101e20354225869d020a541c38284d2820b2fac5d7812d0b16161c225840b008600dc30f86130b1a08a45f29301090e01fc01380e702024da43ba40f18b0e162c06a844b0816010c01b861f0c2616342648bf709da2fd4243843901a201fc01380f1020a041c5e29121263604a41038223045a2f945f38be9005a06fc067928c89db2f245b78bf92a06059c5ea40d598962ff49378be5042a00b4021803717ea10ec27684c917ee03545f48aff25b2033c451879925022f1407890e500fe54bc1948be72ab248da451c0cf0ff62fe42648bf70aba12b422e8467270a2dba06ac4ed17ea010c01b858d0b1603540648b6f00fe009c07883e32a3503569378be52aa22f9c0df80d509da13245fb950317fa2fd421d8215005a010c01b858d0b16228c5b7807f004e03c45e281292519228e6058bd489db2ff45fa843b175e13b45b780c91146455c096812f17d6535c5fb5157a4de2f94aa88be7037e2ff410a802d22ae55445f380d5010e4a32451cbf509da2dbc0648baf17fa10ec9378be5042a00b402180370c3218843098be915fe1a3ca97827d11464c1c97d8bc50246431a983d52916dd13b65d78043006e13b40919307178913b60218037175e2fd427680cf17d2305c14e92af260f4bec5ea816317f14abeaa886a10d4a0d0a276cbfd24de2f9410a802d17ea10ec27687570ede010c2c5858d006e01fc01380e7175e18642c386130b12040c080930124ea1c24a6b907b255e2bfc34793c289db1a74020803d17e62f1421f84ed09a549be30f861318962fe49378baf184e121c0bd927504e22fb296ccbeb17fa1a8434e84fd0dce1c2c957526f97f249bc5f58bfd18961a842c3858d0d3a13245fb870b0dce4abc91a951316de05f45f652af8c32184c57f868f138d49be62582271852040c8f6c043006e187c2c386130b1611240a4840b2a2a121a625c13718954506188931a826f132409b8baea137426c20550c9872a46ca84dc61f0c26038496c4a878b122a1c53f4c61a6620db2625c4470d3a134c2c3858b0816540c82b4c4398ba12446264c3b97a206ea345c5870b121a2c8644c3198be13845e74c278b0e162c34e950f0815302e0b38bf897e3186430983e70d1d2f4601b85870b1601c4037805b00d2051c5e8840a81c7038c8954bd1a92e1a7420284d3027e4df40854bc98b0e162c223951c89bb2f445f884dd09be2f225f8cc4709c62f323b8c1392421038e071955488f7011407b94ec826f161c2c5844708162fe423d877081c7038c5be85870b161a7409b84470816134c23d86bf173b2ebc5fc877182f22dba35fc56b01c215be0a381ba826f038c5be81370b0e162c34e86bf0816134c30f86130ade051c61f84868d7f1a74a87413781c600ec5be861f0b0e184c2c4858b175e2fd4061813708924c5c9b8840b17f2426c5f98bc508ba121c9d2817b0922048c0748bed01362fa435f87fb095619bc57f87658e0a17ea35fc02b0b0e16343b8875b0202081c10882ef03ce2f9209bc0e302071a7426940e396fa00dc35085870c26162c34e84c901e62e74071955502062fdc5fc8bf5026e439497e93a516de102c0be8467089610fc5f68bfd17e64dcc2488beb0e161b9c56b413797ea2fdc022804918822f148a08bf2820703cc30f85870c26162c09f90930206102c24393a52a8205541ea91b8820704fc84986a10d4a16242c680732212151c90883ff07760d4c98340e3899200ec2c385890b16111c205845d08f6429c0718c6118ca2e1c5fd8c4b005201e405e817d027e10bc61d909326e60c446188c0b026a084c3ad8765268e0f6c61340e388ba00ec35085712a1a040c5fb8b6f17f22fcc26c84f9005201e405e817d085e44745f6831126e62f945f58213026a1d6c02b87650fae4d1c2838be90dce038c5fe41038076161c2c6950d17ee2dbc5fc8bf300f202f40be842f17da4dcc5f58135020601bc03481370212079c25f8bc517ca547c27083412a0e201c35f8bfc820754349b98beb026a10bc014909324220c445e28be509c2084c1a0875b100e1d9428393470dc61b9c5f4810317f92f6e09f81ba973b14bcaaa4b7d8c3e14948f68bdb2a32310c5ce856f16fa2fc28f6c61f255d44de22184ec98831a84022804909f130ce02191ec97731a349374b9daa9a2ee430f8b9d188614a4aa18b7daa9a2ee40ba817318662df49b9913725f930fe06c81ba973b55345dc933717e204fc62095550c3e184c34e8c430a52120426780f32a06424c6159317173a4164a998c3f09222b6299bd54d1772187c3098c430a5212040b980f318562df290ed21d266d4cce1469332aac7050cab0c44d0a41) (ReplayFast.packedGroup 6 0x2e3c3858b99030a1b9c4de435197362e945cf86a10b0e2e3427c84e10316269a1a5c0bf01aa08ac15d8b9f00ae04140db8ba90b1a161c91a8b930b222e542d883e3174a2ea435085870b121a743858b990dce2d2a115c0bf01aa0aec5cf8057020a06dc5d4858d0b0e48d45c98591006202ec2c4844d06a20d2c5ca85b1128208aa1a8c44d00ae02fc06a82bb173e0fac08281b7175216342c3923517261644018804f0176011409e8075043e2e542d883510fba0ff21a8c1bf009a07d21a5c047045708aca8d42bb8b12162c3ef422d853a02ca0dbc44f0d1504165d7954701ab010c068c05707ee187c34e8c0b09ad015e5be80d5036e015c5d78bc90575015e06a8b7d00ae13240688b6880f3081c10c821b042a01e460c40d181a211ec08240d196fa2f241a880d501a204ac01581b700ae0d843b9834b18a630945e7855b007a319498b8515085a447c10c821718ce08b4617434b96fa2f241b087750f8a1dcc1a880d501a204ac0db80570ac215546108bcb18b200f498b8515096230b410b84a9069512c606a80d1025600ac5be822d18ba13b418444a985de161c2c682f505ee30dcaa98c0686c3034406a816f06a20354068812b005606dc02b8c53184a2f3c2ad803d01d2319408081b1262e0bbc28a842d06c2447c3bf8a8286c3161c2c682070422079c604435181aa2df402b84c906a20d8425883610576184c5be80570992309c30f848701aa0344095802b036e117408284a902de11ec21d8c25267a2f3c10c84ad007a29aa276c1b700ae2df430c86210b1216341038c0f23da4fe410244b181a203540b78c6686c3015c2c385890eca0aec06a80d1025600ac5be8057089213242c385890cde1c1430082070446429c45183610eb612c421684a88963034425880d486c30aec06a80d116fa015c2648c2708ba1fec1b084ad085a12c60b78c4886c303545be8057099212a215dc1b701aa03340658c2081a32df42c490a701aa2df402b84c90c26309c30f8bbb06c2121c082847b17560494040845d036e2ecc0658bbd085a2efc2b084b1095a1f3c3c887fd0f4206e40c48b8b01a202cc93a8285049a0aea258c1b716fa015c2648bb30b0e162433786710eca2f021b0c0d516fa015c264835197922da2184c431223d06de5be8057099203545b4810529b606dc5df8175176d06de06a816f02da30e2082cb7d00ae132428480d48137161c2c68c0f246a2ffa03cc6210b0e184c2c68c0106124c0a02bc0d50d3a026c269810515fe05cc0ac817117c230e49b9807901aa04140da81b70d3a2df42698589005205cc0ac8c5f18ce30bc5f0843d0dce086ca818ba70076015c88f87d70f86141c1a882ef214e447438341058d3a134c06a84b1005203140b9815902e2317c5f08c390266540c9b98ba7185e00ec03c8c67087a1b9c10d910e80f303540b9869d16fa041422384d302b22f84a818ba700f205c461c9373185e03142c3858b0816117434583612282309460a952118120a2c12887b1268d12c634e8b7d020a111c26985870b16102c04d80d50b122e0c5c2813302ba05d45b68b792a064dcc5b38b77007602fc258868b228213b4a9085db0dc6443c21790a716fd176e2c385892aad12c65bb8b830d42161c2c4869d17121c2c21e86e704360db488784b1129a17444a14361808e111c2c3858929de088c1b0951f0bfd041604d80d5020a317c0b98b82820b035408280cd16fa161c2c586130136187c243840b087e112c2148071184e4c7409985db0a0a201c423886102e605740ba8b7f16da2de4020909306222f32430cb85189200a40ac817100822f8461c911f26e6086c617484781aa2df42c3858b0c26187c243840b0896017c01b8be28bb703545be85870b16184c04d861f090e102c21f80710c3e14a42ed8745989205cc5bf45db89b213849088b6b02e62f3a082cb7d0b0e162c309809b0c3e121c205843f089610a461380d5263a313c5c08c5d188a04cc01480c50082176c082875c8bb7086c10a8c2d1852301a082c4d909c24d9c5e5409b81aa2df45e48105019a032c09b8c53184201fc04d8175186d041634e810509a514262848be102ae2efa284c15d02de2eb2254cc5302de2ef2082c74516fa2f2406a912b2a0611ec97e804918824cfc22e84a91752041462188fc8953012423d8a87247a4c7425485090bb61f3c3eb84ad189e31145e584e10a09176e01c8587108e174c2ed886300ad211e01c85870b12250443285e300ad14262c385890bba17544a044a9809211ec543923d263a211c3e787d70a12313c5d28c47092212a2423c6190092011c01c847b150e48f498e86130b12211c3478c0f00ae2184433886514fe54fa423c47b150e161c2c6923529b62ffc423805702ea00b46024bc3978605740ad8c3897af0114aae4bc397c205d45ec484798be302490e8bce8e8b2df42c490a701aa2f942c3858b16fa112c205845d02062f243a28c451892211c02e92fd02ba2f723a2cbe50b0e162c5be844b0816117408180d517924c74350858918222f0ca8385ff108e2f7c23d92fd09f22f2c270874512212f0e217804102660174103822925fa2f5c016875d09b213849b38bc298232f94217804101aa04cc2c3858b16fa112c205845d02062f2498e815d02b6314c61c9141181200b442382070eba13649b38c30908f)) (q (ReplayFast.packedGroup 6 0x4b4ca1185cf0c4e0a0a199c56b0e820d8446485ed0e820ccc1eb83cd07be1a2c41043338e8e1d041b088c90ad60ccc2f6c1d30bd90cce3a083d706660d8446489590d86176c4698035076a3e94345c3b111190cce3a0856b07121a2c19988c88d170bbca1d45ed8e2e25122edc2d9249915ae2b58741006200d440f88a48ad71d04452856b0e8e25622b5c031006a138c40e88d289c71b0c1c483d7249a0b641cf88c887af003c38588b8876f00c401a823f072a29d21b3c6610bd90a0e327867480c700d401b84e2801f1a2c01880350ad61c2c007824d104a1b0435e87b1128a074c03188d3071602541d38cd480c7003c41287b10d7a1c2c4a281d30d361e542b5806300c200c401a806500ce02541db828319c21edc4a786010ba6338a1afc9450bba254a007c70b001e4544452400f8f22176c3ca86c30ee6003c450889f0bba1f3c44b836721c2226a007c031006a08ec1eb82c104fa1854007800d06bd15ae3b98033006200dc39f856b11dd1cfe3b9873f0eca1e44471473f8ee600cc01880370ad6176c361878f09fa142c3eb8841258e23a439f88f28faf236c2ed904b21c2235a3c7c033006e13423b9c70b0f1e1e543eb85d30b9e1dca3ebc7d70bb61e54361878f0f9e1dd438589088faf1e3c3ca88ff0fba249ca0485db0d86018c030806500ce1f5a3eec5db0d86018c030806500ce174c3ebc7cf05062d823e7c6ab006600dc42c87e90dd213f426847c3a0aa20445b047b18d821ae446447958e1625623c7c78f0f231af4412478f8e1625123bac53716c11dce2f8894e8ecb00cc01880370ad71344241856b22051c5e01a80370d7a18d42d645db8bb6258c385c033006e1ae426b47078b0220f2345c03700661a2a358c2531f311a7627f86c70dd91a2e35984d68bff381c665815f1da5176e39d83bf0e6e018c019803700ce4b3429084d08af31a7c26b43d7872a0f5a28ac19d032a3a1a284cd89033234fa283c69b09ad13ee76592211cf513b6704940d1da9138e35891c4896332246ff81591bd512a60988e30879314c48174283850601d429783c70792224c43985370a7a21ec1b38876887f1b841f0c6c124c50f6e1e0815487af0b049f843c9850601d429783c707920f5c2a1853b11fd0f5e486853912750f2614180750a5e0f1c1e4890d0a7e0d9c48f43c98a82150c47d8367806600dc28584d086c30b741a994e886671b0416e943c850714bc1e38333121e14bc1e383330506224a1a8c0470086188c30d82ae86670ccc1a5c34b10f214f443a434b8a82150c47e43338092011429790f685070124022852f0a7e43dc490422b81ae42ba0fac78f037106de21f94b4826f19c421d9188809f132c353404d8c261c5a025c05707ee1a74027804b009a013c14c80bb0add041637392f4809b15e4267404b845a013c02581050c26187c02b83f70176013400d84810139013609f86a50b0e163434e804d021604dc91a83db062d0416027804b020a01341f08137a6722e5c0618c20820b30a4027804b0176188400d83d707c22132027d12b0096035402b83f70b0e16242c6804f17ea0414a76804d008e01245c880c117d248d40db953b2a7a2502082c05701e608aa027c0d50176030c0678b9117d2553c957404d806216342c58c32809704141a583510096031c06a8be901762f6c081404baa36041405e80d5009655441f08b908097546c09b81b706a20a0c3f780d50096013c026805706c20f845fb8be72a7a2fcc1f584e108320ccc3f3800903e90d86a8d80d507c22f12141c6a1050613e209bc105018e032406a8bf5026e30821a8c10506a2032406a8bf5018e0f9c6104351869602ec2b7844d0696041406380d501762fa434684be8697041406380bd0192035402b83f70c3e184c2c4829906a20d2c2bc87ef0ad62f145c88be917e62fe45fd81b72aa2138c235953d09122b821a5c0c901aa0d2a1a8c34b0d4215ac15d84fa869715ec5fa431d80ae0fdc14ec61f0c26122214cc05707ee5462141c441263d0416082822d80ae08ae1fb954a820b04145c080cf16ea03541f38b6e820b03545b7810516ce03045ba813787c2546a082c0d516de02ec35086a50d3a540ca0a813f0505035602780bb00ae031405f810501aa4d045b381b72aa22e245b982bb16fe0fac2d8813716d649a45b680ed030208ac20c9279265108ae15d8b7f00ae0fdc30f84e309c22e1c5c1856b089a4d4a09bc0c501aa04149a081b7171202fc5b3955116e60aec5bf85b10456010c97d81368457015c2c38589006a08ac49f413781aa031408280bf16ce55445b99341036e2e2415d8b7f0b621884352858916da04dc5bc83850ace0d9c5bd829d228508ae2c88b70826f03540628105017e2d9caa88b73268206dc5c482bb16fe16c402b951316e216441e48b6d0b0e16245bd81851375035608280cd0176188435285870b1a1a74018923501aa04dcaa48c07008601fcaa88c37182608ac1a58bdf070a0a645eb822d063a2ef461e82f906ce06144bd434b8b1a161c91a8c0725fa2ef494a824d242d0a6606a8105026e554405d86a10d4a0d0c03f822c8457033406a858d020a161c91a8c07026e554460981bf00fe1e5402680bb250d03562c681050b0e48d405f80570d42162434e81b701aa2ea45c98591057608ac5d2834b05322e6c1a8847b0652) (ReplayFast.packedGroup 6 0x10fc2a647678b0e005400987df02aa10fc2f4c54d0a4d163e2c785e911221cf444445e985f6163c3b385370ee61f4c4ae874712aa12843f385e903621c022f4c049008e1b2c364891d12a217a494547e78092011427e87e70a9a247475e87ef89c240b23f3c049008a1f3a3b9c58f05f61d9c3f3895d119614dc0238773103223523f3c2fb072e1fbc3f3873d118d1fbe39e88d08fcf14dc3b9c3af220e215c5a491cc8ecf242c39e89068b1f016c00a858f1216230435b87d307124cec371805b00be148436194df119a176c3aa88ac8b1f1b0c17d8047008a1dd442c87e90b1e224443686b70fa61ab43b384fd0fe61bb23b3c05b002a4cea2c7c2fb0eea21643f4885b0fea14dc3618049008a163c46587650e061ab4023804509fa1bb43b9834511ee161419c83bb11791d96371805b0092010c02f854d123a148427f80a48b1f0bec29b87d30b1e1534385876507be1cfa2c7c7d300b6005400c80450ee61d9c2c787e68ecf1dd442e881710b61fd429b865b00b6005400c80450ece13f43f3c10b1fa11dce22b91108ecf011445f849d22de15a40c4818f079a3aa22c7c4fd002e017435687d70b9e436452681e285f7011c022887d1202150c32d87730a9a1d9c2c789250b0e1af43ee836d0d86516442c87e709fa42b416b89390c7a1f4c1c487ef11861ab417d87f3868a44523f7c7df074a233c4e0889c8fcf012402287028fbf0e6c3e947dd8092011428787cf8da613e22c7c5430032017c2c7840b0f2a13f4287836d0d56442c49887cf0faf1b0c95e94588f9f012402385cf0ba6520c494479580920114267869b09f11d9e4808049008a1c0c02d805d00b2017c22b9111124621f42a184fd0a1e1d9c1b6910b12611d9e22b90570ee621f400a8013008618e4a0d848107ee13242638057215a1e54846815511620dec1bb80a907621d9c6dd817b1b5d1e5602c80130fc11dce43e85430e161e543b9873e8f2b150c02187951b9a440c4708467267e31f23dbc4e101491ec60248045210d1e56024804503121e4675c84911d791e3e0c7818b1aa51dce43e8049008e010c1f383d51d9a0a941d888b08ecb010c02285611b9a062475e4755808e010c02283bb06720f8c152473f8092010c7bf8d8909223de238bc55d1efd1c2e024804320651bfe00682471f990c6e360831a8d1745e405b80b5097e12e404486651fad19e688485208223060408843fd87d610ac1fe465f805203243ac45ed8dfe13422d5c06d00d6180a2d4c6c70ca2104c2ea85b30fe6125a271c33923f60cf21ebd00d1b76124480943b78d66134a1b0c44d17710c8e01580291901019e31486c709fe20d2032c6c709fe4b1a031c4550ca2125a030c52d168d00de252849f154500d61e08665048a0a9a006c361001900ce6bb828f1e4d00c664d818918d9003e05483ab1b7d0036006870b11e6018403383b700c61cec25f8036801b1c2c48483d7006a018c1db800d093e127439d892c801b01841db800f00ca16a416a806708ba12ec00680b309c600c419182b30b5609440198c78864718cc1198061076e003c03285a905aa197c22a806708ba12ec3858c23183e4134419867712a500d62d4870b114900ce0198031006a324466d8cef05ee0a3414583228b5316a41db870b12a516ae1db806100ce117425d800d001e02cc01a8d910152220a2d4c06100ce0edc22e84bb001a003c059870b006a127c2d48d91015222322d4c00d00c2003c05984e3006600c401a85a91a6e16ac13c8e3907c60bcc71745ab879a0f74721828d1c4916a627182f905ee16a47f2803119f20f7c0b58f468b5300c401a83d907c609e201bc031006e120a2b5c18f034239d2271c70b1191123636d83c3228d0ede39c80638e16018c4b1435f82d6055c65543338c521d5218ac2e506850ac611981d307222942140c6c12551090e7118ced02d63cd2031c70b06c2232415882430666003c030803500ca018c45282d5062a50ec7c8406380c62564158833312a60f5c32e8031006a00dc2b585ab25ee251442d86410ffe16a42e786750cf218ac24d92bb11e6234c24284e30501018e1588333001e0184018803500ca0d7c16a83b707ae0184199800f00ca0d7c16a856b12a6018c4a286290562197495d88d3046e1d4434b871d0f9a20c442f8677158a123448443b787120a041db435f8562090c01980351c1e0c547c882f506b63e3a18ac031006a334c0198e0f07be05ac78c42b18666254c1eb8033006e0ac415988a527e20e241ca835e84870ccc4a983d7001e01840198031006a00dc032824305620b541ee83e305020c5446483b712b21b0c35685ab128a19042d493430b9e08fc46983ad0bb60bcc9c345aba48a15ae1d692bb11a50ede199895307ae197401880370e92018c49a89450bda18a441886770936129447986470909090e199895307ae00cc01b8243056622949f8839f07120e54464835f91a6138c2ed89590d964d5448d424387ae15ac4ac86c3048620c482590db1119090e1db833312a60f5c32e867504860d7a1dbc33312a618ac31688f3114a4fc41db84e311a5090e35e82428ad71d242b58934848700d401b94230b56189c12145ed87ae412c7df888c8ad70ccc4a983d70cba00cc018803726aa1acc48d94e110b61ffc2b589450c5219dc24d84a5090623ca2b5c035006e))) (q (q (ReplayFast.packedGroup 6 0x344a358cfab0d62093c12a8cf48d631ac467048d791ae330c7a881771c01235e479816d11ad249e524849f1481248e6858e3f02d63d6a48fc03715362ad201bc037152e1284549491b84a2341a486c6170c225512162c02f005a00a466c41eba5da07ac16282a6921314e429a8b12920f23fc4d189b90a6226ba47fc9a50a7614dc299899891f73d0c78f82f71c0123e673781891add205e42e881720e923be252922e8bb70e342ed44bd91f212f2476c53b1589238e7d28fe305ee38d225eca0f141a1d0c50088ed142223bc4ee86c120b20e8430988e3087e27fc27f8533097923be4768a110d8623bc4f2838d05b21d04505864f28d225aa47cc73d141d23ce55b8e3491df483450748e38a5a238a476c733141d23a6171831a91c743ec4f8489b88b2226a470c6a70b67133c1fb8056897b4b0c3a089f1141612f43a18a0089b71b1c86a87e923fa16cc26d86e88d6f0e5c971873d0d6e1d0431e92c12576486c9db824925c2100ca1c86df21e24e6c02e9357004e236e07b833891af38040b88c8a8bf308cc2fc42af8cd209141e0820322524e8404382ae91a701c48e747d9a932134a2e6cbef0fb219ec2e648d188161af426948cf81ba098c2cdc0830b35233601e92b7085e45ea230c62b0ffe118440047c38a6e1f0a464c9d513d602a44b44593848a44a41e083510b25231e16e8316826f086409b46f58d4620348a986f52309230e1d6922291831954a8448bf826a4d7245cc21d280d22c622784c0915b0acc9dd48a98806041c01348a5821600840f148a383ba4a8a450c08102a9227e22384ba88df1154315849f08dd0e66209853f1b8d0786320823f07324f340f09065276922760cb8127103e4e2c848400d801a2f5a44dc00d22d910560068414912f00348354895801a484a446c00d29e5220e00690ee90fb0034a3b487b801a495243bc00d271921ce00693b090cf00347da4865801a49ea170c00d05c1218e0068fce90c300345f141db801a076a2fbc00d0bed0b1e00682c690a30034428482b801a20aa42fc00d21d9211e0069094804f00340134075801a01d2420c129150920f6006863b03b520d61da81549067094c863483184fe090411f8154904b195c873948a904306c47c446678cd6199c102481f824e043a33cc1470cf120762a38abc902318a4901480d8d7a4b5237fc08d0dfd018e24f80628b8f04e40dd45bf8c36171a104c2090b7d201e36d94e48e4302f4a6e43bf877e1c8207ec2e901f91ff636091ca8fe31b0440643178d820c5a3f7c54b237d1f9e36091628fbf08eca2a47d7803a50823ddc21126bd1e8e35687ba8f3f0ec4a3f47958d9651b23c6c02f26c51c8611d87208ecf0c44a6c470b842e1e322cfc6c10b3d183613492168b2700340a9861b21fd163e0a78c548ad342c402743d78306354217dc6dd278d0a56a38915f0b25074628783b6836706cc4b381b303a21f9c47c41d18366243c44a893d093a14b43ef41b38b1e0bec00c805f0ffa14dc0d981d110e2102c14a870b0a9a1e543ee84fd0f86222214ac52d10e107460d987e7112107062a6910283670bec3fe8537009206cc0e084570a5218340e883d70e7e153414a855d0ece12447ba8bf30ad11d9e0218b911b0a15a622b8059002a004c02a8155098e48b214ac04305290f5e17d87fd036612840e087e708ae14a430681d10a6e012400a8013008615840c4818b0ac61c2c5d38dcf07ae153427389550c7212040eb837b02a907460e885610ad1183602d8059037515a60248043008a34fc234c4911cfd07460248043008a2cf475b41c183820bec3fe81b3094223b402f858f0032102c472853700b601640dd81b10e7e07442a642958ece361a0e8c049008e1f743ca88f109fa1aac3eb85cf0ba6520c47341b385f6016c02c8045037606c4740805f0b1e00640e8840b0366070417d87fd0a6e01240c481a1220e217440b856909fa1e542a687ef11b907e60c781a11d01074622b85290fce1ff40d980a900b20054009805502aa0fdc02b91030a9a1f7445e8ab30e9906ce3fe82fb0a6e163c00c804300be37342a681b31b82102c3f390570fba1d3431c941b00b20054009815525761f820d9c05900260fdc0d9845700a906ce02480431b8610ac1f582fb0ffa14dc6e6854d0382196c2c781f910b621743d687f50ffe205c24c860d0c0e06cc8c3879e8367239402480431b8610ac01780451a9a011c6cc8ba30072005c02e843f0dc2079c45f84f91b2213f40e881d30b2215a42df86730366062c992829483f33efc3aa88a883830bec3fe85370cb6163c3868049008e0064021805f08ba127422a840b0fbe201c8b78dcd1b8636645d08dc10fe21fd42a6846907d610ac826885b09b207047df912f08321e8c0fc4807893a1f7c22e8045100e3acc235933f1945201e24e87df08ba06240d0933f100e11ac7b783d52015201e68783d519911f7e02180450fbd1ff62c782fb0032017c48587e70816236443a805b00b206ec99f81b10a5a1fce6668f7d08ca3dc23f3c059002a004c22b86430a52506c87d94db2106055487487e08fbf3aec6e5876780922d140248043008a1f7c24887671d6d1f7e0248043008a3aec3b3c1a107aa0f5a3b2cf7d1a3605c4801458f85f6163c3b3890b0a6e161c4858047008a10fc16e83530eca0cfc36a895c8ee7) (ReplayFast.packedGroup 6 0x109236bc395045a0ab4337915d077e2dec8d193ef083e468435e864120da1b5a5bdc2ad22ba08b433794fb24e64fbc291842717c62d34139c26104e52d365a6800f18022af45df8b7b175a06c45244b7b93762dea5dfc0c3177e3cda602c1d709053006224840a8d6b131c2b683dd073e4dc435a8bff806e14a25fbc15f1991151628489bb1db23e047c58d8b0a8a3e325f4c1432315131e39d82ad098e2f9e3fb8526898f0e7c26381432126149a263c73b073e0f641ee83cd098e1f64290806f027a2e9636d90bb2392138a263c66f217649cc34d84c70e5a184430e827d174a1ad419c4be5847646ea5f1c647090d2f7e0b7817319312f760b5816f18f52f660bc8cbc97af05e466847ab8c521aac3d592c6979b1af4a78802696db0cf443d84010af12d3635e928896333e447e082f71c41249e1e1921e8def15e419e427584ea1bda01bc615264d003e337803714ea247c493800f1632129456c4a0d941a0db254cc70516d91ad609e8b6d0a4201cc22486b50042047a35ad38f0d69288e47d8f25034e453c6b94a2195324f045a649df94420acc25e85dd13bd288651085dd1445099e020803f0076365a112d24b044a099c8d486a69767346c2aa8d1c972b00ac01780291919072635a81c91729030e0618bb29797062c0c48db695ff010457f4bc9842e08447084123824637540938dfc977f2efc84e8f731ede3df46648f471d020fac2358217024e466a5e0cbc1030a06047484bc19dce062c72e498d931226325dfc041007a3ad25ded1770a512eee06489ba94c719bc53384a114c52ee62288605216e01bc5d74bb787ee015c95091a68187032c0614bb38186033c0638cc896f7394c0b58d1e957b00ac01680291905033628a80cd157a19c45bd4b4baa7654bc25e49c3806e26ec7c049bd9b162d2c74449bb938626f42ea89ba975f110c8934bad9d7e062c80b4b4b83423daa2ebc5df0bca175c5a54bab9baa38040d08d2a971b062c74d44fb971a084c10d8fb08193032427d49c38bba270a4c7c61726b50cce36d84e2806f00dc4938989131e0db44c6833313352af655e8d7096f72dec0c081871d792ea679d86711f152e9697694b3063d2e8e6b281891cc92e860c88d3c83f335340fc8ea896f73c4c0c68e6893d7032c5bd44fb89f627ac6ab81a11cb52e465c88e0496cf2d9c5bd4b9f9cba061c74a4b9b8302062c0c68f0696ff04ac5bf4b999a9a19c46aa4b978422085c78d4b67819e2d9a5cac58d0d4d2e4e109821b1f35263e4c784a513612e466fd86711c192e3e79886711e9d2e367d082151fe92cce01e8b3296fb0bdc7394b759b4e062c6a14b7396e63b9c0d08e5c96e7066c0ca8e90966700ec69f434d84360d32254c99909512b56735818b1e0529d63378ad514932ccc1b64123825a04ac0918e7693e329d452440cd96e61cac5be40c993d627c40c7818b1a79030e06180c5019a33ba061ccbd01923cda05ecb751aee02f465e40bf817e030c5c64989894a12844c44b8b9716360a061c0c9018631ba5c6ccc9017a360a05fc0c5019a02fc63c4b8b83f23d8a5c1c189031a368a5bfc131024a37625bec51512a92dee92192411b412cce2ea8b3295ab28342ee8ad4954f389c71285611bf52a4e5498fdd1fc12a4e2b1855f1fbd11a65538a931a4d02be0578e7d034211a40fc4b779aee39d40d18f3c96eb031405f8c7296e727ac4aa4b6d88a214825b5c87307e928ee2cc8648825f04ac09749278cde4b7c4938a3a96cf03046c14b45885a40c259ec1891cd12c4e58985610ac64102589d03d0abe40e257fc03b1a952b8606080c718dd2b5e8d284d6908300f44204abd832206247614ab7832206246f1412f825e048c7414ab3824a04cc6ef4aa78312063c6ee4aa38316355254dc189031e3ac254bc58d0c261a948f7831a86130104184434d887a0d32056c0ad023d2a4e0c58d32950f0a241468d2e913b03b444e4a8587b2545a541c02f23351216309861f09090c1e36083070d4d29fe53f8fc504223e8253fc213042e3e5a105ca7f150608641058fba950729fc7d9820f1f9129fe106821b042e3ee253ac20f04363ca2524cf2f041a3d3a520c2f505f23e7a003c03b092210b400347bd8436503a28dc2130a35043e10993590f7a1efc3bc87972692043a508c12324022a0a507c2e522f920be2588171105d28364e384a509422b5a505c6dd09f11ade1da86b6940335ec76481951cf127fe0b08165190112c68aa84b093e3398c76581891ac527ae4f5819b030a065c69f49eb89f6060c0c08d468a2b142428a8181030e354a284c9eb0a2a14224f5cd571cb6068c76b49e58baa1b1240bc8170ee91b5e2c486d72801277636085890dbe498a4eac23b135f161c3208624934f41fc27b43038d820c0a4d2c12701d20bd408049a38d3e133a4ccc12f026604d46fe497b810e023415545ef81ba111c2f7444f889e494a4b5c6c1238125a622c845b10f514560c1851492c701bca3a49598f5a2a9a4aacd5d1d8a062472e4953a39a2d64a85494f9bda3b2c0b58cb0929b3d9c72281571e0904360869161030206246b649459ede11ac664494382be0564700493f992e33f417b8ce0927b011402383389277053c29c923292732d645624935808e088c03a4931836250ba385c1310e1524b60bb81711c1523ce7238ffb02ee)) (q (ReplayFast.packedGroup 6 0x3d62608c15b02ae3902265c4cb177d2e8e02f805b0a41266e6bf8ba3030606046a443d787ae266c7024c0584da4eca260c44d09810f5e1eb8c0092ab2554602818303023502602cd77032a39d24ffce811b06065476844ed93fe13b2600cf111ca2055c7be43d782de05746f8410d980204341eb916097d3186c2944bdf832e36da5ecc18b031e35125eac22d18092ee60b7817502ba37aa5d2ce850342361a54bcf631d02065c76844859e6a065c76241d59a1e05ac7214091812207540ba8c1083ab32f40be8f3a81234e0c7ea400f8e7602440078737055a0284881800f01221cdc2b682ad01420bfc82b40918cde1cdc54b8091090a075254bc577262511262248bd51a12056477d48e982d205f4654444982b605d45dc41d583aa4d9c403809083ab024436088e90e76024490384490cde075439b81010122003c1ec8a9705011126048844921420a02474c2dd210912164748485050123a604883f700ae0a0237bcbdf1cb205ac692437582ea05cc682414982920dd40b9816f19090c0647494668123024426581432126149c0a190930e4a44ac5f440918122440c180866f0e761cdc15694fb0e660244007872508ae08b424181d70dae4e8c1d340e981d21bdc6fb435f97b20d7c0ac8c848def05ac65c427b9dfe39040af8d0c81231cec13d86d70e6e0244080800f0e660f341ec83a7174a4dac23f409181221b5c392872b0e6e0ab484f83e50b8e112437b4bdd82ae05ac65940918e6e0ab4048882fa2ba2ef2048c3d9001e1ccc1d38725105e02425dbcbdd1a710dd6679816b1c4d02460078733074e1cac39b866f012215e482f838681231caca7e822d0e521c9422481d70a420dd4176805b176e2f3422d80909827184c30f848096f72dec7ae4c1182e233ca607c89d1fa9302e97691a9067530260b08ed49337058c76845e585c2428a17cc5e5223d0bd658c82f905ea3e3a4c6c989131a127c4cd4aff807a2bfa603c041007a39fa600c10d1cd9199e0e28666973f2e7c0c681811dd52ea65d48f7c93ff20dc6fa8159192920be9b88926896320bc25889ff284e37925ecc35f1bcd1e5e656816b1bd100263b7800883ab1c14939410180e649c2074c15702b23262004c7970202002407481d51ce52f560b9815d195d2efe027830517d12ee60b88cb696ff33340b28ed495af32940b58de0958733240bc8f7c95333a147b381971da926ee5fc8bed02d22f52446c06f09c516b6234818f17b91516144828d1ae90fce64881731ca10c062bd827b8e6e19e2007c737001d07260b5816f1a31052679d8bd91bf5033609890be801f003c066856d0e561c940e48641059a09ec1808149028e0fa2180ca990a421124a5942cd8d7a161c26485450b5909ee0668729039219042c3856d07c61af4392925926f61124290805b124e50c444641c9819a15b4337800f055a53ec392872b17720fcc26584c90286148403982cd039209ec1f485c7100d09ee1868301009e184c310827a8393042c0e4801b04f211f45dd42cd8cde03342b68bb907e6050c5d794250996003c37787250e560f9c4dd90570a5244ac30a862308b6151416649bba12603cc8dc88a11442110a1f9c0cd0ada003c39583f31376468c84f94a90a4126ee066856d0cf20fcc066856d001e0ab439487250e560fa40a4852100e6112436b8579237a49448fb87f7112b213c45043f3819a15b400783e307ce1c9439583f3055a1b5c3fbd057290e14a21f9c66f26e20fcc8d191a1065a2b5a393c25f04de18921f9c2cb05824dc419940cd819a050c39d852100be149c84980f307e60ee444a427f8c26188413f4545828642e4930804e8887110c2a28d0d02ea34922a2c17102e64022221ccd11eba05f47c543f3a3722252066cac3177e1cec337800f019a49cca598449213e14840a483bd07d10336337873b055a53ec0078bbf019a468c8d0852115ae469420f806f0d82007c01283f303ce2eec13c40cd977e19bc39d82ad29f6003c9398443028e04f406692510dad033636b87f70e320332221c73b001e110c92886790dad110e39d85210892141c3378bbf055a53ec0078c010cf219bc15687f724e608b438c8727019b151406689bb08851c9e2908073055a2dfc3934c0193861b5c1ea872c977f149c1f3873b055a003c3fb86d69777015404e472788fa429408f9043003603e4393809d03ae01525d6ce3902ae3bda5bfc11f00420a040f34b4d969a2dfc0b681751cb12dfe804816f1c812dee79986711ea92d367ae8e0d02f63e2a57ac61523b9270e30894608daf2bd436b89c3190205f47044af595ea05c40b6817519292bd69f3816f02e632224e1c17b27be333236bccc127be37fa263c5dd0baa2bd2007c66f098e15b439282ad29f6003c26584c902861484039839f0216006c85c86130c3e120404e83dd10a1003e263856d055a1ca4116800f0d6b09dc13280830c4a115c04e444388861ad478b81571cb11ad60b7815d1bed110e5c88ed902c63e2a091cb7f0245003e1d1800e806f3834668815f1db1003e26387290e5615b433783df07b20f741ca86b50dae003c8d183cf0a52107c01b942523422fbc92c400f898e15b439587250e5219bc1ef83d907ba1ad436b82ad29f60e549398443177a0f3c82b83bf169a003c0ef84e2801f03240078bbb138620dc72944438886) (ReplayFast.packedGroup 6 0x3d5c2ae8f54974315846db81891d512df67238fed05ee3eb25b9cd8903423a1a52bc67d14ad2d3e52c83ad159d2c862ad856120392b5e56b8e84962b2edc6c34adb99d238740b58f2c95872bcc04a8a088ed72c1c24e8b208d271dac1d78692950f2a1c5618289051a31c2561cc4b18ed2a1e543815f15860a241468d5a9587358c1458ede950f2a1c70d828b1a652a6631c86230492263c24484b50fc12a0602b846b08c62e02345c0d70d15295e341862493bf06dca1590a6933b10c421b90209323397c6af81891d8d260e32a865b286e411c58a471f8e3e215c5a48ab914fa4a9c50348f991f22a624bac975031606246dd49759d5a063c6a848f991f2062c0c08f0491f339b40c28eac89f713ec79d80c7199913ee06580c519e5082e27d92ed0415236e2268fd88f9b015c21b842b18991f260fd83388f371f343cd476b93060eb44ba470196b2230a372c2d90d924c42349c3b1145d18ce4c8849d13390da632d8633046a4a9c1b487cd0d26460a2f5cacd13960eac52b45098a1231e42508ada81e30f7407845d7a7ba317c76081891ba516b634f833a8a2b06746be4509894a31e226bcb7318c510663e48418893739fc0ca8ece86130c246b381891ccd0c260c181811a950be628a850911f206345d0403182ae00c210ad4bd1399076610a821b04160c7c7c7411181da0442078c1d90d42186428783d9079a0be439684e901e10be611683cd07b219bc35086a50e9a0e84a7a41d98a1e19bc1ef83d9079a43443a68ac30e2a0e8c1d08397079e143428882f9177e4b6c63f84d70936506c20581d90b5a021c8ae8155061216aa2d6c1b30cde039403a89350bd60a94336906d11b605520ecd0d1036619bc86c92ed03b2021c8c6915d02aa09ac035802127350766072807503b20ce407b84e910ed126e96d866f21a213f424d8c5915023d7ca7d876b096e14bc27484e709ca42b48d480bb24b615ac2d691650dee3cfc5d28abd15fe048ca6985d72356277c5be81a11059175e2eb8a492182177437285d50e022d3a17cc50f07be19bc1ec83cd21a21d34561871507460e841cb8bbf25b60be463f941b131a0fca63fcc27272242b488142f9a5b6143433784d918b22a047af94fb0ed6497c25b84e909ce139485691a9017611740919265157a055403b82f902912efe294852720ae186c2739417177e13b263ec87b067911a60b7846895033d7c25b925b150130c69ed93e089531a7c618412b825612a228ac14d0a29146e096851a921314ec48448ad8c5a22b2088c1250221309e07d8c26924f1b6c4934b93842e2e4a61fc13f187d2ace0958ab286c315dc1b04667843a199a63dc23b28b503ae01580ea826f033c09b487d8dba21f263ccb1b093e2bca5c6cb8d1fd131ce70c8251192d318e6cf8d41032e35722b5d3050ad635040c58d7692730ebc49c4c5f831a06446a84aa382b22e124dec9bd15362a8a62ecc5d1fb524e649c836a98bb4fb479a4c59a20612da62ac04100763712627c0e1097d1dae06b94fa86131b7493242f9a2ca1bdc10c82f90ed6072456b830928810be657f8123189e0be408a8721993a05e46ea42f984321dfc17c8720989f08640e4816f02e63cac6358769051a02aa5becb7d1ba920b663781791a551c863c087c5069e32fc3908d788ed738246668d871d0a20b4390c77b0efe1d8c3b5943505661c82625c28b19c9311e37c852698631a945df4b97986240ec691846520552a06382920a928b2e5c78c82131e6120de30285fb00d6088c94780b28393072441b44c7898e2a023f9c9450fe531166228f10986330c468b84631a3930c6233846b20490a9e3088617054d25166188944984721eca0c4c099d8a3b643388ed0971f2e3c7a34bb9988e30245dc8e0902b637d25dccbb902d23792604cc47184605b46044c47988e37fc5dc8e3c988f308c7ac81571df5300683991b7070d1d961ba80910ce2110a1bac76506ea3002622cee90ce23c5a621d2170dad2b0e38986fd0e9920de64781731c9913b62768837158632a40bc8de49587059c0b18c8087e70fcc5618e049883052437b867118820fce1f9816b02de346a620c1490dee19c45d48b9102f2332261ec4370862392a61dc02b22b519de86e8676986f0e3c4b74c33a1620cf260fc163183d2f5e6b8828b1dc52be606b919895032a0457c4b8395720e3453e46f78dee3e2c5eb8e0c96ef2e543de45998b3217ea018c16b00612b865c18b76817b2b8405e417182e24f549f04171986605c40b68ab718d530ce9eb93d912452e0e5c193c91d292fde72b8bf727ba063456b4bf797ee06440c6816f1a4d2fde9e8817927a51e5e3cb815902ae321a5eecbf71be22f747684bf797ee2f740ac8c9097ef2fdc7024b9f973e4f92618c46708c6331258ccdb103123a8a17ac2f5163116b62d69164985b0bac0134c2781020ddc0aa41d583aa3d8a611c17b1772058c7644c218c8e0994312435f86be392217ac2f51c3e0bcc7074837906e13b40ae817318fd2b860658ae0983f05e40bd8cae96cf057c0b181611a1127ae4f58b6694230bdc5084b3d86ba0c5a4ffc9ff183e060c59e4c1f9ad206046a64bdf97be39a46b481a11e012f7e60f8bdf1a99307e0cd81951d5130766ce8ee5032a3a3a60ccea31b62065477b4c01999205f47aa43d787ae30025bfc44916fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x317e6608c5f1e65056e6f4815b1bf9290687d874c85e7290470a82f31c5936561468d949a0b3bdc71c815f1a0937c611481e28dff16ec33645098a121bfa608cc1102b605b46f84c119da205847024b5998222d626d4c041007636a26cec4390eb9299e7778e2b02ae3d02531ca6314cd29a69748d9c94c7153c5318a689bf7057c71e4ceb9c4233ac0af8ee49bef04fc9bc447788ee1342041c0830bd9096e0e9863104b523be29988ef29c137b681a8e4f02de3dea6f3cccb02f2381a6f2ce551f0605ac6904ddfa7220dd23e1c52d0f8537661d6879b2975373e24e94ac9b87115431588009b2f173c6cb4a619f8e3e6417b8e2893c327a44f08a6093d30e441c689e89b83055c69c4db9813e533c0504da19b423f1265ec01d081132ae65e8db902e605746554db99dd205646794cbd9d8a3cec0b38cbc997f4efc65f817302ba32b265fccbf1d8d36de6db8db902de05746f44db9a7e638ca6dbcec71e96058c6fe4da19e6205bc70f4d999b3238cc7a5816b19f53666a69816f02e6321a65fc167197d2d76276837322c9108e01284228d8f1b343638b5c9b2f454c5104a918b9e19a4a054a1f95220e4450f49f994ee0e444fc4d918cd20aaa12cc62d056608cc12c47ab8bba1eaa3d4d47d0f52437a510ca21278927861c6838f13c1362e36185da8e0f0e3438042f18fd21ab431485dd05e21c1a204c63f08121af49704d8184420d0a6bfc5dd0d5d248e22d845906a2009a3cbc7971245333e0e48f76908f014c3408589247e014c83688471aa9325e5958338982330440ad81611c1930466fb816d1db12d6677f8c111eb91d467be8f1102b2346a380c3ad0e021d422fbc4090bed230e461894f96b232ca4a1c94f1286330c0ab8c8a924737f465f815f1d8d147628e8922925b115c9a8451d925a333c0b68c96858f147c28e82c69aeb0a341478fb692d314ac4b494149ad73bd471a815f19fd2e4e67b8e2b02be3bba0eccb9303b23e8c1088fc883ef0db452481f69ad30e1c1d345078af2141c19e4a87950e4fa26b3c6150c36115c9de4cfd9d92066473c4cd399a633f47b44d659a3a3b2c0d28e5a9ab71ce46854d55927a31f24c4cab3025e381a0e3c1c70fcd08664c48e0083b308640ec4d519e96382417b8f22860f3bdc7fb81971d4509fe13f830704f1353e01580291911089e11381e29a1701c403484be952f342c54b49899a56066c6f24633931218ca56acad51da63d940cb8e829a9b161c35e92649a9735346a58eab032a36e26a5c1970336353a4eacd4b1a6e065c6a9483393aa08ec98545f5842e20ca2f9c5f50be601d268ccd191af133d667a8f6519ea3b4c0cd8d849a9b35ac78181a11cd5352e0cd8d369a93185430d868e9a83063c0cd8ed499a733f46694d379b7a3c1c0ca8eae9a5f112c49a4d25887a10e481e4c8f991e538a53dcd25030a29ea692cf07031e35ba67eccfd173639bc0c98e629a47270c92e4d1f8c2e18743474d1d8332067c73d4d199d8e066c7a14d17808200ec6c04d0b9a1606140c08ea89a173c040c58e6899fb06140c08eae99f3060c0c08d4495ab478456a4cf599ea3c0c0c18db899eb06140c78d6a990b2adc69d48cf853207760ee854d297107760ee854d190908fe11f94568bd336f475781891ed107760ee85e88e3f401c7ad81731a1507762a681dd0e9a2ca41db41dd8a9a07744678cf516361d1c38f836c99eb1b04678c4d3165303cc9bf4b1b91fe2ca44dc853f16351c7e5a389b70e3e2ae2467c5252206233a677c8590fd2216c8a2949c99d3281c1c78ab899cb4aec0aa4ba592ea2e94a144ce39982059c7644ce18b9e1baa467c2cf119d3376159809098f331e41f4406180c22bca66dca07072229f208bc6d5022d1c7e1d786c30e3d33660948cd899ab09d406e8cd525f1336609a8e76992304c40928e9c923732447d3891b1fa533266648dce99ab46dc23a4cd39dae065c7434cc99b96158c6c34cb99a4634842ac8ccc99670eb48404ca3a96e14a263cc35b0e9907760ee8c78865b1a6c19641dd83ba32a42a6852495272a4c91d8ca31e6d32be9288447810e111a654c457096d2aa61c68aa8972305ec0ba8b909947157479c4c998df64a72640c0dd24cd31c623e85288d2701b48eb45098a121daa2dfc6d10b7d080e10183388bd71a4c2f5455f990231c42ae855f1ec52c4e5898f811f1615747c34c91992233c412a8f949923094c1278cdc991f062c0c78d4e869b04d41a64c8d824e3a0a642d11720cd320ea2992ea990331c480885611ec931fe1ac835700e907760e081dd18f3153425a444782aa03cc36b41dd8bd215349c485250d0e116c45487d5088e4c5446886bd00a207748494c71a032404c2b18f66942b28544c383b1146528561d792388dd71b0c94c86ea919f18ec30d845908fa2bd450a88cf00d249749b284cf09a21a6c360831302151aae35586ea98c7521436191e50e352edea448a328aa34ab498a868e896b12d42a84717976e1c5a62fc2511e391bfe2848b408803100437f4c4b8d66133a38bd0051eb2158c80145518aa2312c2ac855b206915467c18f890aae3df225ac5510e2d12be25a84af00e922a603894c083bb07744544bb7976e157c2b09000989740ec2b1903e977f03cca354717977e1c5c7c245518aa215542a98f7a977f157c2b09036976f) (ReplayFast.packedGroup 6 0xfcc12681491b32085c33780bd057e1ecc31d81230ad23f44272850d15fe01d40738abd04fa001430e92dd086610b42a881c91ed9039e11481df0dee102c5bb408384c626bc18f40378396000445080f70246039c04092510cde148c2a684d9045a00dc343867d190217bc9d785ed19aa308492d8e17049a13945a681d915fe020c08290c7264a03046958d7b02f6361a082c431086e30f44ce817b1ff9020e0918dd705ea36849008112806f153400088a101ee005404093ef006e0f3463e40378396000411688a101ee03ec040874127de153401b809f29d618e4041810389ce075a041d25709f2429ca64926b067d00de92889eb045a228407b80fb01ce19bc9f784d9049a1b8419f8d4d063e386c93584f903ae00dc0418a7f179205ec17d40839c2e048c00282bf213a1ecc3be8dc4806f048c0738dd7000636840898b830ef62a9c3b789a48003072c000874d09da415c5268084800b0afc86387b30f32010401d80051b52363c69a40018e82153426c81cb20ae0004343867d115200dc5d784e7299a236c2e2806b01ba12c41e683a723ee13a470740378cfa1a1c34181030106058c1af8797006e10f410b810480031d042a681cb00021bfc1f4815b24a213b20adc3a7049a13a409584f10cde13644f5815b02c60d7c3cb8bdd0872085c15f87b3100a14142b183231a2e431a0adc4e90206415c1e791d10a5201b46b34157887610e45a240018e8219bc2a681cb024615a40ad8baf0e060fa41d3824d1b6e45ac27683d7042e4944138924101922bfc00090c7085a055c249470383961bfe1e68bb882b7072c82b854d02b61bfc4ef87028dff38341f4415b8e820f342589251175a49040ad86e109f2277c26a869f0d7a0cfc18f90b51c2e386c5ac81d91c1627847048e050dce2aa22b4c5110295072e0e580f302aa023400e92db0532424c090806f00e2148c9f791c71b7215a488e854d1152246c3a686b9149a133c0f1840b0c7a43649cd8625141619a437f491b89b2055404380bd003a4fbc33787410dc213e44ef842113461984a1592e5150a0cfc13c82c506ea024485a89e113320bec70487170eba246c8634133826632446468f488397072c3a08e19079a0f3c88e852908b632a42a681b318f9386665181cb83960f5409f810b17b6016400d8023223a332a0e5c5691c32072c2b48449079a2ffc88e821d0671072e2b481cb1c330e9c22442fb842e08447ce41cb8ad238543a681cb0cc244741e7852908b6153417d8c7c839721443a6911d039620a4332823b05524ddc8bb80b11c31072e3a6911d273a18ec88e81cb067136e62b48db90e82190ca0d90571a16424a6dcc5690e9a18e482b92db01e60a64a0d867d28d515a65bf8c710ad126364c689b298e3293461f456996fe30fc3a68569079a31c46dc4e198a9a116463e4db996fe447499f8529079e116c665cc7d0a9931c65bf9056987f415c6dc4b7f81e622822b4c56900d601bc0859057265915a631d85690b12198482b93bd00d20374085942b0042079c6384569987e0fa482b83bb0a9a44743708b7f09f2050c895856896ff447470c8ccb216201c40348b7e9c6f03c400740df81be2f6a665c2050dc20cfa65acccb196a05cc7694ccb82ba059c6654e35a132108223bc22d08ed051606c81449c6704fc619d11d186538c6a8d826f84de036c9de84570e4d38be717833281f3047c01080f9256538be0378c32972720cc976416182c22e4a459c8b3231137a68638d95a3260eac4c64a699b2a29a26ebce931bae05bc73a4cad9c8e05ac7b44a67836e1a8c27c415b82b6299a63ec6e118f930463308e0e8bff128453b4163982217fa074c1631aad00de0748036990f0564690416182c205940bb8de882c3321c0b08cac9c5b1a6c6aa41cb8396507a715c5c32a552236847888d212538a636b908f07d1001e66c8e251b663d6475290031f523ffc14681250422001a5a7ca7715a6196c3758b4e9c4b448c7fc4e2399fe05e471a4cf79c5633dc0bc8fe69c430f641f286d698d705cc0b78c6a8b3703742cd4e1f9fce3bcc0b28cfa9c3718ec9ff4e1587aa07d61e684488197032c0fa415b82b605b49e74d9585123652709cfbd1f960a2c6d74e0f8dc2138a6b4c3d5067104b609a812d1c75033e06080cf1b6134b60178e3695670f346b44001805600b40008e0f1c2a4ccc696412f956604ba708c5a104f9383626a869b0d3e2a12700c16b1bb9376e1469188955343048ad81271bb529de5548a769bf7099413b86249a1f1a6c27b4ce39a1237ec77d4b7f813a007c21048e99a1e05cc7b1444996fe11244748ce29bf33d9c0ac8d109bdf3b2c0b18e009bab08b4856415782ae05bc0ae8dee82af39340ab8f0c9b8b37140ba816f1bb53716a538ea4942300ac0168df8892739fc7018f4514223c82247c48f092637124c4d0fb272104be097898902523752705c9991c1640e421b90229be716f42d54c119822324c0ac8df2982305ac0ab8cb4975b30445d6499988723832095c12b13323842702ce051ead3366015802d1c2504ce0998cd89c330094010842100e2042a6fecdfd1cf138467a48e07825a04c47034e0d886610ec8144d8fa3be363a705c435087a409a704c03d007635120afcef91a0e057c71d4bad975a3d52702d43f1df137fe6ed91351cc137f66ed816b193d)) (q (ReplayFast.packedGroup 6 0x134c09584d10d7a06dc073842d092222aa0e4d16500420a344bc8145804245940c781a10e422e9206fcadb25da3542046c28d00432c54635882c800f1e3461a400180020084003808d028a037c61f8448828b023400083e300424474167814518e21d343948e30828b00040108007011a037c224408d800e008484992db27de01c404690fb0d721f4c8cf408d8002008407992db05320514046909300e24fbc5bf80df000e1d344f0854b083e342c1ba871706da29c48c2880b2342110c5248b34828b19fc342946a811b00840798155011a424c03780710a464fbc00083e307a6447416082cf149a1d342a587250e52107c4d791a109c50506a7b8f40825f1fdc22440e39b7e2a6c7b5402180020f9c0038bb90002001c36b85231142485c07d80f704d2097c16783e300421ca413789af0b122ec49a280e3169900861f183d3059e1d3482e8644800f0f74000c00104e60514003911d211e46440a08c71187e415c0118021003603d49c2809d00da03740978c0d07a207242a587390db60efc20f918b06861af48d082208393464400d908f20ae30343a685291a92072423e412f87b20002003c00700020f645dc40e58652170c03940839cc206246b0400784e6001c92887290e721ccc2a5800107b2228407b808124fa4fbc04182ff275e4e444f08227055a000c7048cd9025e0394142936f0b562d3409b8f55200605bc71c40e5849611da041c00106ae09cc00392510e521c9439c854b07a2228400a852327de0efc44a808304f601b404c80e484f702049338c7f1776191c22590992849020e06e9089089e1712003c00107b209cc003874d149a2622003c00106b20d5c1e883d904e6228407b80fb002a148c9f7827b000e0bfc9c886390902040c46786e1068613e40418e3482070fdc02b81030559001e13988a1002a00041ac835704f60f441ec80f701f618ec00388cf0dc229e41a184f9109e020e2e194c8800f09cc450801500020d641ab827b0e820f441ec80f701f6148c9f783450a5e13f45d7854d24a229e437089eb112a0d0c2d78661108e47c4029808301321aa42e782ab1c4a2d3c003800285570aac2968b0918c62c32155c36d00c2260c375427b895e3202139c00107ca0f64710908f0891098e50a8ad2839315343708312838f388c7fc416382c63412002c13901f1000600081c72212152c84f800507aa1c9471981c8839702e4a6780b6838f0014000854b079e44ac39987250e521cac1f483a7038e37ec35a845700da01a41568c3323a1071e276911d0a52116c6aa41a9996a3c54089cc871f050016000854b27de148c0029109213e1dc420f811307aa1c9439481a9010235520d4d109189e1be48e391d927de06a4a1291d124fe0aac19941a9a38e44248ec93ef0c0a504c8e840058002001439583e8800b000400288a1184e03dc3928a84800b000439981a90226148c9f780010a960e9c1e687250e52001488e92db212603cc425829900e251ac1df841f0c824684446400597c6093406181491b320fcc8b28217141a298c1a480050dee19c415f87b3038e1ef44978903093a23aa0e3c92b110206c41914005923e366410b824d000a01b40388429088a112c8ae9211172a2bfc6f44005923e366410b824d27de107c07390b7008210b42c389af0c8209cc5f28abd1b2a00120d4c11327de00042a58d0b096e48440d48733074d06a618e8647079a1c94394906d1aa9044e39c8001800206a4651811282c733ac338827a8227044c3a6407394161532000c113000201cc19581630dde1d320b1c00100e6228400a80d90ade171c9ca808103960f2c0b14073a7de044c00091090396071c0d4874d0fa62bbc20591d12212427c2bc8072838f044c0009109189d044e0008113038e03643fb41df9b5e3a840ca8ef483b31984707854c838f1d0408981cb0352071c4f08ce303af307c64481671bd5072688483cf20ae47420e3c1a915ea044c29441a987be0002089c001022622840e580d90b8e4e5404083d5002a03642b78163a4ae2db20add00308724012089d3ef000244240e5815b283a474484f84e900024764089927d03c6056ca0e83d50396141c11693ef2212102c46886350d7a169c84f90ad0cf603eca35415b800244f402d910923b2219c0e586bf27de1a0c1ea867d09a22f448368cca8227148c00091d90c7621449bb811307be348c418827928ae071c07b8b2b1ad1044e00091d910a218ec9f7913d00b6044c41882790042006c0f3868707aa056c49685a3112e15320adc0010d7e44248ec886727de072c4688e2d25dd044e000910923b2219c291885126ee0f2c2a68c11079644f402d910923b2219c428863b27de41b463e41058b8217ea002c24d28d609cc07b8abd02460012073cccf0392380c0bc8cc681cb0ab48e84037a0ae4e12000c54d0396000401b874d01ca1b5c1e683a30e2a1c4c8b281491b32085c36b90fd045a01cc3ec84e901e2144427384e501f6048c4e385eb02aa51ac3e4833918160a143348087061e37cc55e81a9017a2bfc37b85d92311039601b874d000215340e588a101f601ce35c8dd521f900de000852303961d0401b86d7079a0e9c31d93ef0a9a08b49bb918d00e619f4a35906d002a03dc63e40738c764fbc5f181b301ca03dc9b8815523a2134400e808d00e6101ca9640e581ca) (ReplayFast.packedGroup 6 0x8b4125831d063e10ac986831106160fdc30f8613091200bc310858700964c8c12d870506c209f45a5835900f20ccc3ab879307f90d665c4817318cd0cce02b83f72a2216440b98b70863f1d145f9431d853208b4895955f25b5092e14c850f0c3e092c292431398ca314c2ad8bf8861f015c1fb80f30625092e14c822d061e4c349b387090e92092c2a6430f861e08b2189cc1318550c3e187805707ee187c0838c13185614a2187c61f266a14a2125c72b04950c0607b88a085eb415c99f42aba166231c19c86df161d09ee695817718dd09ce0148cba84df0d4c463426986da24942e9892882b71ce40ad407380e6556c14c425f80be0174a83425b84b62fac0938bc484b704940988bc6840b097c12d84e9040a000436085b284bf08141ec83cd0002096c9b3839f0d421a942c3830084b7081435083cd07fe0002125c6db2165089e319898c840b0004140815b8ee60002081d0b30dc21532072c61d0c2e2efa030c13104090006000806101ca162430985870d4a188430c815b070a0dfc08194d1242e0bfc9d7806d00d61804347872b1481056e072822700c2188435280010ea649d435086190d4a16242c6847b06e6536c86b815a844f0e5400041dd872225fa072c1dd01ca418400041dd80020e54072806120ae027c12490e283931a8c25441c79682177459c40e58002018407292bb065503960728001072e01844c48103a5760002072c06100024aec17282ff00d203943a6872502062a14833800100c20bfc02c93af272210044c741038a964842072c06100024aec9d782ff242e4e4492880930a5e1ce48ba80e507120de40e3854d0392148c8459371044e192c330824b162627344e294df0ba626fa072c639076a4aec304906707d21a3c02c806b00da0b9454c810303ba283c370859d0c020394865923e838f018400092bb272249448ba87390cde0bfc034909300d64ebc90b89eb076a024c297838906f20f642a681c90dc2148c845937109e2302c113864b0256092c0d8855f15262c4c4a28d17142242ac6ed8d791b0a1b9c0e3424b86da44445a386c30e36216c3d38a07149629f459b823304b508fe31a92e0840b049c09a8e8283ef07dc0cb818b1d8d07de73b81851cbd07ae5e084851ce9072617286e11509018603088c50001071e8699125110e0ec44af41af932206bc6bc81951ced06be0c181811a85056e6c0833c80c3018406f91c70459037e986829880e72da45ce406181be07ac030800107aa2524000807307ca471c1ea826921f901ce37c91d900020f54971874d07ca1ddc039815a81c30384844415b891a249c0ad8e2b28061dc20adc48d124e08143b884f1284901ce000874d0eee0f941ea826880c307ac1f381f703d6037c000825f1292000439c83e5238e08fc3a092d704de476400092e303c644240d7910d09a20dfc93f8d1f09a6474435e83f10c0201cc2e380bb02b6287c66d81c702f605f40ec80611915071e58b81c7076226544fc88171399071e51f8a43102e29620adcabd038e33dc0e4815a80c30184296824a80c301841d88a4a82b704b471e8fd502b63154a8092f284df00041f28269a5c647649b8820a84bf000406f81eb03ee0f9497191d92212219c934917504170ce4973820483ef0f540f5c0df00021b5c88e909325b6016c0f581f71c52082c35b8733073a43ec35c81dd12c6133c53388528417000406f86d7211e07ac3a6911d124d07de00080df0dae07ac849805b00de01c496d83d30e560dec1be874d03ba41c435b90fb0d72181446988e108860dd436e81f714ea283453187170722284a0f5c0df0dae424c02d806f25b6423c88e80010e7207741da8e2905924b9c70740df87be037a0ecc9b70a5a26520abc2430ce2345206fc0df00020dcc1bb8397072a148c0a983dd07b21d34392854b0e5247cca16815721264afc0348d0b0d7a015432441578002055c8ae80692422249a0abc1d90292459401092f1017a00ec14683f31b32085c35e864909062f5420291a5025642dc0ab86f70ce222ca0eccd0b096e558423c84d081bf037c849806900020de41cb852307ba1ce452b8227283a07640f5915d22ea07220f5d41d03d6424c090806925b644740008373072e45748ba8ba5136e2a4c6648b1300760a34434813683b307ac849806925b6423c00083730abe0db4105915d072e0184849806f211e44741b9839522ea292c12f81d92859097e32e870d0c6a2bc45038a7d166e117c9c0420ba03e40643738fea83d7424c090806925b6423c88e800106e60e5c1ca915d03d6030c3379175041607260e4852d132a092e58683b1147d07260e48a4a84173aec81a8d1b1b96082c7ef803d1a4a00a46ed41eb91d2404a0e4c061076226da06fc00106e60de41cb83950a46054c0a883dd07b21ce452b8149018650741f981c9044e1bdc06f84d30256134435e81b701ce010405c82850cca07ac55e813681bf1bdc0a48d99042e0fcca0e80c300020dcc8b281530cde0e5c1ca836526e2037c05c8285057a1ebc3b083b281bf048c12581b10646037c29688f5161a0ec409b40df8646048c21d8d9915ae00f409b92f30512037a125c24b00c20ec44998937026d092e56b803d03160c8c666813707622b0a113c67b0d0250b20e4cd99042e0fcca0e91650cde45d4010803b051a0af43d981c926c2))) (q (q (ReplayFast.packedGroup 6 0x2b7a24ac73d15ca299435b8d7f15bd124e56e853b1315117e8dd845f0171122636982a8890b13fc3d542cda30a0b3492d447d8da6143c0e8826909f20c1488e447b86a60aaa23cd23f0c01071646381c5055511de29286150a4e4b6c079896b26fd043e0be817527a100ce2a2803280ff334c087807e88eb22e419f447386ee45e4414436987160da2235c5cf27f9117e045827a88a31cf44b6444f9962062c64d422d91ae08b428e4007800e166a072c00701c9056e003815a887f001c6fb4437800e462a218c007259510be0038c828857001c64c441d800e1c9a20cc00714ad0f8600383e0880b001c66a4401800e132a1ffc00728d50cd6003833484eb001c13a4303800e0c0a056c00701590ff6003929084bb001c12e43f9800e1a2a190c0070641013e003804e87d7001c21f43b3800e48a21c2c007112d0df6003911286f7001c8364379800e50ca1bbc00726ed0d86003909686bf001c95f4359800e306a199c007241d0cbe0039264863f001c949431d800e11ca189c00720d10c3e0038a728503001c14042c3800e11d215dc00710a90aa60039166853b001c85e4299800e13ba13dc0070c4909a600386a684bf001c962425b8c9e19545ab424b8cca0b0a0eec1dd12dd08b60d28dfc828f051c46b422987261ff210ec18f1d31083e1d783b11461081e567838f143507a616e833e83cf001c907918a83b732149e94147828e14720eaca5b07562b420abc8d703aa0f740ab41b5883a21920c3ccfd030e0634730407f99a601fc6b28b9b1cc5051e0c981a704f635ea098caab093e2a82088c6c30d9626aa087c1931ac9037e06f810f033e064c0d38d56821f037c53d8ed70336362206fc0df021e1454765410f830e06446b140df94f63da206dc007065d03566568d1281a319746ec40af8e76356a04dc14d13a9015e092805680ff061c68e4079826a381a03ac0a3015d01ce997883680af062c087404d82522332025c42f1081009601294fe807f310c5dc4039927a308a006c3af12a5001e14c800d000e051c199913c801b00e40068bf1000d00e6003804d0666001c14c80730c3e149433c854b0e9900361998299000e0aa42b7400780e6015c1fb85870b121634006805d008e012412f80072a7a2ff44a0932b03ca41ec4a84007801a011c039825f00ae0fdc19982991746136401c803f0b12161c1348075053a026c22e804500960c740248175036a081400340758a5a0d7a01fc00d008a012c039825f0092011c02b83f717a63134092803f08ba0a7404d878c807f0034039833305322e8c26c8039063a14bc02c8013013a01fa01cc07304be01243e680450096011c01c8057005e2f3c60a8c4918ce049410783eb0b6210643a7400d80ae0fdc00680d105390036199800d045a01cc30f9321007e2dbc0be807517d900fe199800d007e08b499080790aaa01fe039817502e62de41028b8680f30ccc03980570c3e0aec235817516f201d61028524807f00fc4308bfc807f0ccc01f82a928e500fe14c800d066601d45fe829906f208a42c380730b1211449ba8057001a2fd42319535066618843528613007e54bc13e89ef01be154c18b820517f501d643083790452081c2c380730b1211449ba85fb0cde54d401f80750ac205cc5c040758c42184c13e8a8101aa015c01788df13de05cc6018b81026210cc535831e807f01cc2c4858701b617ea006c299066601cc02b802f07ee2fe406a822d0286092c6338437007e1174609829d089a558c06e92fd09b201d45f08207001a2f3c01e812522f60442006c4d900ae13a489b800d18ca312403f87e3092a2e9a01fc29906660c3c226836126122e141878057053208b40a1824b18ce10dc5fc80d5066600bc2c3858d184a01e412d8c29185e04c40ed806b043a130460a866f007e431c2fa824d03d230e20edc22d0b0e184c2c6858b03ce0794083831103b5096e02b83f72a22096a187c299045a314c0a1824b17f20ccc02b837b06264c5c624835908ca2e14187837686b3015c1f58c5318ce10dc06a80730c32161c309858906b2131c1fc868f0f261fe42558491174e45a49c28aa317c10dee6298c6700e6015c30c861318c21a3c15d8465170a0c3c6028bc2857701cc1b685870b122bac2e98aec84972fe406a807300ae00bc2c385892a6a17ec154845106f230943379375126a081c1148c2f182a04c401f82bb218e4624a918285182e092a15dc057085610cc62482bb18a50de6039952686ef01cc1028bc286bf01cc2c3858911e2239c2e988e486b301cc2c48587098e2bdc2e88afc86670a642b69554863f118c25640dba256015c1fb8c130c32021493380db0552497218ec07304be012402380450d42161c2c48b031746137448c8911122624542e98c692a790aa6039952484ff14640dd425b8c42161c309827d2a4612f2125cc25182a0a2c5d341e9862207a2097c05f00b212e2039c29900e60f9c38487490d4a47641ea8783249101ce14c874900ae0fdc350861f0d4a184c2c6824b089a08b4039812f261a1224384870506c20c5c13f91ef00d64d4a097c07304b61a9409782a90c1a2cf2154c22d00e6092c12d92fd00ba020423d80dd0c32188442682a91852493a12dcbc3137504be116824b01ba01cc99a812e80e7187c18e825b00e6149212dc0570b12162c14c850f1302) (ReplayFast.packedGroup 6 0x276018805900be12fa02ac0150026055402d8059002e06ec021804501920294018872b0a9a0dc43ee874c8033016c02c805d00be0e74a9b4017814a15b4097803100b6016400a80130032017402f82f502aa005c04e835102161f541c991e70816078416a8055061a0ed41f4405580b600540098059013a0d44137810a802f029409782f5002a148c00981550e9215c4018805b00b2005c02e805f00aa210c302827f021613340f3839305be0d2c3f081e524fe0c5c19391b486970054009812f19ca0bd213fc27f025e00c402d80590092011c02e805f24ae44341a585cb2a6e0e541b091b30cd90bd6021804501920bd470a4351802a004c27681550697010c02284ed0dae0dcc0a2427f8a920292097c575014b0124022812f09ea016c02c80150026010c1a581bb05f2055413f805900be00c41a584bf00b606ec0248045025e13d41b381b112220294480434b825e00c402c805f220612ec2bf910300be00c402c84bb06960d4405288d9002602740978015008601141ea809b0b160de47378ca702aa025495d889886f304bc024804303421db2052c12f009200540098043008a029426584e11b8e06540d08f0f106a162a1a8c34b00be00c402c910309760124022812f09ea0054009804311ba23f448b84cb093e37340548195034222bc78983db1d990d2e0248045025e13d42c38731123a14fc0248045025e13d42c38731121509fe2798586825f440c1a880150026011402182f902aa13cc02f803100b212ec09783790026027413f84c908ee13044b3834b172d09fe00980450086016404e8bf6825f09fc02d805f0a421fbc0974379808a010c1a8801300b202745fb847711ed0d4602d80590af606ea13fc045008609fc17c87b1002a004c0aa80310a3204bc5af850506a2252c48b88b506f2241213fc05900b609fa2c3c34b121e14fc4904579834239ba1e5c6e10b110d9e02480451ef23a1c7c2873f227d07a60c68d7c83af0f3406440318e8200c495d873903ae25744b38043006245d445e865d114e011c00b804500ba22441d883b50af20b941a1893d12a21a6c370834506a6247446581e30a82542c356885b228a51144a38ce100a1075e0188047103100c62c380310e7a22f4024836712a2196439c89670d9222444b388bd11aa07a4465838d0e02003429787b1123900c62c38047002a004c021805d00be1d0446a895d117a00c445382cf02aa22440a787390af225440eb88cb2572251c30085d317ae3bb20ebc95d1b16259a018c7410b0e22f40eb8059002609343f088d5071e08dc00a8043008a0554448814f0756163c3e587ad121602a48f18d6118da358c12883cb1ab2355c18880311a51075e02c8013049a1f8446a838f00b6005408583a702aa22440eb814f1df5161e1dd85868b23193c33b458d86e215322c5c049008a403c75784e120350d461e283508733256442d437981520124021839886a30d4448683788b130b9489c455d8aba323a2c3c0470086518a1aac7b7205907a602380450daa0d540f444c18a16130228ac3b50a2915e602480470cc248fa279c3b905ca1b6c89c44d18ca252c20dbd25709a6134427986bd036d15a607d8c2d02a9155655289c88aa31b0417082688a8b1974a85451581721e7a238ca8d08e21d0c28a447188e243e45478a8d209243344be874306da00041ef88208a2b0db400091048a1313d4687948f099d07e65c58bcb03f105e67568ca102f23772220c44124bd086e10b821b0ce9139e0a7893888f73ac40ca8dbe88c7034c5ed43859e6a367c0c18ee686e314a422c845b0d72415c95a85270a960e14097c12f0365071e39e81c683033a9c0c08f5a838f29340e394b907be440c04285270d720dc4231839b09e24dfc23b832f08f6395a231c371044e071ca5c83df0a4a440c042852708c613c43a083cd25b632a41f991650a120ebc48f447b8dc22c6a231c1c7072d0dc611381c70a4a186c881808521ea52e41ef85250a4e1ae4278944326d60ab423b917717ed071e11381c700020814824863714060a0410290490c6e185c0008b4106e22ad43ca83eb164d071e3998227040a43ec65193910fa619bc297836d08f651c450481c715e62b0c90683cf15760e3c6868d090d26202c95681bb116234042318dde88f71ae4102814d0fa60db442b8b4908f6282459c920d19de2aec34a94ca88f7215c5a4820521f64e443e980010d720db43618cef097a2d5455891e70d76291c1ea83d319b9089e27382270a5e26dc23d89b90a2a0db410286c328e21ae43e98cef1361145639e89b688f71ccc4db4247876a0dc41a991e7072608a412383fd08f5141e14080008a0b143c0074227936e089c1cbc3972971089e526910309ce19bca5c852509e20f7c0428ca908ee089c1f944f18d7213be678852689cf26cc3a089b68807056c881423f8d7a009c201823e89cb10e49424445887204d43ac411590060452211c4451c56170c21144dd84f2270c57a883289971e446a944c7967e13fc4e344c1808a45ca1b8c39320cd0d8e11b83ab06c61e1c1b844b98c564ff2257c5e722924bb402844ab8fa6191425e449395ce1d0c2498ae689530e7c24ad20707fa201a249c73d15ca1ccc57486c30e822b8c3278a4d13da124c88d885b228a1ffc4c589c1152a0e5c24a91e7147222b42ee90490c7a)) (q (ReplayFast.packedGroup 6 0x11342bb83f880f739b47708213196e3b540628125007a00a403d8f1101ae450c14282090ebe1d3c21480b52286007c0458089012d01ee0df82130872013e0f887bb050a3d347744023809a32dc76a80c5089215a40148023003e006c04580892322042c779807102863c54027807b07fa39b4092803d0396025c78885631b3a012c26c841f1e19025e01e83f90a9e012c78680a70842136413585bb0eba09ec21a92831e1501ee2b4804d0892008c00d91911de6013c08581431e2a01a4038808b196e3b541fe8e6d024a01ec65581cb050a0a8415188f917263b7412880cb0a9e158c1fc8f1080f70a6c05b404f841a084c10b8ee11dba1d9c77440238ad2008c08580690169008e02680971e16149c0f98f111daa01ec78a85630ad203d40118cb7018a0ff47368029016a03b403684cd0096013c7864097809a07cc7888ed500f63c542b184390ad203d465b80c507fa39b401483f708ca025c07692810ff503b6224804d225a32ac1ec82171de5025e7888f15087212b4337912d016a3114036806b085645c4302407b8a4e11242b484010ada1bcc102404d809a161c0fa404f8532107a026c569022a013488e8305063a4474360850a809b045418e856907be23e42c780ed009e044c094807b07b232fc026881f199a1e043bc87c50f160d3c371809703720f7427d40978a9e081465c407b82ca0f6465f404f863a04541ef856907b232fc0b2831d022a0f7c2b4858f1bf20f7427d8cab0392013c379869b028603b447c8cbf103e22743c0877f05de1e84085807b050a0a8c14f82bd0572093455992ed0e2a1d0c2cd94d504f6089c102834104a245e42538bb280f7006c9678b2a809b04541ee831d022a0f7c2b4858f007a32fc09380ed11f2207c3bf877b0ec6059403d81590ef213943a880970b3600a43c087a1195613eca6a9347009a0afc22e8f770cde08aa04bc0d706221d9c97684fb049a09848bc934f012e10647b8845d113d059610982170b361d9c65541158ad21124069813f0aae387c1fe8589038a049c08582ed17b61d0c00d854f0aea15f42bd83e70166162c0b284dd13d204520e2c2ef0aae0c740b2829b0389155e1f28448863b15a418e85a282cb387c2c4855702ca303c7fc45a38ad2168c224911d07b20ce22d1c569223a034c09f82ed17b6042c2a785750afa15ec1ef874307ce006c2c58589016604a415391f913c204567fc90072006065c08a459b9e46056466f458f994a0564742458b9a4205948024589994a0594752458781a62ef2176c0d3027e2814085801b05da4864059456989da15a41ef8ce316ce059464a45699bea32dc0bb8ce307be13b22abcca519e632dc688889d19f515469c482c68a930c44a5245218cde3d7a285c33704d1142639b854c8a0b391c6ee81a31a6513de7fd8ea1034636ba27ad48102de05ec7a844f380d20bfa273c4e709e606340c88ca124a2351a279c5e924a2344a273cf691cf6330c0d192511af910de3518305086d0d7635986d3086e0d74244830507d1067669b819989ce06740cc8d4689cf358c0d18e6289bf34640c2818f1abd132e1fe804f09ed0c4e35e8312853b1b7c14e44c187d6207225fc3bd21a1045621c84df022907c60f8879d0cbd12ee19c919d06750c4e36f8312890b51bc1d7879a88ef14b489843db87b628d43998a3287b728cc3a08a29145e0f6c23b8a2b0eea216c3f687ff27ee28b45158a3307b61b8c3e983a10746274c00090f32206289a23bc743146511ae28592b10a8e06de28483fd036d0f6e518873d1465010e0a98042879700840d38e56873b0b64273439b871a463a170c94f05c10de60bd8c3086e300048814367929a43ac6f74361865e22821aac6c709090d461d788ec869740545908f68866b0b74360936727260cd2193cd850aae362218ec35328ce0ce43709366862f1b6ca3340ad8a1e04f4056430da2f2149217ad25109b90b8632e8c5085bf0c7c18e42d5a712149c2928269011e003a008d05702a60044007c00f0ad10b1e0078550847f003c11f427f801e25a20f3c00f058d06ce00785f6825f003c2f940a5801e233a04ec00f18fd017e00785e480bb003c5e6405b801e20f202cc00f1135015600788828093003c43d4047801e21da022c00f05c1010e00788628063003c82d4027801e20aa00cc00f10bd005e0078026802b005480d8563202900562ac94e68027404c5908f66801f005c43a8015014a005c0078731044d003e00a81e7003214c402a800f002500660f3801710f1005604e812f0365004e009809d0092010c02284a106aa132a009c0a50e66004c04e81b28027005c4488047002a004c0aa8575002e027443a8031110a016c00a801915de21c424f83f306ea0e6c0854047802e016c02c805d00be011c2a48892808f005c43a801703ce21e401888850a5e09fc444947110b61c443ff948d10fe005c01888850092011c29490570c3621c42e4862b08d509fe0f3801710f200c444280470a52415c22985bf10e22ed443f41e78fba1fbc00b805b00b2017402f88891126079c43783b50795079e36180170eaa21ac2ed83eb10d9027604e812f8e86029600b889080ab005c0188884802f0154097805b00b2005c0dd80a5002a004c0f387e106a2042c392833283cf01540978017014a470c0f0c737000104be00b81b3002e) (ReplayFast.packedGroup 6 0x8cc3d3846104b109ae16c83af06d509060fc855f0aba2e92084c1091cee35e40d08f42847b1b2c29e85908457164c29241118222273210ec3b1073215120d5c1750355083e1a982dd0dbe0eec9fd420d96d6005a0c6c18d1c0107de74c8f43031a3fb2050c0a10ac6156c6e841e585b21ab434c419d94d2384a04dc09b033a15e46b741d58cd6435a0c1cd1909be3bc40c18da6838f2e3c0e38b8d0ce23fbc0c58e9e838f3a340c58fc2833f07dc77893cb1e8506160c781851ab905fe62e817f034e064c6bb417f9b46063c79e410996ea062410e410185863202052d367240d02866e685591b910076906801d0e321cf405080a5000204040cf84f1021203c447f410987460422080c01d038e040429d80a10e7a000438c86b905aa1d0437081d48203028439e80a500020e8c080810989e2440c1ef808525b6395a080c0a10e7a000429340a581421cf400094b881430e84903810907d60d4c137801d0e321cf45268ca30fa60b8c908833907aa029493e810103c900763a181c70e8208349068733003a2b341c7824d02fe14b42a7845d01424e14913939125f2083c3b59002841f1ccc39e83cd040a037c4e540a1841a4834399801d159a0e3c0bf80950a5a34241ef8ccd0362272a00ec20d049a05fc22e852d012a1294107801d0a9e12da00ecd1b1f5e489c0509391013e01ac03483d7003a079445283110fa5083e0e7817f094a083404a824d0a5a153c22e873d2a0a0004107922727224be461f83d6841f153c62c8d1a841b2934399820f074205fc106811112e21b04a5c84ab0a5e527c40a87ff102227ea107c17f041a12942a7873308ba483439e8001149a52e40cf84f10a4a02141ef92db19520fca106c733149a28620bfc7330e8608340bf8afb0c7a41641068af3241a1cf45378001132e06c452694b9033e1d04278927d160e03c408092db07be0f640f189091e4905fe906817f0e660834550417f8e661d04088820d160e083c5378997029e05fc52689f4841f083458381110e7a0e843a18af306a6231c1f589dd039e0d54249420d8c861cf43a1905906e105fe16c8d7f046a0e2c3e34111845608340bf873d041e11c41d08741138e1d0c1b689930a5a12941d28451048e04444c283bb071e17e44bb4111894a18ac1a983eb022226ac29988ef23ea1642115c73d041e531c238420d8e7a1ccc4e7817f841a1cf41078471298e1d0c3a08733048e0db40bf853b0a6a0fac598417f829a271c1b6822b15a22c2c252847710261e140bf83a5143905fe1c7817e8457271c1b6864f045614b41d28a9d13e60e3c4e08695127108ae4e3836d036208ac54e83af06a2215c5a48a5f149a27ca115c64f094a23bc91883af07d62aba112cf091e0219c4773420f8e861cf41778001072e1d0c39e874106da1ccc10781b1044a0bbc00089c706da440ca5c852504562a72112c73d0e860db43a08733041a083c0d8814d05de00044e3838d05b2089449c910329721494585822b87be32a429684a51ef908961b6853b0a722c92107c36d139e26d4177800122060db44e3899f094200044c984b7168508363a18733033d0826104828d14c108266d68d3b05ee364a0fac02f117d07c66f081891a71035e8bc80d706fa02da0edcd751b360a246d14143828602920dbc4890d9e02920cfc58d0a4d04960608217024906663378d0a824b0a348c9410f833206940d3819f1a7903d680e81a31b7503162b9913c80b349441524039958e00e40b68d871e5a0a2c79d40399c4e38741458d38806f175c0878c30804f4f4c55b8d27031a076a00cd08f232203d41c0401385a61d1c1f383dd0e961ce4346815b002602945f3941d036d004e3a3874b00260f9c0ad82cf07ba00fc1e981f1044e4d9c03f80f327124dfc971801880270f9c3a3874b02b60b3c1ee803f0d1a1d0434287390d1219fc1e983e305920b4416984b5024a050c264844306ea11242418027082a03cc849837b018a14949c4804700b20d64971929f05c600e4009834b0e3e2e5c1039539006e174c2b383ad1479004e2418553091e156c0098f2d1b0e1fcc1478a3683e314442868026802b00547b28a891ed107564e582270a6626a20e4c0f316fe20c20e2cff91d4a06846d941bf993e340c2708d06837352fc75541b398ee32840c48cc282ef1bd431f82cc82b30564406416589464d72008c0110551056622b81b30a3e4612097c23d0482012419f408d824e02340a4412989ea3892093cb5d0dad0496342842e822b0c0c11240c58d7a0312021c69f086d006600c804282270ef418b40e18ae60382055c2e9289d01d603a80aa82171b6c71740ed8fa20bc2065d2e3276e082a062c407025e1692053c9230a55025e1d783b107b5022e1968c9681130bcc471407b8d3616b202bc20f03a9013e27b850502ee344c63b81a3194101360d281a71a8900de25e838f157d008e01b8587009a15a41fe8e6d196e3b54224802305de0c441858edd1de6013c0448cab04a2015c78282a122863c4410980c5024a00f4014935d08723c5403d840081130a6c7a6407b84260314092803d005209449ae8057085a10ec7828f0d1e2e0a842758422809f01342b4844900460c2c77983111dba0bbc65b83fd1dc201ec78a8401037e39b41098ed5018a049401e80891e22013c21684331e1a3c2c27591a48113)))) (q (q (q (ReplayFast.packedGroup 6 0xd0436081650a32127c8708ce710b60c7c3ff86d103d212e20b2c49f08aa04442d489dd063d03b61a083a10d9600741fc84010732194407682ef042204445b0885b10b21ffc3f4821b22a6059c31485dd02c9086e108811107420e641a0801d16c2216c42c87e90ffe03b417782870d960fe420086510b9e210c0b3862902cb442c35594af0a06140410d816484231d2414340ed850e0d0400e83990e920b3422e83a10d961c3420081110d5a2d8442d8859228a1ffc3f482e102ce18a42ee8295221603b4a5782830b2a10d428184c30946084454142e1859a1ab48d642878a9a0e8411383990a621284328866f220612dc62d8c5706820afca70862b08aa339c42d8801063e1fd43ff83c1050e125c3398397081a2a4215bc14d1675020e5008cf9010503d607a8eac856b0f0c8674273805a09ca12cc2dd0daa0d6c4b98115822a0cfa02fc017020e017a066c285274e203c8c6922515a9015e18b811104b24aec02b84a9077a11c4867836d03620d841b8838d1275015e12c83172576044402b866f078204441c592bb056e0ad432983db07ae0c4c1b08237029e122c23892b906a61fc41c781cf07060fac1b585412a160b8442d8691228a165433885df086e05d40668ff30ae23fc2245c38d001a1a5c1b5845322650e2e95d862906260d841c7814f257211c41c585da886f0e2c245837087171a541c582e087070e2c83742598706087612c8313062e0964126866f043a081c21b84ab0f4a51ec1be83c102221e54958836a886f08741b0431d8cde0f0210ec2590cde0f0418b824708e20e4408883b1076a08741b582b30a8e0c741c5c54306e10c767ed83dd1ff50876088821d06e1096618b86db077a09341598259063a0ccc103431d88e20e2c18e4259877a433c12c89dd000242ea12cc28104b20acc1de831da19e0d84000811108fe44041ef83dd231a05fa12cc653056619bc387828108e20c742c1811107564a9c3e587ff04b222b421b837c895708dc1d6865d0e39129e36d8ac0870b1af4257406782220c2410a83a1063e0e6403393eb02ce452c15f4185870a06147628385030a066c6bb447b88f646341c3449b8a8e00020f4c5cf2185008e011810d09d906de35186f3036d068e0d181e888f709148dd422582ba05d4041419787fa2e92086c3fd0219061e5ef84d70ce2061c1128d71032e2e62112c1a1033639c20c3c4d717be19c423d82248303061c0c08efc803b00745884263803a098a0eec01d03b9123e00e8554891300742634477803a30da103c01d040d119600e89e084b7007412d4461803a2eda0ecc01d03b1116600e8a7688a300746e7444d803a2b4a21dc01d144110de00e8d9688670074674442f803a31e2216c01d23b5085600e8214885300745c14423803a28ea20cc01d27e9105600e94c4880f00748ea4401803a223a1fcc01d11150f6e00e895687af00744ad43c1803a1d321d3c01d12c90e9600e89608747007452943a1803a26b21ccc01d13410e5e00e8978871f00745a94383803a286a1bec01d16110dc600e8b2286d700745974361803a2b3a1acc01d167d0d5600e8a8a86a3007453e434b803a2d1a1a0c01d13a10cf600e8ab8864b00744c3431f803a271218ec01d16b50c5e00e8a58862700745b2430b803a292a184c01d13910c1600e8a428607007452e42f3803a2cb2178c01d16a10bb600e8b1e85d3007452a42e3803a2c3216dc01d16c50b4e00e8aca85a300745ab42cf803a0e9a166c01d12fd0b2600e8ad88587007458242bf803a265215ec01d14d90a8e00e8a9e84cf007458041cd803a25ba0bcc01d142d059e00e89be82872ee41b086d6823b3a8c7fb81a11b61029e08e852b039a029a09fc01d0706278416084dc827b00742ff91da822b0c949b3920480f704fc0a140339d5a3abc08a807b22064e54650817902fa00ca08ac4e71d5a05cc73d410b8a4a164c8c6407b821e398c9288167194100ce75080f3238e0e4c9bf40058e760ef436d90bb000a44ec39b8739057a037c055810b26ce484420b807100de04840578a23084a180c09e86671816099c4f8848d00f6093445082a3022a0c8c061817f2326431c019815682170ef485d86db01be02ac08582bf05ca2a1488042bf803a0ef406f913b0c3a184445082a3074e0f741ec827d0cce0ce2085d19102150af6407918d00fd0a8e06f88a1028d04f61de90bb0e6e1b6c39c80f900e202bc09e8603215500168ec83e5000a138a150c01d0c9e0a8c5228979144a1b2ca70800d10b20f6c3f482a1086247ac52c42a3803a193c5228979144a292c2a0800d07b64aec3a482a113b229641c886ad0f4620ec52785d50626294a150c01d05ca0a841d98a588543007412389790a8251c442d8859228a1c443ff801d25762764316864f04361fa436588bb116e1c3451286ad069235fc527831314a61754a02864d09b652bc37482db1ec10a7e72d816719390a6e05183090935094e6c3810d1ada0ff46e040e984a605bc0744043a4a202dc8c691bb089213b40348043070d0a66011810c84ab0b941e0833c84a734ac0ae8d2884a3379c0b781731925093e128825319da093c66b425384aa094c7c942519f4a3f2c1288cfe851f0c7c9d4401d8e860072145c20522050a269368d7c84d3242458d404988b61164024826884f71b5c1e6916484b3) (ReplayFast.packedGroup 6 0x42ec30e8737094e4aec172837f070e11ec71b83d901ee447424692ed097e4844a08807100d202bc30182ff002a089c4ed89fd13ee055c29f8208802b005414680a1064e360a0bbc0ed0e7605dc0d1c737040903b607692e305d61b6c54240ed8db60c5439b828501da42ec110892682ff0ccc0004115850a004408a817f0e56068c2b5918d03d5068e395873b033b0f7c1f291d90195009601291c682ff045439d817f07be47641dc83e5019505fe08a8011050a2e7c8c68ae0822b0044142811502f20f0c172847b02fd05e639b80ed8e521cec076417787d241842a58416822b0ff439d83df0e6e0f9411480012201044e1288de4819b06940d140b7878a0752053c6b308f901560da811e804b1b6c199400da23a02d40e5801f0776080c21040058612001400683590e760b6c2a182ec801b0014184853905d9001600283eb004a0bb42a38309001a0ba41ac8005014e097c000400d800a0fac1aa82ed001a0b6c184805525764e7c169842d0dca0b4202ac025000a0fac2a38001001a0b6c176865b0612097c0bc805506a9029e169842d12610096176800d05b60c2401282e9014e0b4c83b81530a29029e18482ed004a0ba4054800507d60d5400682db05b2029c0a782370762230c0d686c30a25029e00283eb06aa0c24176802505d202a41ac80a70a5605340d88362814f185430d84571952117c2288dcc804b00141f58355001a0b6c1768309004a14ac894845705a60b0c1d7836902f214ac37083bb273e029c4d34025800a0fac1aa800d05b60bb432d8309004a05e41158055890a0b4a012d2bb0612003416d82d3075e053400283eb06aa4e7c16888c110ae2d24216826a801b001439d83590db2152c8e482e906120ef459d82ed231a02a46de83ab05a644041ef8414800b0034174800505b6197417983090a821b2c1d8872310b61eb401281ed016e0b4c95d81790466015414b40b7801a0ba400282db05e60c242a086cb004a07b441f805581520bb2002c6db06120f841de90cf06b206c439b800d06aa00040024025804a0b6c1de81130db60034174805506860cec3f5880f07b20f8c1c0842d0339015617282d30d3e0ef4867835905e60bb439b8489001a0ba418480cd01520eac05e82ad29f605dc05b8d7d174225d2012c2f315920bcc3658719001a0ba408a85af03f60d54184870724120ec4169885b2576206401291450f4e05e44e3869b288a0bc41e0800d05d2083c95d8179046620641da805506720d5c84783e5047a18fc9c88126847b101c0bc9397039e294442182c280ab4d9c908806f00d20152107c81905ca4aec1da94fd21c6185c30e939b00d60d5c60082bb06724d9c4a183e7150d07ee08a800d05d2197417986cb0612091c90482d310b6215c4e08711169205e411e92b904b20bc414189c6822b0b4436f82f30d96003417483092412215c5a4802505a607ec16e835328ce08f408a41fb85a21b7c01282d3001a0ba417986cb0e0e0d52012c3b505ca1fac19d83d9209d00361798309041e0d5413482db0a821b2c01282d3075e0034168939f02f246c4a37400d86120d5432a800c804b0bcc10782af257644a40a8815308620a3c14a81fb03fa009400b4295a76e0f741dd912905e6083c157815305a20a949d58059288e01b403482ed084a424c20980e6851f05e41aa82f105a2271ca22881b0fca0a0e94b82ec84d3083c1dd83c704b71cdc8678000841f0eec10782db100e0f1c39b90cf040a029211ec39f0479083e176820f04b60bcc184854105a21b3412382d3075e1c8c42b8b4910b61c441dd8825108a07b44b9843b257208f65aa8178836f1c940db83c0843708f410d8db5031e3fea11ecf511af6069c7ad408b81ee022a10dc19328c908466d58e9b03123d1a0f4cf1d1b1a062474540eb9e8606f478f88fb042603aa0c0d251030212c4623838924a2112404380f302aa4edc8c641d9863215420bbc6db051d05965629215138d02f62bd86790a1202f207fc269120d02f62bd86790d661b5416a4095941e414a033c0c324d202f2032c341002300443ff80950612019c0328167073212e40bb82be80cf0254184873b044e0e64250806502ce1cdc1de80110ffe1fd407f83970ca6173c10a94252176103429784970c0e134424792b90001019639b81110e76089c00887ff012a0c249fb83988023004439d822680230254184801109420e62008c0110f9601941928067074214c41cc406781fe0e5c1f582cd071a51341de82b680cb004429788490db60ccc1669103057e025418480ff072e194c1dc873721760444033821507320c7c35686c5275a12e2008c54f01fe0e5c04a830900ca0c9436d8333059a0e6400882bf03b21ea495d81cc80230ccc88180110001019607f8397046e1c3c2a78815012a0c24032856509fa1cdc08894930742152ca019103081a0afc1cc84b718ae183a032c7370222212404a83090a5a0afca2583a100ca452c0b340ff8e7619ac39b80ed8a0e44ea04ac66f0831018e1cc82870a9e10041fc83410742007436580ed057e18ac22a849f02ca0b3410881110d5a2d842d4823d10b6216418f87ed0fea1ffc3f480630972204420785cf02ce025427e86ed0e1615b48d740958d7a1ee4356849f0c56133c26983f701fe11b4237817d012a073494481cf05fa1b7c16b835e82cb)) (q (ReplayFast.packedGroup 6 0x1b8402485cf055a419c1ef83d9150a056c19d911d03da4bb403182331e4a2df410480a324ea0a4c49f816b18e5012600581cd000a0c9442d914500221abc024405380a202d4029805100b200d41cb800b039a004c0028325076a0bbc17280110dc2000403184cb20f20bbc57c93af03b64bb435883d90411018e11382e100c9014e00581cd07220014192805900ca0ed417782e500221b840298227000241dc26593af05c23fec1ef80d480a7014405a4035800a0c9417290c9039a001419282af063e014442d8711228a01640888065048e0a5400982cd006a51140f68167107203e42e780d705650146002832510b64514008805902224aec12381cd059a35fc024d4df02cd002e028800590ae2d24032800500220fac16682d919660e5c02c8111003a0eec35688590fd2216c38886e1071a0dbc1188235039a4e7c160831f0016279411e80008017083c0bb8283022a0aec05592510fae01243f382d0800b216c00e80590222019438680050b9e018c1cc800b0bba08540b385f122a60e5c15f82371b85002e1cc80650e1a016408886c310b2018c00285cf01a2079407782d9029a216c3fa8857003a004437084d908020fe482b846b057e089c29b916f259201f420683ef00a6131418f800b0ba616c411c81670386073c16b40d181a20042031c01100c603461f582cc80c7019400285cf0b060c7c2f8839700b2362c0884005802205343708059000a16040b386bd00c6126c13f406387d60042002c14d10b61c440328005063e20e40f68063072e216c3ff801d20ae0afc1cc84b927c607341dd822080c7019442d8711000a0c7c4118839029a1fd442c801d0022136402c81110d861c3420083f903de0e64208905707d611ac15f82cd044e115424e81e50a6e1264077807d29450016031823700ca0eb40a6885b003a00441cc80d120ae11ac15f822708aa18bc29b94a102ce189c3fa87ad045205fc2069197000903460a6885b0ffe12e482b82be80c700441cb8399208e10340a6885b0fea0074032905708d60afca558226803b019432d839880230074008806280a34aec192401d87420164088822709fe0e6400e814d00ca415c3e182be803b007419280d110ae2d2442c83a100ca016408886c30e1a014435682d9071a176c1cd836f072e0ea43058235039a4e7c18f84db0b9e085415d824a80a3034442d871107420b344ee831f03ba034400e89dd063e0b74360832510b61e9c02c81110b9e08542e9816723d201440e68477039e08d45288158803b034400e831f05ca216c38887f50742016408880f103ba174c0b380b5044e0e642fe815982b20afa0eec8450731074e12382cc81e30c7c3888059022252341cc401d80ca007412383b501a2016408883a110b20b3435687e9002203c41a2869d044e018e03180b481e3016408883a110b20b343568065055e0e5c32e86df05ca1fa4361833b0402079c37686eb0a064aec16680650cba216c3d3805902221c3420081cd03ba074c0b385e301e1074e0e682cd0dbe074a0f3c2cd00ca0abc1cb865d0dbe216c3d3805902221c34200834706924aec0e681dd01e2059c0e9c40905b651f415f40f18466216c3d3914510ae160431881d305621abc2cb904d04ae17841f68a8281a301941d090e10731016614886d507c20b341c6805901a20e5a02cc35b0776016418f80f1040501661dd86b306b60164078833903da0ba40f3850f017a0fa2078c3fd015a0eda02cc3bb0daa0aa417383e10d660a441b283dd059e08ec07883fd066202b426a8059054e384486240f18e920eec359817906b6004419c81ed05d203c414342e98e92089c03281790c9e1b5486285b70b9e0e842da90e729c1034614882d90e92089c03280d105c314dc1cc42918daa0c9417282a8802b19bc00a41b78cde06da0b2c66f02c90016148800485b70e1400242d7a0c6001216ac66f0b31092e1258004827b19bc09e42d38806001206bc0d700090b46a2f8004858719bc220423f847e0012009c01300090aee239800481c319bc07041058cde041215bc66f1015056e0ad8004856b19bc62742b3955a0012029c05300090ab668f8004852f19bc6544295a2ea0012147c66f0d250a0e413800484d719bc21740738cde01ca10ac66f042909a633794fa84bf19bc21142598cde4e6212ac66f12c500d601a800480b7016c00242518cde16aa028c051000908f633784c0845351e40024221a922001210ec66f20a1083e1bb800483f7497400241d58cde2fba0e2c735000906d64148004835b19bc844418b8cde180a0bfc5e7000905e63a3800482ef199400241578cc6001208ac63b000903e631a800481db19bc33640e38e72001205bc66f0c0902d63a5800481571a3c00240a18e7200561dc8179002a1cdc85d85fb29be02841dc817921761b6c00a80b50e6e0b9488080ab28220f64542860300e203e2050c17908fd005605a8015000a1cdc1dc82b50db605fc05083df072a0c2c05b821d13ad02de85d871900ca0c141d181b10a7217547c640b5a76e19ac1dc83dd07b202dc894897b0db64b340a880b500d2047c12a40af9ff23a940e2818b0df23d6200ac01507ba02860bc9100804b26f40714015802a0f7c050906107ca1cdc39d802504520002050c01507be440200ac3c3000a0454159873b050a1b6c07681770e5a) (ReplayFast.packedGroup 6 0xc5bd86711631007600490a5000e228407d925106022dfc291852f27de001421580010a9e02d489985710ada4db44f5814b003a000c66c93b905f600d40b78d30806b3d5c7a9804b1cf100762e7800724a22dfc004814d000a113422c816510b621743ff878909720124323809909020c3c6978461007202a40d5400f8012001c002801d16fe0c04928800f1861007600e8009088e001a00ec3d30012007436b402f938609e44d79318803b0024003927d000a44748498c3100de1194a2481c8801f009c0bd85d6801b00146578c3080130f3400680350012001c0308004801b00bc1ee8035003a0024167824d0712001c9f780050a5e000403381490dc60f3400691650082044c1ec80231b3204ac0d882170646019437b842b001e021c010834f051a1ed2032c671087a0fcc934802100760492020c00526e21bcc0a2872f0dfa0cba017c035001201042b88005061a0f340174041800e4fbc1678009003a00d402080050ada018e1e68061a2ca395c01781a50326279c02cc72115ad010612680050afe38846cc827b02260fcc1ee83cd0e92148c2a3812b087205245f186710dee4db4073804100b248440a2918d22ba0944147866917ca26ba02cc07100d223448ae8b95024a008201ac01d00120b3c00393ef000a447484992db01e60394038806f0e5e0554047803500b2151c20f80610e920f741e6856b03f219c401282b7031626bc32086bd0b7a16e413e85cd099d018602c8571006901660039093003a0664003803500021acc96d8c4b07ba03cc0aa808f212601c40728009059e4fbc5f1840b0c8209f49b290c4806b2ca4003401d800e05e405a800116520f341ec8007003a1cbc01a8007003a1cbc0bc80b50002038c1e68013059e04540048c7b02ee088415d81fb0b3e395c19786e101fd00d604380b300d6022a00ec03502f202d400083cd00120b3c00281b5003a009c0d8816b067a0c2c1d581b2806b05e405a8001079a00240038005223a279c017c3cb22c9007e07b937e803b00740058b72803b0a2406a400da19e068a004c007059e536c138925106022dfc126800507b20f34091856b0212085c5d28469175600346b982f707f600243df400d800a001c5bf830124a20f34167824d04e20f640848ba508d22eac5088b3329b615ac10b8123018200340de88fb26b900360608217000a06841468e7305721f043d9400b819a064c0d38d3e800f149c006801f059e099413b800b17d2001a005c00d24a2007400f82cf049a09b4138800b000a00d40648185223a0d9c1ec856d030604ac67a805901d2063c508802e80b300146a08252806b0f3400f401d801a007c005801d223a001492881d6803b14bc00f820502f200740058005003e0f340069251006a05e439b80230362086406480ad19ea0f640c18079059e09b40c28271142209344f5905700b200ec01780eb1d9501660d88d831aae12940a782a2805f00ec0cd812508723b42011c005067a0d441ce834a801b002c276911d001600d4002800d03ae020a006c527003e008c1028737079a0f741ec800b09da15341ae80a700e201a4006402387ba0b3c5ff800b09da44740028023079a00c414f803d0ada06a42b88a9708720f7465580b50ce20f6465f821700c2030c167824d04c2072c142882f0a52464c058861b005e00a49d08cc50a923342018c17302ba113a00fc00b000a00d4018911d003e020a018c00b1771007e92884488017149c2ba91d9221200040bc800b01c2031443385170a11002e01a800107be0f94005817900b21cdc1ea86e307ce0014018801f223a118c21f86f1030d00c601a800107be0f94005817900b21cdc1ea86e3221247641f3800501b2494401885c70242382460e8c1900fa077c6a58439012e0e948c0401f800a34140af8ceb1a9e05846b58439026a025c1d3918080170f7c884800b056a0f5401a80010016016437183e707ca001400f80d308c606ec2e38121060e49440af8d4f087237fc01e8161230233aa00fc0350002002c02c86e307ce0f9400282a525e2018c0dd8bdb0b8e04847048c1d1832061c6a580cf0872019400f9495294a01f410b9125187634b203ece971dde06546d2401f8b8e06ec1f38737221249dc8db801f1b221534210851680cb10e414284dd1a9e05849768217088a019476d406387ce0a941f280350002002c02c82850dc601a405d80d909ba4bb403186f10df610fc682815f19d6353c0b08edb08720bec09682df1c121114032d1930f8a146c9234063806a00140c3911d02c501661f38005017a15bc27480d307aa1c140c340358a4e00d4029c179016a056a01ac03508b20f540028051085214e482b80490c5614b41c4949f102a1fb43fa907d0b0a024c09f846080a315d429340358a4e00d439d81e0806b0e24224852708ca0e24002925108b201440548461058200d42a383cf17724474086822502d215c47688c0909224db414d403580a2113432785270a5e001421481b1006a04f40b4819b24610146928800504a605d40b48d5680930a8c1c682bc806b00140d8854f027a3b4400ec2970a5100461df845901521182005c179000100160088005047a02d4002c06500b2044400282270eea0e62002c005064a074c02880b500a6014402c8035072e002c0e68013000a0c941da82ef05ca216c3d6801d0022))) (q (q (ReplayFast.packedGroup 6 0xd401083a900720c8400c804780260fa2021c3a9007600d400385ef008901061238007000100fe01d90610042463201dc035000e00841d48393000a00ec2188205007e002c60b919900d2424c023403f8042001c01a803b0862028418e92bb007e081400283fd231a0f2a01fc2d3272100ee0038393002210c4000403587be419c124860920c20b941d492e307ca001c010824723b2032c04581392422005c25d945110e647fc0009388800f001c013402da5fe0fa200cc41700764842003c2470e924aec2b68571016a15d42a780210752151c462802d000e447420b803f07d1001e1d480070032424c03780ca800f00141d486d7182e001c01a8ba4805b4aec4628247000a00841d483dd07b2016402e92e7008600b460b82ff0ad60944020802480bb4474908852300e201bc03482ff090e310431f80b680b3091c95d802101424e44021911d242201a48cc808d05420c0a021c247000a00841d492e7005a010c0a2402d800a0ea4849807100de01a40c59199038e00940168c8e809b0ff410592cf019100ee12a83e880430b941d991e7004200041154021816a0ea49db8027048a15d4894857108d61d240a88153055e0b9495d800523ce0f74026803b223a48442798020809b009c2b8800507ba0f64542803b06720cb497881f90ad64bb412c8671020a0092025d09300d24572023ce570326069402c403ba2ba01b403580692126011c0c5803b00e5011e92881f31881011600583fd028d010e9128042807707fc02e4021a3ce000414283a900420fcc36b81450ada0f641ee803b031e484409590d7054a052419181fd00e204dc3ed86f680730ed404a402da45620249524027805a009c23580bd00061b04277402d85ca0ed401383df2231009e23580270022463401693b7195d00b6013801124a20014016872f01e6018a016c0110216009e002802d00160be40138373008a440c00e8084804f00b40139103010a00da013c02d25760be401b803916fe009a022c2f924fa2fdc0798046805b00449b5857f016a0044908806900e2440c8bf401585020052005c00b00590046295804b000a011400882f9079a0602025c45b288e011400283d500950116022907700050116022811907fa03f422d861b0c46517400286c1058e0cd406d8337274202e41ef80de808b0ff422d945d002e41dc00183eb023e4ea4038813b08b61b04022831b1146135200ac0150005002e005804c80af323c0dc404d819a351c0c88e7a8097043c04d402d805a17a2024c005035e494465f404180ae19c410886e71bd900e61bc85d6806717a40668032805f07e42b58671004900761cf801c805b1e3c5b94023a5360eec16e847504dd00761ca8002802301fc0024009a9f2001e5ec80408007000c1ea800307be000c00391c7001215d400083b703a202f2004c00307ce001c00884650012007417a92d6803b004422c8011000a007429c85430852433c226401d8022000c00391c7000a0074282817b01e900760088003000e471c00e8de302f63b0200ec005034234ec0bd8dd28023000c00380050df20024007c4f7009a3a9c0d08db48013007c0034003800600240038005001e00bc2328011219e10a40d880390582474c23094c308b1004600380090006003c017846500220fa484785250252185430d87df04c5004600380090006003c017844d08ca001416091d30095003e0018039000e00241f1800f0dae00fc45082cb0582022a007c01100720f8c001825b000e148c297800f00124fbc93e8005223a424c96d80f316fe01c4090872f02aa065ca7c81411c1201dc647801d023a090405f84390046151c20f8049050a0b049a681e9005a084c3ad8d9d0ed206fc0b980751af5012612a809717c604c41d58302802300e400385230006002400284650582474c0248b7f032e526c0ba817d04c6004463740498dae04a420e872904c500e60038003001200141f4908f1c420c049288ba5009200d60ba817b1755003e01c8007006a05dc8c6800f00060024002802f089a012e22c879f08c100d601c80348093001436b812906024944057846900834b4473c4035801e000c0048007000a00bc232844d022a004c1bd81c922b202d421481b10a763da428e925116e500be002821b0e5e279c92880f30459003e00190cf038a055c000904280070024003927d07a6003c297852300061b5c048911d21264b6c072872b007200741ba8671088600bc004809106ea19c4221800701e60554397909300de01c496d911d24fa001423281e327721c5c011874903160adc65e86bd099e097c1ff8669006a05cc64f818918e900d66608d7b18be119c464401d80d215c40d6807b036e13e2001c007001e148c1e9800924fa00144508b7f0602494400e872b007200d413a84051be2000a01ac007114203ec928830101022dfc291800924fa001401a8003085616843f38bbb028616e412840358ae20374000854d058609a43e7401d800e228407d9251060202045bf800f07a600240028039003a4ebc3f0809f000601b4035842b016e062c000863f0966167414e401d801e00e439583d107a60ea400490a5003a00d201cc179016a000201ac00f07a2001c45080fb24a20c045bf83d300124fbc00280030ae203740808001035a47fc36a8521025d000e5a6800317222ea40b681f08007) (ReplayFast.packedGroup 5 0x506c061848305aa31045c7884b06224d9c02b8d17004a09cc1a6400ba152000c177800516fe49d41808bab00ae27ac68b8109002a15aa003c0270026001c36d86d50639001e002800107be038c0bc8005004e001c0d8800307d603fc2928f8908ae002a009c0050002003e1f08002801b000c1f5854c8017000c003852d05c60fac4ee802d04ce124c299912f10b61c441be84ff0a4a114c82282c92556211432b83c90ac2173c05e8b1c800f00140038029063a056c00f8010800f00a40018007001600449f783d5063a0f4400983cd003200345bf810700b610ca005c0290059001e01480070016003c1f281030005003e008939500224fbc93e83e700060c741ef83e500be006c043805b0866003a005c029000e00b4008800b0e5e4e140798060805b0c740ad402b952e07e4928872f01e60fca014c2810005001e003800307d6070200bc0170005008616080ed04b9006600281d90102021c0b840178002001200ac217005622fa003c01501c500061728247002e004400383b30001001e00b90e3049241841da800700a20f6489494fd009a0d9a00bc017076a00640ce8017022e0064050831d002e045c123801900020ed40059251000e139c95d801300420ce4976804b03ee00a409180d5048606340638217037a39ec47d803d26b9008600b8117048e006400083b500164944003908f07b2235a00cc247076a00641f2908f000e0f640944019802e045c12383b52576001c9738339003202d401080350066088c0164035a4a2012c0934033806615ac01285710ce207e2016c25103160bfc0389093024d00861da833907ba087c0654019848e471c95d832b002e0ed4003801925ae0f7c9db401987be15d40274017802e0f7c95d8247076a0b9400b813908621dc41f284bb25da471c19583e7000e0284127808913c611ac00089db0a7623ca00bc0172576006417f806908d6484200cc3fd076a001c8b2401788620ed495d800707fa04a4093828b2721001e1d48021006a4aec172803b25c64184833860904920014003811710321b541ad80f7003200b408d805523fd001e1d48035000e091c01f80170002002a00bc03b20ce0924311906107524b8c17292bb006a008407b80190dc2005c106804107c600b200bc3a900764b8c833824920c203dc00b83f1007101061d48021006a4aec01d906100324b8c07b9067049218241f4832910fa0d5c020803f000e02841358017048e188c1fa841b013a010c06e804480870ab411f86008033006420b8046807300ec833803f00820ea43048035000e02840218039063a004c15683e9045e1674225832908f100e601d90612576)) (q (ReplayFast.packedGroup 3 0x75410b843903ea266a000c007000a00040019207092a002c002831d02b600445bf80f30e5e0ff401b400b8daa003a003c00700a6001c00e83df079a0f641ee80050002002c00182dd150a004c1d982048027000c360856d0a8e4d9c269400b8daa1b8436f82050ae215b400186c105de00141e784270016021406184d306224d9c01581330026212c56a819f03d60a6421c82170062301c139935c8027030c00182ef067200ac0998057021215ac57f8439042e19c49ae8025058a088c10e400b800a415c005801316fe49d418084691749004e002941b09060b54620884b26ce00ba005c3cf084e000c17780050016) (q (ReplayFast.packedGroup 2 0x91c00384950019000e00b80010aea009a000c001004e000439d8247000a001c1a98749016a09bc90386c105de151c2b8856d014a000c5bf80f30e5e148c4ee800b0eca110c1e9802100ae042400486e7040d002e0ea84ce80070014224829924a2012411280c913fe020c59983d3248205a460489551da6) (ReplayFast.packedGroup 1 0x5c003920706a627741fe80010daa008a000c003002e0004003920707fa118c24a8247000a004493e80e507ce0d4c1ea831d05060aaa002c003002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28695 : (runProg 6 (evenMask 217) (s28695,get4 s28695 0) p28695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6663 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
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
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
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
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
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
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h14 h62 h64 h78 h79 h91 h96 h103 h106 h109 h110 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s28695 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3706,Z7754,(R u1 Z4 1)⟩,⟨(R u91 Z958 91),Z5172,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u106 Z1743 106),Z6354,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2716,Z7073,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z206 65),(R Z4105 u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1127,Z5404,Z1127,Z1127⟩,⟨(R Z1971 u110 110),Z6733,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u128 Z2896 128),Z7196,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4528 u103 103),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1317,(R Z5700 u62 62),Z1317,Z1317⟩,⟨Z2250,Z6840,Z2250,Z2250⟩,⟨Z3093,Z7364,Z3093,Z3093⟩⟩,⟨⟨Z706,(R Z4974 u79 79),Z706,Z706⟩,⟨(R Z1496 u125 125),Z6006,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6939,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3428,Z7477,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,(R Z7799 u110 110),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),Z5202,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1814 u103 103),Z6470,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2748 117),Z7108,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z280 u78 78),Z4174,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1172,Z5531,Z1172,Z1172⟩,⟨Z2038,Z6755,Z2038,Z2038⟩,⟨(R u121 Z2936 121),Z7248,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z546,Z4620,Z546,Z546⟩,⟨(R u91 Z1370 91),(R Z5749 u103 103),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2293,(R Z6874 u110 110),Z2293,Z2293⟩,⟨(R Z3235 u64 64),Z7404,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z722,(R (R (R Z5010 u62 62) u79 79) u103 103),Z722,Z722⟩,⟨(R u96 Z1539 96),Z6077,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2602,Z6976,Z2602,Z2602⟩,⟨Z3505,(R Z7518 u110 110),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3858,(R Z7844 u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5261 u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1851 68),Z6606,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2786 117),Z7135,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4272 u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1210 96),Z5577,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2082,Z6783,Z2082,Z2082⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7287 u110 110),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4676,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1392 91),Z5849,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2420,Z6905,Z2420,Z2420⟩,⟨(R u128 (R u96 Z3305 96) 128),Z7434,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5047 u79 79),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u91 Z1590 91),Z6162,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2648,Z7010,Z2648,Z2648⟩,⟨Z3583,Z7633,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3930 u103 103),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1107,(R Z5338 u62 62),Z1107,Z1107⟩,⟨Z1928,Z6678,Z1928,Z1928⟩,⟨(R u117 Z2833 117),Z7178,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4488,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1270 121),Z5675,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,Z6803,Z2198,Z2198⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7328 u110 110),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4729 u62 62),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u96 Z1438 96),Z5870,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2469,Z6922,Z2469,Z2469⟩,⟨Z3359,Z7454,Z3359,Z3359⟩⟩,⟨⟨Z908,(R Z5086 u62 62),Z908,Z908⟩,⟨(R u96 Z1649 96),(R Z6278 u110 110),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2680,(R Z7049 u110 110),Z2680,Z2680⟩,⟨Z3642,(R Z7678 u110 110),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3730,(R Z7764 u110 110),(R u1 Z15 1)⟩,⟨(R u4 Z973 4),Z5177,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z1755 106),(R Z6386 u110 110),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2725 53),(R Z7078 u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4112 u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1134,Z5412,Z1134,Z1134⟩,⟨(R Z1975 u110 110),Z6738,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u128 Z2903 128),Z7200,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4546 u62 62) u103 103),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1325,(R Z5705 u62 62),Z1325,Z1325⟩,⟨(R Z2268 u42 42),(R Z6844 u110 110),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u128 Z3097 128),Z7368,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z710,(R (R Z4991 u79 79) u103 103),Z710,Z710⟩,⟨Z1500,Z6022,Z1500,Z1500⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6943,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3465,(R Z7483 u110 110),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3801,Z7810,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5224 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1818,Z6486,Z1818,Z1818⟩,⟨(R u53 Z2754 53),Z7115,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z301,Z4208,Z301,Z301⟩,⟨Z1178,(R (R Z5540 u62 62) u103 103),Z1178,Z1178⟩,⟨Z2052,Z6764,Z2052,Z2052⟩,⟨Z2946,Z7259,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z555 4),Z4656,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1375 91),Z5801,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z6885,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,⟨(R u128 Z3245 128),Z7412,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z728,(R Z5025 u79 79),Z728,Z728⟩,⟨Z1553,Z6094,Z1553,Z1553⟩,⟨Z2609,Z6985,Z2609,Z2609⟩,⟨Z3533,(R Z7527 u110 110),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3862,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),Z5294,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1859 68),(R Z6638 u110 110),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2805,Z7143,Z2805,Z2805⟩⟩,⟨⟨(R u4 Z347 4),(R Z4306 u62 62),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1217 96),Z5581,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2177 106),Z6787,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3010 57),Z7297,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4694,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1410,Z5853,Z1410,Z1410⟩,⟨(R u109 Z2430 109),Z6909,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨(R u128 (R u96 Z3309 96) 128),Z7439,(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5052 u62 62) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1634 96),Z6206,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2662,Z7022,Z2662,Z2662⟩,⟨Z3591,Z7641,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4053 u79 79),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1114,Z5359,Z1114,Z1114⟩,⟨Z1941,Z6702,Z1941,Z1941⟩,⟨(R u117 Z2845 117),Z7182,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4498,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5679,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2222,(R Z6814 u110 110),Z2222,Z2222⟩,⟨(R Z3073 u64 64),(R Z7339 u110 110),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u14 Z662 14),(R Z4909 u79 79),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1469,Z5958,Z1469,Z1469⟩,⟨(R Z2479 u64 64),Z6926,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3385,Z7458,Z3385,Z3385⟩⟩,⟨⟨Z915,(R Z5113 u62 62),Z915,Z915⟩,⟨(R u96 Z1653 96),Z6302,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2694,Z7057,Z2694,Z2694⟩,⟨Z3651,Z7699,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,Z7782,(R u65 Z23 65)⟩,⟨(R u4 Z982 4),Z5182,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1777,Z6422,Z1777,Z1777⟩,⟨(R u117 Z2737 117),Z7084,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z225,(R (R Z4116 u62 62) u79 79),Z225,Z225⟩,⟨Z1151,(R Z5417 u62 62),Z1151,Z1151⟩,⟨Z1984,Z6742,Z1984,Z1984⟩,⟨(R u57 Z2918 57),Z7229,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z515,Z4596,Z515,Z515⟩,⟨Z1331,(R (R Z5723 u62 62) u103 103),Z1331,Z1331⟩,⟨(R u106 Z2272 106),(R Z6852 u110 110),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u128 Z3195 128),(R Z7384 u110 110),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z714,(R Z4998 u79 79),Z714,Z714⟩,⟨(R u14 Z1517 14),Z6042,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2576,Z6953,Z2576,Z2576⟩,⟨Z3475,Z7502,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3826,Z7825,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,Z5232,Z1023,Z1023⟩,⟨(R u4 Z1828 4),Z6522,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2760 53),Z7123,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z310,Z4228,Z310,Z310⟩,⟨Z1182,Z5566,Z1182,Z1182⟩,⟨Z2070,Z6770,Z2070,Z2070⟩,⟨(R u121 Z2974 121),Z7263,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4660,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1381 91),Z5815,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2406,Z6891,Z2406,Z2406⟩,⟨(R u128 Z3293 128),Z7423,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u14 Z762 14),(R Z5036 u79 79),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1573,Z6114,Z1573,Z1573⟩,⟨Z2623,Z6995,Z2623,Z2623⟩,⟨Z3546,(R Z7562 u110 110),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3875,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1088,Z5303,Z1088,Z1088⟩,⟨(R u68 Z1864 68),(R Z6657 u110 110),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2809 53),(R Z7159 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4412,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1226 96),Z5585,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R u106 (R Z2184 u105 105) 106) u110 110),Z6791,(R (R u106 (R Z2184 u105 105) 106) u110 110),(R (R u106 (R Z2184 u105 105) 106) u110 110)⟩,⟨(R u121 Z3027 121),Z7301,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4704 u62 62),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1420 u32 32),(R Z5858 u62 62),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2455,(R Z6913 u110 110),Z2455,Z2455⟩,⟨Z3331,Z7444,Z3331,Z3331⟩⟩,⟨⟨Z879,(R (R Z5056 u62 62) u79 79),Z879,Z879⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6222,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2667,Z7028,Z2667,Z2667⟩,⟨Z3613,Z7646,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4076 u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1119,(R Z5366 u103 103),Z1119,Z1119⟩,⟨Z1948,Z6718,Z1948,Z1948⟩,⟨Z2878,Z7186,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z415 65),Z4504,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1290,(R Z5691 u62 62),Z1290,Z1290⟩,⟨Z2233,Z6824,Z2233,Z2233⟩,⟨(R u128 Z3083 128),Z7344,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4920 u79 79),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1473,Z5974,Z1473,Z1473⟩,⟨(R u128 Z2488 128),Z6930,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3415,(R Z7464 u110 110),Z3415,Z3415⟩⟩,⟨⟨(R Z938 u27 27),Z5132,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u65 Z1689 65),Z6318,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2701,Z7062,Z2701,Z2701⟩,⟨Z3682,(R Z7719 u110 110),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R Z7787 u110 110),(R u65 Z27 65)⟩,⟨(R u4 Z989 4),Z5189,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1789,Z6450,Z1789,Z1789⟩,⟨(R u117 Z2742 117),Z7092,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z270,(R Z4148 u103 103),Z270,Z270⟩,⟨Z1160,Z5527,Z1160,Z1160⟩,⟨Z2001,Z6746,Z2001,Z2001⟩,⟨(R u57 Z2929 57),Z7239,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z522 91),Z4612,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1337,(R (R Z5736 u62 62) u103 103),Z1337,Z1337⟩,⟨(R u106 Z2280 106),(R Z6865 u110 110),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3211,Z7399,Z3211,Z3211⟩⟩,⟨⟨Z718,(R (R Z5003 u79 79) u103 103),Z718,Z718⟩,⟨Z1531,Z6058,Z1531,Z1531⟩,⟨Z2598,Z6965,Z2598,Z2598⟩,⟨Z3491,Z7509,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z7835,Z88⟩,⟨(R u53 Z1041 53),Z5249,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1836 4),(R Z6554 u110 110),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2782 117),Z7131,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4246 u62 62),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R Z1203 u32 32),(R Z5570 u62 62),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2078 u103 103),Z6777,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7275,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4668 u62 62),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1388 91),Z5842,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2410,(R Z6897 u110 110),Z2410,Z2410⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7429,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R Z783 u32 32),(R Z5041 u79 79),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u96 Z1583 96),Z6138,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2644,Z7004,Z2644,Z2644⟩,⟨Z3566,Z7576,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3883,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1100,(R Z5310 u62 62),Z1100,Z1100⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6662,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2819 53),(R Z7168 u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4472 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1242 57),(R (R Z5661 u62 62) u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,Z6798,Z2189,Z2189⟩,⟨(R u121 Z3037 121),Z7305,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4722 u62 62),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5865,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2461,Z6918,Z2461,Z2461⟩,⟨Z3352,(R Z7449 u110 110),Z3352,Z3352⟩⟩,⟨⟨Z894,(R Z5071 u62 62),Z894,Z894⟩,⟨(R u128 (R u96 Z1645 96) 128),Z6254,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2674,Z7042,Z2674,Z2674⟩,⟨Z3635,Z7650,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4088 u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1123,Z5399,Z1123,Z1123⟩,⟨Z1962,Z6725,Z1962,Z1962⟩,⟨(R Z2884 u64 64),Z7192,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4512,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1305,Z5695,Z1305,Z1305⟩,⟨(R Z2239 u105 105),Z6833,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3088,Z7357,Z3088,Z3088⟩⟩,⟨⟨(R u14 Z670 14),(R (R Z4935 u62 62) u79 79),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1481,Z5990,Z1481,Z1481⟩,⟨Z2498,Z6935,Z2498,Z2498⟩,⟨Z3422,Z7471,Z3422,Z3422⟩⟩,⟨⟨(R Z943 u27 27),(R (R Z5146 u62 62) u103 103),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1734 u42 42),(R Z6334 u110 110),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2707,Z7068,Z2707,Z2707⟩,⟨Z3690,(R Z7737 u110 110),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3725,(R Z7755 u110 110),(R u1 Z8 1)⟩,⟨(R u91 Z961 91),Z5174,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u106 Z1746 106),Z6358,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2717,Z7075,Z2717,Z2717⟩⟩,⟨⟨(R u65 Z207 65),(R Z4106 u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1128,Z5405,Z1128,Z1128⟩,⟨(R Z1972 u110 110),Z6734,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u128 Z2899 128),Z7197,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z469,(R Z4539 u103 103),Z469,Z469⟩,⟨Z1319,Z5702,Z1319,Z1319⟩,⟨Z2252,Z6841,Z2252,Z2252⟩,⟨Z3094,Z7365,Z3094,Z3094⟩⟩,⟨⟨Z707,(R Z4975 u79 79),Z707,Z707⟩,⟨(R Z1497 u125 125),Z6010,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6940,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3430,(R Z7479 u110 110),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,Z7803,(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),Z5205,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1815,Z6471,Z1815,Z1815⟩,⟨(R u117 Z2751 117),Z7109,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z281,Z4175,Z281,Z281⟩,⟨Z1174,(R Z5535 u103 103),Z1174,Z1174⟩,⟨Z2040,Z6758,Z2040,Z2040⟩,⟨(R u121 Z2938 121),Z7251,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4650,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1372 91),(R (R Z5750 u62 62) u103 103),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u109 Z2336 109),(R Z6878 u110 110),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3237,(R Z7407 u110 110),Z3237,Z3237⟩⟩,⟨⟨Z723,(R (R Z5011 u79 79) u103 103),Z723,Z723⟩,⟨(R u96 Z1541 96),Z6078,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2606,Z6979,Z2606,Z2606⟩,⟨Z3506,Z7520,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3859,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z5266 u62 62) u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1853 68),(R Z6614 u110 110),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2787 117),Z7139,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4288,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1212,Z5578,Z1212,Z1212⟩,⟨(R u57 Z2097 57),Z6784,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3000 57),Z7290,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4681,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1393 91),(R Z5850 u62 62),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2421,Z6906,Z2421,Z2421⟩,⟨(R u128 (R u96 Z3306 96) 128),Z7435,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨Z833,(R Z5048 u79 79),Z833,Z833⟩,⟨(R u91 Z1592 91),Z6170,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2649,Z7016,Z2649,Z2649⟩,⟨Z3585,Z7634,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3950,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1108,(R Z5352 u103 103),Z1108,Z1108⟩,⟨Z1935,Z6682,Z1935,Z1935⟩,⟨(R u117 Z2834 117),Z7179,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4490,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1271 121),Z5676,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,Z6804,Z2207,Z2207⟩,⟨Z3052,Z7330,Z3052,Z3052⟩⟩,⟨⟨(R u14 Z659 14),(R Z4730 u62 62),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u96 Z1439 96),(R Z5871 u62 62),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2472,Z6923,Z2472,Z2472⟩,⟨Z3373,Z7455,Z3373,Z3373⟩⟩,⟨⟨Z911,Z5087,Z911,Z911⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6286,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2681,Z7050,Z2681,Z2681⟩,⟨Z3644,Z7688,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,Z7770,(R u1 Z18 1)⟩,⟨(R u4 Z976 4),Z5179,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1761,Z6390,Z1761,Z1761⟩,⟨(R u53 Z2729 53),Z7079,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4113 u62 62) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1135,(R Z5413 u62 62),Z1135,Z1135⟩,⟨(R Z1976 u110 110),Z6739,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2904,Z7205,Z2904,Z2904⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4548 u62 62) u103 103),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1326,Z5706,Z1326,Z1326⟩,⟨(R u106 Z2269 106),Z6845,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3102,(R Z7373 u110 110),Z3102,Z3102⟩⟩,⟨⟨Z711,(R Z4993 u79 79),Z711,Z711⟩,⟨Z1505,Z6030,Z1505,Z1505⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6944,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3469,(R Z7484 u110 110),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3803,(R Z7812 u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),Z5228,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1822 4),Z6494,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2756 53),Z7118,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z302,(R Z4209 u103 103),Z302,Z302⟩,⟨Z1179,(R Z5541 u103 103),Z1179,Z1179⟩,⟨Z2053,Z6767,Z2053,Z2053⟩,⟨(R u57 Z2948 57),Z7260,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4657,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1376 91),(R Z5805 u62 62),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z6886,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨(R u128 Z3247 128),Z7414,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z729,(R Z5026 u79 79),Z729,Z729⟩,⟨Z1567,Z6102,Z1567,Z1567⟩,⟨Z2610,Z6986,Z2610,Z2610⟩,⟨Z3534,Z7528,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3863,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1070,(R Z5296 u62 62),Z1070,Z1070⟩,⟨(R u68 Z1860 68),Z6642,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2806,Z7145,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z351 4),(R Z4308 u62 62),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1219 96),(R Z5582 u62 62),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2178 106),Z6788,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3011 57),Z7298,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z595,Z4696,Z595,Z595⟩,⟨(R (R Z1415 u27 27) u32 32),Z5854,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u109 Z2439 109),Z6910,(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z7440 u110 110),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5053 u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1635 96),Z6210,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2663,(R Z7023 u110 110),Z2663,Z2663⟩,⟨Z3594,Z7643,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4056 u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1115,Z5360,Z1115,Z1115⟩,⟨Z1942,Z6713,Z1942,Z1942⟩,⟨(R u117 Z2847 117),Z7183,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4499,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z5687,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2223,Z6819,Z2223,Z2223⟩,⟨(R Z3074 u64 64),Z7340,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4915 u79 79),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1470,Z5962,Z1470,Z1470⟩,⟨Z2485,Z6927,Z2485,Z2485⟩,⟨Z3386,Z7459,Z3386,Z3386⟩⟩,⟨⟨Z916,(R Z5127 u103 103),Z916,Z916⟩,⟨(R u1 Z1663 1),Z6306,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2696,Z7058,Z2696,Z2696⟩,⟨Z3671,(R Z7701 u110 110),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R Z7783 u110 110),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),Z5183,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1782,Z6426,Z1782,Z1782⟩,⟨(R u117 Z2738 117),Z7085,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z228,(R Z4118 u79 79),Z228,Z228⟩,⟨Z1152,(R Z5521 u103 103),Z1152,Z1152⟩,⟨Z1986,Z6743,Z1986,Z1986⟩,⟨(R u57 Z2920 57),(R Z7234 u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z517 u27 27),Z4600,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1334,(R Z5724 u103 103),Z1334,Z1334⟩,⟨Z2274,Z6853,Z2274,Z2274⟩,⟨(R u128 Z3197 128),Z7385,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z715,(R Z4999 u79 79),Z715,Z715⟩,⟨(R u96 Z1527 96),Z6046,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2581,Z6956,Z2581,Z2581⟩,⟨Z3479,Z7503,Z3479,Z3479⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3827,(R Z7827 u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),(R Z5233 u62 62),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1831 4),Z6538,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2763 53),(R Z7124 u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z328 u79 79),Z4237,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1186,Z5567,Z1186,Z1186⟩,⟨Z2071,Z6773,Z2071,Z2071⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7266,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4665 u62 62),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1385 91),Z5838,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2407,Z6892,Z2407,Z2407⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7424,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨Z765,(R Z5038 u79 79),Z765,Z765⟩,⟨(R (R Z1574 u27 27) u32 32),Z6122,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2634,(R Z6997 u110 110),Z2634,Z2634⟩,⟨Z3547,Z7567,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3880,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1090,(R Z5305 u62 62),Z1090,Z1090⟩,⟨Z1871,(R Z6658 u110 110),Z1871,Z1871⟩,⟨(R u53 Z2810 53),Z7161,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4414 u62 62),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1228 96),(R Z5586 u62 62),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u110 110),Z6794,(R (R u106 (R Z2185 u105 105) 106) u110 110),(R (R u106 (R Z2185 u105 105) 106) u110 110)⟩,⟨(R u121 Z3028 121),Z7302,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u109 Z645 109),(R Z4714 u62 62),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5860 u62 62),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2456,Z6914,Z2456,Z2456⟩,⟨Z3337,Z7446,Z3337,Z3337⟩⟩,⟨⟨Z882,Z5059,Z882,Z882⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6226,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2668,(R Z7031 u110 110),Z2668,Z2668⟩,⟨Z3620,Z7647,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4078 u79 79) u103 103),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1120,(R Z5369 u103 103),Z1120,Z1120⟩,⟨Z1951,Z6719,Z1951,Z1951⟩,⟨(R Z2880 u64 64),Z7188,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4506 u62 62),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1299,Z5692,Z1299,Z1299⟩,⟨(R Z2236 u105 105),(R Z6825 u110 110),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R u128 Z3084 128),(R Z7349 u110 110),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u14 Z667 14),(R Z4930 u79 79),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1476,Z5978,Z1476,Z1476⟩,⟨Z2489,Z6932,Z2489,Z2489⟩,⟨Z3417,Z7468,Z3417,Z3417⟩⟩,⟨⟨Z940,Z5135,Z940,Z940⟩,⟨(R u65 Z1698 65),Z6322,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2704,Z7063,Z2704,Z2704⟩,⟨Z3683,(R Z7727 u110 110),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3775,Z7788,(R u65 Z28 65)⟩,⟨(R u4 Z990 4),(R Z5190 u62 62),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1793,Z6454,Z1793,Z1793⟩,⟨(R u117 Z2744 117),Z7098,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4154,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1161,Z5528,Z1161,Z1161⟩,⟨Z2030,Z6748,Z2030,Z2030⟩,⟨(R u121 Z2930 121),Z7242,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4614 u62 62),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1338,(R Z5737 u103 103),Z1338,Z1338⟩,⟨(R u106 Z2281 106),(R Z6870 u110 110),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3232 u64 64),Z7400,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z719,(R (R Z5005 u79 79) u103 103),Z719,Z719⟩,⟨Z1533,Z6066,Z1533,Z1533⟩,⟨Z2599,Z6968,Z2599,Z2599⟩,⟨Z3493,Z7510,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3832,(R Z7837 u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1053 117),Z5251,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1837 4),Z6558,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2783 117),Z7132,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z334,(R Z4247 u62 62),Z334,Z334⟩,⟨(R Z1206 u32 32),Z5571,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2079 u103 103),Z6779,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2979 121),(R Z7279 u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4670,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1389 91),Z5843,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2411,Z6898,Z2411,Z2411⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7430 u110 110),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5042 u79 79),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z6142,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2645,(R Z7005 u110 110),Z2645,Z2645⟩,⟨Z3568,Z7586,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3884,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1101,Z5311,Z1101,Z1101⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6663,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2820 53),Z7173,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4478,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1244 57),(R Z5662 u103 103),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2191,Z6800,Z2191,Z2191⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7310,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4723 u62 62),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5866 u62 62),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2463,Z6919,Z2463,Z2463⟩,⟨Z3353,Z7450,Z3353,Z3353⟩⟩,⟨⟨Z895,Z5081,Z895,Z895⟩,⟨(R u96 Z1646 96),Z6262,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2675,Z7043,Z2675,Z2675⟩,⟨Z3637,Z7657,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4094 u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1124,Z5400,Z1124,Z1124⟩,⟨Z1963,(R Z6727 u110 110),Z1963,Z1963⟩,⟨(R u128 Z2890 128),Z7193,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4518 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1310,Z5697,Z1310,Z1310⟩,⟨(R Z2241 u105 105),(R Z6835 u110 110),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R u128 Z3089 128),(R Z7358 u110 110),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u14 Z671 14),(R Z4938 u79 79),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1485,Z5994,Z1485,Z1485⟩,⟨(R u128 Z2499 128),Z6936,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3424,Z7474,Z3424,Z3424⟩⟩,⟨⟨(R u91 Z948 91),(R Z5147 u103 103),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1735,Z6338,Z1735,Z1735⟩,⟨Z2713,Z7070,Z2713,Z2713⟩,⟨Z3691,Z7738,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3727,(R Z7759 u110 110),(R u1 Z10 1)⟩,⟨Z966,Z5175,Z966,Z966⟩,⟨(R u106 Z1749 106),Z6362,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2718,Z7076,Z2718,Z2718⟩⟩,⟨⟨(R u65 Z208 65),(R Z4108 u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1129,Z5408,Z1129,Z1129⟩,⟨Z1973,Z6736,Z1973,Z1973⟩,⟨(R u128 Z2900 128),(R Z7198 u110 110),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4540 u103 103),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1320,(R Z5703 u62 62),Z1320,Z1320⟩,⟨(R Z2264 u42 42),Z6842,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u128 Z3095 128),(R Z7366 u110 110),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z708,(R Z4976 u79 79),Z708,Z708⟩,⟨(R Z1498 u125 125),(R Z6014 u110 110),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6941,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3452,Z7480,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3787,Z7805,(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),(R Z5206 u62 62),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1816 u103 103),(R Z6478 u110 110),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R (R u117 Z2752 117) u125 125),Z7112,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z289,(R Z4182 u62 62),Z289,Z289⟩,⟨Z1176,(R Z5537 u103 103),Z1176,Z1176⟩,⟨Z2044,(R Z6760 u110 110),Z2044,Z2044⟩,⟨(R u121 Z2943 121),(R Z7253 u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4652,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1373 91),(R Z5751 u103 103),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z6879 u110 110),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,⟨(R u128 Z3243 128),Z7408,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z724,(R Z5022 u79 79),Z724,Z724⟩,⟨Z1544,Z6082,Z1544,Z1544⟩,⟨Z2607,Z6982,Z2607,Z2607⟩,⟨Z3527,Z7522,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3860,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5283 u62 62),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1854 68),Z6630,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2788 117),(R Z7141 u110 110),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4302,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1213 96),(R Z5579 u62 62),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R Z2105 u42 42) u45 45),Z6785,(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨(R u57 Z3001 57),Z7295,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4686 u62 62),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1394,Z5851,Z1394,Z1394⟩,⟨(R Z2425 u45 45),Z6907,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨(R u128 Z3307 128),Z7437,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5049 u62 62) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1594,Z6174,Z1594,Z1594⟩,⟨Z2660,(R Z7018 u110 110),Z2660,Z2660⟩,⟨Z3586,(R Z7639 u110 110),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3954,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1110,Z5354,Z1110,Z1110⟩,⟨Z1937,(R Z6690 u110 110),Z1937,Z1937⟩,⟨(R u117 Z2836 117),Z7180,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z384,Z4492,Z384,Z384⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5677,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2220,Z6809,Z2220,Z2220⟩,⟨Z3061,Z7333,Z3061,Z3061⟩⟩,⟨⟨(R u14 Z660 14),(R Z4731 u62 62),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1447,(R Z5872 u62 62),Z1447,Z1447⟩,⟨(R Z2475 u64 64),Z6924,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3375,Z7456,Z3375,Z3375⟩⟩,⟨⟨Z913,Z5109,Z913,Z913⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6294,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2683,Z7053,Z2683,Z2683⟩,⟨Z3647,Z7691,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3754,(R Z7778 u110 110),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),Z5180,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1765,Z6394,Z1765,Z1765⟩,⟨(R u53 Z2735 53),Z7080,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4114 u62 62) u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1137,(R Z5415 u62 62),Z1137,Z1137⟩,⟨Z1979,Z6740,Z1979,Z1979⟩,⟨(R u128 Z2905 128),Z7227,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z493,(R Z4550 u103 103),Z493,Z493⟩,⟨Z1328,(R Z5707 u62 62),Z1328,Z1328⟩,⟨(R u106 Z2270 106),Z6846,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7379 u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z712,(R Z4995 u79 79),Z712,Z712⟩,⟨(R u14 Z1506 14),Z6034,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6949,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3471,Z7486,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3806,Z7820,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),Z5229,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1825 4),Z6510,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2757 53),Z7119,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z303,(R Z4212 u103 103),Z303,Z303⟩,⟨Z1180,Z5554,Z1180,Z1180⟩,⟨Z2056,Z6768,Z2056,Z2056⟩,⟨(R u57 Z2950 57),(R Z7261 u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4658,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1377 91),(R Z5812 u62 62),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u14 Z2363 14),Z6887,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R Z3263 u125 125),(R Z7419 u110 110),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z731,(R (R Z5027 u62 62) u79 79),Z731,Z731⟩,⟨Z1568,Z6106,Z1568,Z1568⟩,⟨Z2611,Z6989,Z2611,Z2611⟩,⟨Z3540,Z7536,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3866,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1076,Z5297,Z1076,Z1076⟩,⟨(R u68 Z1862 68),Z6646,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2807 53),(R Z7154 u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4380 u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1222 96),Z5583,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 Z2182 106),(R Z6789 u110 110),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3013 57),Z7299,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z599,Z4697,Z599,Z599⟩,⟨(R Z1418 u27 27),(R Z5855 u62 62),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2452 u79 79) u103 103),Z6911,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R u128 Z3311 128),Z7441,(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩,⟨⟨Z859,(R (R Z5054 u62 62) u79 79),Z859,Z859⟩,⟨(R u128 (R u96 Z1636 96) 128),Z6214,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2665,Z7024,Z2665,Z2665⟩,⟨Z3596,Z7644,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4060 u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1116,(R Z5361 u62 62),Z1116,Z1116⟩,⟨Z1945,Z6715,Z1945,Z1945⟩,⟨(R Z2857 u103 103),(R Z7184 u110 110),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u1 Z398 1),Z4500,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),Z5688,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,Z6820,Z2224,Z2224⟩,⟨(R Z3075 u64 64),Z7341,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4918 u79 79),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1471,Z5966,Z1471,Z1471⟩,⟨(R u128 Z2486 128),(R Z6928 u110 110),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3412,Z7461,Z3412,Z3412⟩⟩,⟨⟨Z917,Z5129,Z917,Z917⟩,⟨(R u1 Z1666 1),Z6310,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2697,Z7059,Z2697,Z2697⟩,⟨Z3675,Z7702,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,Z7784,(R u65 Z25 65)⟩,⟨(R u4 Z986 4),Z5187,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1787,(R Z6434 u110 110),Z1787,Z1787⟩,⟨(R u117 Z2740 117),Z7086,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u14 Z248 14),(R Z4120 u79 79),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1153,Z5523,Z1153,Z1153⟩,⟨Z1995,(R Z6744 u110 110),Z1995,Z1995⟩,⟨(R u57 Z2922 57),Z7235,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z518 u27 27),Z4604,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1335,(R Z5733 u103 103),Z1335,Z1335⟩,⟨Z2275,Z6854,Z2275,Z2275⟩,⟨(R u128 Z3199 128),(R Z7388 u110 110),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z716,(R (R Z5000 u62 62) u79 79),Z716,Z716⟩,⟨(R u96 Z1528 96),Z6050,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2582,Z6961,Z2582,Z2582⟩,⟨Z3488,Z7507,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3828,(R Z7833 u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),Z5234,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1833 4),Z6542,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2780 117),Z7128,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4240,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1189,Z5568,Z1189,Z1189⟩,⟨Z2072,Z6774,Z2072,Z2072⟩,⟨(R u121 Z2976 121),Z7272,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4666 u62 62),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1386 91),Z5839,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2408,Z6894,Z2408,Z2408⟩,⟨(R u128 Z3295 128),Z7425,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨(R u14 Z771 14),(R Z5039 u79 79),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z6126,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2635,Z6998,Z2635,Z2635⟩,⟨Z3548,Z7568,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3881,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1093,(R Z5308 u62 62),Z1093,Z1093⟩,⟨(R u53 Z1874 53),(R Z6659 u110 110),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2817 53),(R Z7163 u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4416 u62 62),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1231,(R Z5657 u103 103),Z1231,Z1231⟩,⟨(R u106 (R Z2186 u105 105) 106),Z6796,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7303 u110 110),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4716 u62 62),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u91 Z1424 91),Z5863,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2458,Z6915,Z2458,Z2458⟩,⟨Z3341,Z7447,Z3341,Z3341⟩⟩,⟨⟨Z885,Z5061,Z885,Z885⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6234,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2671,Z7038,Z2671,Z2671⟩,⟨Z3632,(R Z7648 u110 110),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4080 u79 79) u103 103),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1121,(R Z5370 u103 103),Z1121,Z1121⟩,⟨Z1954,Z6721,Z1954,Z1954⟩,⟨(R Z2881 u64 64),Z7190,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4507 u62 62),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1300,Z5693,Z1300,Z1300⟩,⟨(R Z2237 u105 105),Z6826,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3086,Z7353,Z3086,Z3086⟩⟩,⟨⟨(R u14 Z668 14),(R Z4933 u79 79),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1478,Z5982,Z1478,Z1478⟩,⟨(R u128 Z2490 128),Z6933,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3418,Z7469,Z3418,Z3418⟩⟩,⟨⟨(R Z941 u27 27),Z5137,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1706 u105 105),Z6326,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2705,(R Z7064 u110 110),Z2705,Z2705⟩,⟨Z3684,(R Z7728 u110 110),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3776,(R Z7791 u110 110),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),Z5191,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1805,Z6466,Z1805,Z1805⟩,⟨(R u117 Z2745 117),(R Z7103 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4164,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1163,Z5529,Z1163,Z1163⟩,⟨Z2032,Z6749,Z2032,Z2032⟩,⟨(R u121 Z2932 121),Z7243,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4616 u62 62),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1339,(R Z5747 u103 103),Z1339,Z1339⟩,⟨(R u106 Z2282 106),Z6871,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3233 u64 64),Z7401,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z720,(R (R Z5008 u79 79) u103 103),Z720,Z720⟩,⟨Z1535,Z6070,Z1535,Z1535⟩,⟨Z2600,Z6972,Z2600,Z2600⟩,⟨Z3498,Z7512,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3837,(R Z7838 u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1056 117),Z5253,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1838 4),Z6578,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2784 117),(R Z7133 u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4248 u62 62),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1207 u32 32),Z5572,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2080 u103 103),Z6781,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7280,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4672,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1390 91),Z5847,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2418,Z6901,Z2418,Z2418⟩,⟨(R u128 (R u96 Z3303 96) 128),Z7431,(R u128 (R u96 Z3303 96) 128),(R u128 (R u96 Z3303 96) 128)⟩⟩,⟨⟨Z811,(R Z5044 u79 79),Z811,Z811⟩,⟨(R u96 (R u91 Z1586 91) 96),Z6146,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2646,Z7006,Z2646,Z2646⟩,⟨Z3581,Z7588,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3885,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1103,(R Z5312 u62 62),Z1103,Z1103⟩,⟨Z1924,Z6666,Z1924,Z1924⟩,⟨(R u53 Z2821 53),Z7176,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4480,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5673,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2194,Z6801,Z2194,Z2194⟩,⟨(R u121 Z3039 121),(R Z7316 u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u14 Z656 14),(R Z4724 u62 62),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u96 Z1433 96),Z5867,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2465,Z6920,Z2465,Z2465⟩,⟨Z3355,Z7451,Z3355,Z3355⟩⟩,⟨⟨Z899,Z5082,Z899,Z899⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6266,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2677,Z7044,Z2677,Z2677⟩,⟨Z3639,Z7673,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4096 u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1125,(R Z5401 u62 62),Z1125,Z1125⟩,⟨Z1966,Z6728,Z1966,Z1966⟩,⟨(R u128 Z2893 128),Z7194,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R Z436 u105 105),(R Z4520 u103 103),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1313,Z5698,Z1313,Z1313⟩,⟨Z2242,Z6836,Z2242,Z2242⟩,⟨(R u128 Z3090 128),Z7359,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u14 Z672 14),(R Z4949 u79 79),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1487,Z5998,Z1487,Z1487⟩,⟨(R u128 Z2500 128),Z6937,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3425,(R Z7475 u110 110),Z3425,Z3425⟩⟩,⟨⟨(R u91 Z954 91),Z5158,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1736 u42 42),Z6342,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2714,Z7071,Z2714,Z2714⟩,⟨Z3694,Z7741,Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3729,(R Z7763 u110 110),(R u1 Z14 1)⟩,⟨Z970,(R Z5176 u62 62),Z970,Z970⟩,⟨(R u106 Z1752 106),Z6378,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2724 53),Z7077,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4111 u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1132,Z5409,Z1132,Z1132⟩,⟨(R Z1974 u110 110),Z6737,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u128 Z2902 128),Z7199,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4544 u103 103),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1322,Z5704,Z1322,Z1322⟩,⟨(R Z2266 u42 42),Z6843,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u128 Z3096 128),Z7367,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z709,(R (R Z4977 u62 62) u79 79),Z709,Z709⟩,⟨(R Z1499 u125 125),Z6018,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6942 u110 110),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3462,Z7481,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,Z7806,(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),Z5223,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1817 u103 103),Z6482,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2753,(R Z7114 u110 110),Z2753,Z2753⟩⟩,⟨⟨Z290,(R Z4184 u62 62),Z290,Z290⟩,⟨Z1177,(R Z5538 u103 103),Z1177,Z1177⟩,⟨Z2047,Z6761,Z2047,Z2047⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),Z7254,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R u4 Z554 4),Z4654,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1374 91),Z5798,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z6884,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,⟨(R u128 Z3244 128),Z7411,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z725,(R Z5023 u79 79),Z725,Z725⟩,⟨(R Z1551 u78 78),(R Z6086 u110 110),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2608,Z6983,Z2608,Z2608⟩,⟨Z3531,Z7526,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3861,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),Z5292,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1857 68),Z6634,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2789 117),Z7142,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4304,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1216 96),Z5580,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2176 106),Z6786,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3002 57),Z7296,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4688 u62 62),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1409,(R Z5852 u62 62),Z1409,Z1409⟩,⟨(R u109 Z2428 109),Z6908,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨(R u128 (R u96 Z3308 96) 128),Z7438,(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5051 u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u91 Z1597 91),Z6190,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2661,Z7019,Z2661,Z2661⟩,⟨Z3589,Z7640,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3958,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1113,Z5356,Z1113,Z1113⟩,⟨Z1939,(R Z6694 u110 110),Z1939,Z1939⟩,⟨(R u117 Z2843 117),Z7181,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z387,Z4496,Z387,Z387⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5678 u62 62),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2221,Z6812,Z2221,Z2221⟩,⟨Z3072,Z7334,Z3072,Z3072⟩⟩,⟨⟨(R u14 Z661 14),(R Z4732 u62 62),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1450,Z5954,Z1450,Z1450⟩,⟨(R Z2478 u64 64),Z6925,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3382,(R Z7457 u110 110),Z3382,Z3382⟩⟩,⟨⟨Z914,Z5110,Z914,Z914⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6298,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2693,Z7056,Z2693,Z2693⟩,⟨Z3649,(R Z7693 u110 110),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,Z7779,(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R Z5181 u62 62),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1770,Z6402,Z1770,Z1770⟩,⟨(R u53 Z2736 53),Z7083,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4115 u62 62) u79 79),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1146,Z5416,Z1146,Z1146⟩,⟨Z1982,Z6741,Z1982,Z1982⟩,⟨Z2908,Z7228,Z2908,Z2908⟩⟩,⟨⟨(R Z514 u27 27),(R Z4552 u103 103),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1329,(R Z5718 u103 103),Z1329,Z1329⟩,⟨(R u106 Z2271 106),Z6850,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7380,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z713,(R Z4996 u79 79),Z713,Z713⟩,⟨(R u14 Z1508 14),Z6038,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2560,Z6952,Z2560,Z2560⟩,⟨Z3472,Z7501,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3823,Z7824,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),Z5231,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1827 4),(R Z6518 u110 110),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2759 53),Z7122,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z304,Z4220,Z304,Z304⟩,⟨Z1181,Z5556,Z1181,Z1181⟩,⟨Z2068,Z6769,Z2068,Z2068⟩,⟨(R u57 Z2955 57),Z7262,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4659,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1379 91),(R Z5814 u62 62),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2401,Z6888,Z2401,Z2401⟩,⟨(R u128 Z3291 128),Z7421,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨Z758,(R Z5028 u79 79),Z758,Z758⟩,⟨Z1569,Z6110,Z1569,Z1569⟩,⟨Z2613,Z6992,Z2613,Z2613⟩,⟨Z3545,(R Z7553 u110 110),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3868,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1087,(R Z5301 u62 62),Z1087,Z1087⟩,⟨(R u68 Z1863 68),Z6654,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2808 53),Z7158,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4396,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1223 96),(R Z5584 u62 62),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u110 110),Z6790,(R (R u106 (R Z2183 u105 105) 106) u110 110),(R (R u106 (R Z2183 u105 105) 106) u110 110)⟩,⟨(R u121 Z3026 121),Z7300,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u14 Z602 14),(R Z4702 u62 62),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5856,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2454,Z6912,Z2454,Z2454⟩,⟨Z3327,Z7442,Z3327,Z3327⟩⟩,⟨⟨Z864,(R Z5055 u79 79),Z864,Z864⟩,⟨(R u96 Z1638 96),(R Z6218 u110 110),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2666,(R Z7027 u110 110),Z2666,Z2666⟩,⟨Z3606,Z7645,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4068 u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1118,Z5362,Z1118,Z1118⟩,⟨Z1947,Z6716,Z1947,Z1947⟩,⟨Z2859,Z7185,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z405 1),Z4502,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1288,Z5690,Z1288,Z1288⟩,⟨Z2232,Z6823,Z2232,Z2232⟩,⟨Z3076,Z7343,Z3076,Z3076⟩⟩,⟨⟨(R u14 Z665 14),(R (R Z4919 u62 62) u79 79),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1472,Z5970,Z1472,Z1472⟩,⟨Z2487,Z6929,Z2487,Z2487⟩,⟨Z3413,Z7462,Z3413,Z3413⟩⟩,⟨⟨Z930,Z5131,Z930,Z930⟩,⟨(R u1 Z1674 1),Z6314,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2699,Z7061,Z2699,Z2699⟩,⟨Z3677,Z7703,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,Z7785,(R u65 Z26 65)⟩,⟨(R u4 Z987 4),(R Z5188 u62 62),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1788,Z6442,Z1788,Z1788⟩,⟨(R u117 Z2741 117),Z7087,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z251,(R Z4146 u103 103),Z251,Z251⟩,⟨Z1155,Z5525,Z1155,Z1155⟩,⟨Z1998,Z6745,Z1998,Z1998⟩,⟨(R u57 Z2927 57),Z7238,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z519 u27 27),Z4608,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1336,(R Z5735 u103 103),Z1336,Z1336⟩,⟨Z2278,Z6860,Z2278,Z2278⟩,⟨(R (R Z3209 u110 110) u125 125),(R Z7393 u110 110),(R (R Z3209 u110 110) u125 125),(R (R Z3209 u110 110) u125 125)⟩⟩,⟨⟨Z717,(R Z5001 u79 79),Z717,Z717⟩,⟨(R u96 Z1530 96),Z6054,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2585,Z6964,Z2585,Z2585⟩,⟨Z3489,(R Z7508 u110 110),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3829,Z7834,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5247 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1834 4),Z6546,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2781 117),Z7129,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z4245 u62 62),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1192,Z5569,Z1192,Z1192⟩,⟨(R Z2077 u103 103),(R Z6775 u110 110),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u121 Z2977 121),(R Z7274 u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4667 u62 62),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1387 91),(R Z5841 u62 62),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2409,Z6895,Z2409,Z2409⟩,⟨(R u128 (R u96 Z3297 96) 128),Z7428,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨(R u14 Z773 14),(R (R Z5040 u62 62) u79 79),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u96 Z1581 96),Z6130,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2639,Z7003,Z2639,Z2639⟩,⟨Z3550,Z7575,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3882,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1098,Z5309,Z1098,Z1098⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6661,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2818 53),(R Z7167 u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4470 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1235,(R Z5660 u103 103),Z1235,Z1235⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u110 110),Z6797,(R (R u106 (R Z2187 u105 105) 106) u110 110),(R (R u106 (R Z2187 u105 105) 106) u110 110)⟩,⟨(R u121 Z3036 121),Z7304,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4721 u62 62),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5864 u62 62),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2459,Z6917,Z2459,Z2459⟩,⟨Z3351,Z7448,Z3351,Z3351⟩⟩,⟨⟨Z887,Z5070,Z887,Z887⟩,⟨(R u96 Z1644 96),Z6238,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2672,Z7041,Z2672,Z2672⟩,⟨Z3633,Z7649,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z175,(R Z4086 u79 79),Z175,Z175⟩,⟨Z1122,(R (R Z5371 u62 62) u103 103),Z1122,Z1122⟩,⟨Z1957,Z6722,Z1957,Z1957⟩,⟨(R Z2883 u64 64),Z7191,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4508 u62 62),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1302,Z5694,Z1302,Z1302⟩,⟨(R Z2238 u105 105),Z6829,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3087,Z7356,Z3087,Z3087⟩⟩,⟨⟨(R u14 Z669 14),(R Z4934 u79 79),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1479,Z5986,Z1479,Z1479⟩,⟨(R u128 Z2497 128),Z6934,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3420,(R Z7470 u110 110),Z3420,Z3420⟩⟩,⟨⟨(R Z942 u27 27),(R Z5141 u103 103),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1712,Z6330,Z1712,Z1712⟩,⟨Z2706,Z7066,Z2706,Z2706⟩,⟨Z3689,Z7735,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3778,(R Z7792 u110 110),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),(R Z5192 u62 62),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1813 u103 103),Z6469,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2747 117),Z7107,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z279 u78 78),Z4166,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1167,(R Z5530 u62 62),Z1167,Z1167⟩,⟨Z2033,Z6754,Z2033,Z2033⟩,⟨(R u121 Z2934 121),Z7246,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4618,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1340,(R (R Z5748 u62 62) u103 103),Z1340,Z1340⟩,⟨(R u106 Z2284 106),Z6872,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3234 u64 64),Z7402,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z721,(R (R Z5009 u79 79) u103 103),Z721,Z721⟩,⟨(R u96 Z1537 96),Z6074,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2601,Z6973,Z2601,Z2601⟩,⟨Z3500,Z7513,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3854,(R Z7843 u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5256 u62 62),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1848 68),Z6602,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2785 117),Z7134,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4268,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1208 u32 32),(R Z5575 u62 62),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2081 u103 103),Z6782,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u121 Z2981 121),Z7281,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4674,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1391 91),(R Z5848 u62 62),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2419,Z6902,Z2419,Z2419⟩,⟨(R u128 Z3304 128),Z7432,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5045 u62 62) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1588 96),(R Z6154 u110 110),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2647,Z7007,Z2647,Z2647⟩,⟨Z3582,(R Z7593 u110 110),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3886,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1105,Z5337,Z1105,Z1105⟩,⟨Z1926,(R Z6674 u110 110),Z1926,Z1926⟩,⟨(R u53 Z2822 53),Z7177,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4487,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1268 121),Z5674,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2196,(R Z6802 u110 110),Z2196,Z2196⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7323,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u14 Z657 14),Z4727,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1436,(R Z5869 u62 62),Z1436,Z1436⟩,⟨Z2467,Z6921,Z2467,Z2467⟩,⟨Z3357,Z7453,Z3357,Z3357⟩⟩,⟨⟨Z903,Z5085,Z903,Z903⟩,⟨(R u128 (R u96 Z1648 96) 128),Z6270,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2678,Z7048,Z2678,Z2678⟩,⟨Z3641,(R Z7674 u110 110),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4104 u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1126,Z5403,Z1126,Z1126⟩,⟨Z1969,Z6732,Z1969,Z1969⟩,⟨(R u128 Z2894 128),Z7195,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z440,(R Z4526 u103 103),Z440,Z440⟩,⟨Z1316,Z5699,Z1316,Z1316⟩,⟨Z2248,Z6839,Z2248,Z2248⟩,⟨Z3092,Z7360,Z3092,Z3092⟩⟩,⟨⟨(R u14 Z676 14),(R (R Z4950 u62 62) u79 79),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R Z1495 u125 125),Z6002,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2502 u110 110),Z6938,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3427,Z7476,Z3427,Z3427⟩⟩,⟨⟨Z956,Z5159,Z956,Z956⟩,⟨(R Z1738 u42 42),Z6350,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2715,Z7072,Z2715,Z2715⟩,⟨Z3696,(R Z7750 u110 110),Z3696,Z3696⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28695 ok28695)
