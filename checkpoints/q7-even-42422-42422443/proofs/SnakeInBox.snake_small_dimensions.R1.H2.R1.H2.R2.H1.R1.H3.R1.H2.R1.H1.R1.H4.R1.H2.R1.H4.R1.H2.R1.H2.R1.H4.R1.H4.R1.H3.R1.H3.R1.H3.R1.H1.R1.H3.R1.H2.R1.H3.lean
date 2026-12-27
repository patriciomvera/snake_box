import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s34112 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3211577) (lf 7010591495007622332442) (lf 155659)) (node (lf 1368103) (lf 1026940570734198874) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 9371900848231422787630) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257863) (lf 792716004433461270) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476770955) (lf 3342697) (lf 7231916401692590342182) (lf 11476770955)) (node (lf 103915728511141) (lf 1080981565829988380) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082829) (lf 112162668904506) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177901) (lf 7231871351402665394188) (lf 16175177901) (lf 16175177901))) (node (node (lf 1220629) (lf 100064618266654) (lf 1220629) (lf 1220629)) (node (lf 3959840787) (lf 15033171998) (lf 3959840787) (lf 3959840787)) (node (lf 6107603027) (lf 136353669906516) (lf 6107603027) (lf 6107603027)) (node (lf 8389566549) (lf 7969741115451901263886) (lf 8389566549) (lf 8389566549))) (node (node (lf 15944730714125) (lf 1026922976333217797) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466222637210) (lf 113261241024556) (lf 104466222637210) (lf 104466222637210)) (node (lf 15101288653) (lf 9372081008709192351820) (lf 15101288653) (lf 15101288653)) (node (lf 3178761) (lf 7969930269934786052116) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3490125) (lf 6493992592248802672672) (lf 1335443)) (node (lf 7046766631) (lf 100059182252060) (lf 7046766631) (lf 7046766631)) (node (lf 4899528773) (lf 123157382692916) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803303) (lf 6789041407241773760524) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 774698310208405636) (lf 3424633) (lf 7010609525898806263864) (lf 774698310208405636)) (node (lf 1433647) (lf 11543085086) (lf 1433647) (lf 1433647)) (node (lf 12322920481182758551566) (lf 9150503897146556252218) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523735119) (lf 7231979437793722482700) (lf 8523735119) (lf 8523735119))) (node (node (lf 954862087250813060) (lf 11543085061) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101167217803412) (lf 1080977167783411742) (lf 101167217803412) (lf 101167217803412)) (node (lf 1761367) (lf 138553095848026) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 7674521155976508391444) (lf 2039929) (lf 2039929))) (node (node (lf 34636831121431) (lf 14630469639) (lf 34636831121431) (lf 34636831121431)) (node (lf 139100906021045) (lf 9371873825534146887724) (lf 139100906021045) (lf 139100906021045)) (node (lf 17114603739) (lf 9298122900026426048596) (lf 17114603739) (lf 17114603739)) (node (lf 3277077) (lf 6493974572352735019030) (lf 3277077) (lf 3277077)))) (node (node (node (lf 581639) (lf 3539285) (lf 6936804522011184791584) (lf 581639)) (node (lf 15637881001) (lf 12214255644) (lf 15637881001) (lf 15637881001)) (node (lf 15638012101) (lf 8043735278220454035508) (lf 15638012101) (lf 15638012101)) (node (lf 909421) (lf 8559955859918876213260) (lf 909421) (lf 909421))) (node (node (lf 927837190414786694) (lf 3408255) (lf 8560262142076933308496) (lf 927837190414786694)) (node (lf 96218744414351) (lf 1135002771930857502) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523156041) (lf 9298167921729048674362) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856716849) (lf 6124994650483552600078) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214797333) (lf 918829990421299246) (lf 2214797333) (lf 2214797333)) (node (lf 12416639143) (lf 1008926169741606942) (lf 12416639143) (lf 12416639143)) (node (lf 53332287348821) (lf 139653412798566) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072701) (lf 6789122476433113088020) (lf 2072701) (lf 2072701))) (node (node (lf 123156108083344) (lf 16644104312) (lf 123156108083344) (lf 123156108083344)) (node (lf 34638307647519) (lf 98967723868206) (lf 34638307647519) (lf 34638307647519)) (node (lf 53332287299617) (lf 9372081014206750490710) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227941) (lf 7674638250666331865110) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1187973) (lf 3318163) (lf 7969885240535582031904) (lf 1187973)) (node (lf 6862972516324592599178) (lf 16107044892) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198019) (lf 112162400469046) (lf 13893198019) (lf 13893198019)) (node (lf 1663147) (lf 6051252709085342334988) (lf 1663147) (lf 1663147))) (node (node (lf 14026940559) (lf 1089564) (lf 14026940559) (lf 14026940559)) (node (lf 132503030849709) (lf 1135007169977434142) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178595529) (lf 139651667968076) (lf 132505178595529) (lf 132505178595529)) (node (lf 1085498367919390896) (lf 7305604285601620901902) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7969822190145161576596) (lf 1080962875541815348) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1116994424628740248) (lf 1144050653250650142) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 9150593986187843240136) (lf 9298122895628379537484) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 8389599345) (lf 7674638249566820237332) (lf 8389599345) (lf 8389599345))) (node (node (lf 55528894341157) (lf 1117004866834595916) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277955) (lf 125356003328046) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 9371981942711529554020) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211569) (lf 7305631313796454940698) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 7231970438291049119770) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 1117012563281772634) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172896167501956) (lf 9298276001523035996206) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1071984270166769830) (lf 846777891659677752) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 13624270987) (lf 3457387) (lf 7231952430489609371686) (lf 13624270987)) (node (lf 130304812916909) (lf 1035947767908483100) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306155323589) (lf 119859250413626) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484301) (lf 7231916387398939181068) (lf 16980484301) (lf 16980484301))) (node (node (lf 83417800140907063963435012) (lf 1105950) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538661720085) (lf 16643981342) (lf 33538661720085) (lf 33538661720085)) (node (lf 1744981) (lf 123159664394326) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 7969786151448175050766) (lf 7852433461) (lf 7852433461))) (node (node (lf 33537319477269) (lf 13691297868) (lf 33537319477269) (lf 33537319477269)) (node (lf 1548349) (lf 123156845821996) (lf 1548349) (lf 1548349)) (node (lf 16980336845) (lf 9298113889528636407886) (lf 16980336845) (lf 16980336845)) (node (lf 3293449) (lf 6125012669280108625942) (lf 3293449) (lf 3293449)))) (node (node (node (lf 106501) (lf 3440975) (lf 6494001599448057430048) (lf 106501)) (node (lf 3825606697) (lf 136347495153692) (lf 3825606697) (lf 3825606697)) (node (lf 5436416069) (lf 136351522422836) (lf 5436416069) (lf 5436416069)) (node (lf 132506789388489) (lf 7969633027961332547596) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 918828891648401540) (lf 3539321) (lf 8560226100085774745656) (lf 918828891648401540)) (node (lf 25841409253391) (lf 1135001672419213342) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858300559) (lf 8855364999165921312826) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114734831) (lf 8560226075896518934540) (lf 17114734831) (lf 17114734831))) (node (node (lf 84023517438318590189256710) (lf 963864887183458348) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638441930791) (lf 1008922871206674462) (lf 34638441930791) (lf 34638441930791)) (node (lf 12617969311018801217558) (lf 131956428636256) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 8120901689) (lf 6493947549655459119124) (lf 8120901689) (lf 8120901689))) (node (node (lf 34636696870927) (lf 15033171975) (lf 34636696870927) (lf 34636696870927)) (node (lf 1135011022429913260) (lf 9150548925446248644652) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14698602703) (lf 8855446078252865290324) (lf 14698602703) (lf 14698602703)) (node (lf 3227927) (lf 7231844335302459260950) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1630343) (lf 3473751) (lf 7969822190140798730272) (lf 1630343)) (node (lf 3959791659) (lf 1144014369366392860) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 8412679166894570913844) (lf 1663051) (lf 1663051)) (node (lf 909411) (lf 7010438364923710062604) (lf 909411) (lf 909411))) (node (node (lf 2214731791) (lf 3539327) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959783715651750) (lf 1026919677798285342) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192783) (lf 9372026955618059157562) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 7010438366023221690382) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972959257) (lf 1080959577006932014) (lf 5972959257) (lf 5972959257)) (node (lf 1515577) (lf 1144034160575987742) (lf 1515577) (lf 1515577)) (node (lf 103971162662587912732344344) (lf 138555109113976) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2089087) (lf 7305631310497920057364) (lf 2089087) (lf 2089087))) (node (node (lf 123156108083344) (lf 17046683653) (lf 123156108083344) (lf 123156108083344)) (node (lf 105015911309487) (lf 7527091332868290822190) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843417) (lf 9371972930014716657754) (lf 1843417) (lf 1843417)) (node (lf 3211559) (lf 7969822184643240591382) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1253521) (lf 3514795) (lf 7010510435711887654948) (lf 1253521)) (node (lf 33538393350157) (lf 981896874993221660) (lf 33538393350157) (lf 33538393350157)) (node (lf 8043708269824413548682) (lf 119858981978166) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8389533805) (lf 6936696424625011425292) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879587985) (lf 116557158711324) (lf 11879587985) (lf 11879587985)) (node (lf 132503030833297) (lf 954865381221548062) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353741) (lf 123159127523406) (lf 132506252353741) (lf 132506252353741)) (node (lf 958547) (lf 6493974567954688507918) (lf 958547) (lf 958547))) (node (node (lf 50031738724379) (lf 954863185621057590) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 8855220876281263800364) (lf 1531963) (lf 1531963)) (node (lf 9150593986187843141784) (lf 9298140910026889052236) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 14167666970339759226976) (lf 7010591491709087449108) (lf 14167666970339759226976) (lf 14167666970339759226976))) (node (node (lf 88255274414894044227608580) (lf 981901275925528660) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1613893) (lf 138550143057966) (lf 1613893) (lf 1613893)) (node (lf 129757943210180) (lf 9150666050922397696102) (lf 129757943210180) (lf 129757943210180)) (node (lf 3326257) (lf 6789140494130157486106) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 7231979445490303877146) (lf 1597573)) (node (lf 8486285992611741450374) (lf 1026943869403299936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118211393151171) (lf 8264979113515059462196) (lf 118211393151171) (lf 118211393151171)) (node (lf 66528037642343) (lf 972881979761164350) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1155085) (lf 3482023) (lf 7305739412282139934768) (lf 1155085)) (node (lf 130303739076749) (lf 1144034160575987740) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 131953878499386) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 6936804511016068513804) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190675) (lf 126450682544135) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025196665124454420) (lf 963882476215304222) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308436063486623764) (lf 136353804124246) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2039991) (lf 7010609502809062080526) (lf 2039991) (lf 2039991))) (node (node (lf 10478020867438799962132) (lf 13825531982) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 33539064438813) (lf 136350985551916) (lf 33539064438813) (lf 33539064438813)) (node (lf 16980287693) (lf 9298167932724164952142) (lf 16980287693) (lf 16980287693)) (node (lf 3244301) (lf 7010456384819777716246) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1155205) (lf 3244369) (lf 7969741125347505913888) (lf 1155205)) (node (lf 11879653543) (lf 1035922479140667420) (lf 11879653543) (lf 11879653543)) (node (lf 7047094345) (lf 7822338320538517733428) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803273) (lf 6124985642184786214924) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 81605370651179753903570950) (lf 3391869) (lf 7969930291925018607676) (lf 81605370651179753903570950)) (node (lf 91277957943849737030778894) (lf 837765192095219742) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16040730831) (lf 8043744288718243676218) (lf 16040730831) (lf 16040730831)) (node (lf 16040911055) (lf 6124985643284297842702) (lf 16040911055) (lf 16040911055))) (node (node (lf 7896026202252887867526) (lf 1008900883457245228) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638307581975) (lf 1135023662652096542) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384919) (lf 126459138850916) (lf 14564384919) (lf 14564384919)) (node (lf 16712016057) (lf 7231817312605183361044) (lf 16712016057) (lf 16712016057))) (node (node (lf 10551816850933027094542) (lf 15435874309) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 138551150149804) (lf 9298140892434703007788) (lf 138551150149804) (lf 138551150149804)) (node (lf 1144037465285902542) (lf 9298276022413756923988) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 3490077) (lf 8560009908611962896406) (lf 3490077) (lf 3490077)))) (node (node (node (lf 598041) (lf 3227993) (lf 7674692299359418548256) (lf 598041)) (node (lf 11611234467) (lf 13690830876) (lf 11611234467) (lf 11611234467)) (node (lf 5167996939) (lf 9371927873127721943092) (lf 5167996939) (lf 5167996939)) (node (lf 811051) (lf 6493947545257412608012) (lf 811051) (lf 811051))) (node (node (lf 3288473613) (lf 94566925828124) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 1144013269854748702) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553901350691461298487368) (lf 117661435084876) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 132507191877809) (lf 7969669057857863204878) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12416393367) (lf 12080021509) (lf 12416393367) (lf 12416393367)) (node (lf 11511025036863824265240) (lf 1117018059967332382) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709622509781) (lf 8855365009061525962828) (lf 123709622509781) (lf 123709622509781)) (node (lf 2089151) (lf 6493992585651732906004) (lf 2089151) (lf 2089151))) (node (node (lf 11208532131) (lf 954875280114745420) (lf 11208532131) (lf 11208532131)) (node (lf 105015844192430) (lf 102266258800686) (lf 105015844192430) (lf 105015844192430)) (node (lf 15101206689) (lf 9372063002007264231514) (lf 15101206689) (lf 15101206689)) (node (lf 3440941) (lf 8560145016600784257046) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1646745) (lf 3457381) (lf 7674638258362913259556) (lf 1646745)) (node (lf 90673421238057828838834188) (lf 981897974504865820) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928551661581) (lf 131953610063926) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315693645) (lf 7674566187574735667212) (lf 7315693645) (lf 7315693645))) (node (node (lf 1204243) (lf 119855827861532) (lf 1204243) (lf 1204243)) (node (lf 1080961229026328720) (lf 1116994970222805022) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132506252353681) (lf 138552290541646) (lf 132506252353681) (lf 132506252353681)) (node (lf 811059) (lf 7231844330904412749838) (lf 811059) (lf 811059))) (node (node (lf 102264984453258) (lf 1080963975053443126) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178124558541550600218) (lf 9297969755648862617644) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1558312547387064346) (lf 8855464088253328293964) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3195139) (lf 7674692292762348781588) (lf 3195139) (lf 3195139))) (node (node (lf 125906229436579) (lf 1026937272199315540) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042021443) (lf 9150503890549486485550) (lf 55531042021443) (lf 55531042021443)) (node (lf 129757741613220) (lf 9372081028500401651824) (lf 129757741613220) (lf 129757741613220)) (node (lf 3506485) (lf 7969741122048971030554) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 7969876230037792391194) (lf 1597575)) (node (lf 1384489) (lf 1080990363332509798) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 113261777895476) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205353373736) (lf 5682236762817187397644) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 42334217805837) (lf 3473779) (lf 7969849220534656024624) (lf 42334217805837)) (node (lf 8707655931444491223180) (lf 1135033558256893980) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707800064226900869260) (lf 7600977394952135344186) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584210991) (lf 8560117989505461846028) (lf 7584210991) (lf 7584210991))) (node (node (lf 810731505810817156) (lf 139646432690183) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973625493) (lf 1117004865827602462) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564368533) (lf 125358956118106) (lf 14564368533) (lf 14564368533)) (node (lf 1892567) (lf 5682272796012252938260) (lf 1892567) (lf 1892567))) (node (node (lf 18144022454295) (lf 14362386518) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723570810925) (lf 8855355984270085161004) (lf 68723570810925) (lf 68723570810925)) (node (lf 138553096569036) (lf 9298276019115222040654) (lf 138553096569036) (lf 138553096569036)) (node (lf 3162383) (lf 7969687076654419230742) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3391829) (lf 7305703374689027883040) (lf 1105927)) (node (lf 12416524453) (lf 1135002771930857500) (lf 12416524453) (lf 12416524453)) (node (lf 14564270279) (lf 9371864822732938641460) (lf 14564270279) (lf 14564270279)) (node (lf 8855486620552901755048) (lf 7010429357724455305228) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113811198697611) (lf 3506557) (lf 8560262132181328658494) (lf 113811198697611)) (node (lf 97318524477583) (lf 963865983540641822) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893165199) (lf 8265123232001670463546) (lf 13893165199) (lf 13893165199)) (node (lf 16040714415) (lf 7674512145478718750734) (lf 16040714415) (lf 16040714415))) (node (node (lf 1677910037) (lf 1116987274648551468) (lf 1677910037) (lf 1677910037)) (node (lf 11437260579116744491030) (lf 1080981565829988382) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1761479) (lf 139653278580836) (lf 1761479) (lf 1761479)) (node (lf 1024123) (lf 8559982885914686996500) (lf 1024123) (lf 1024123))) (node (node (lf 18144022470673) (lf 16107217008) (lf 18144022470673) (lf 18144022470673)) (node (lf 69823216705591) (lf 9298276000423524368428) (lf 69823216705591) (lf 69823216705591)) (node (lf 139653010866382) (lf 9150666042126304673878) (lf 139653010866382) (lf 139653010866382)) (node (lf 3244321) (lf 7010510428015306260502) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1187975) (lf 3440987) (lf 7305766425083811184672) (lf 1187975)) (node (lf 12550791339) (lf 14630469660) (lf 12550791339) (lf 12550791339)) (node (lf 13893214411) (lf 9372080995515052818484) (lf 13893214411) (lf 13893214411)) (node (lf 1941707) (lf 7305604284502109274124) (lf 1941707) (lf 1941707))) (node (node (lf 5436219409) (lf 98964972404764) (lf 5436219409) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 954863182198259742) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553901350691461164236816) (lf 126457528238156) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132506789224625) (lf 6789095451536813932558) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14563877013) (lf 963869285229969460) (lf 14563877013) (lf 14563877013)) (node (lf 136901614280873) (lf 1144040757645852702) (lf 136901614280873) (lf 136901614280873)) (node (lf 136904298930389) (lf 9150539935839179931724) (lf 136904298930389) (lf 136904298930389)) (node (lf 8523849825) (lf 7010510426915794632724) (lf 8523849825) (lf 8523849825))) (node (node (lf 1351717) (lf 1008918475777507404) (lf 1351717) (lf 1351717)) (node (lf 139650796011694) (lf 116559910174766) (lf 139650796011694) (lf 139650796011694)) (node (lf 1876069) (lf 9372026976508780085344) (lf 1876069) (lf 1876069)) (node (lf 3440943) (lf 6789122479731647971354) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1812045835) (lf 3424615) (lf 8560172045895129923620) (lf 1812045835)) (node (lf 97318390292621) (lf 1008922871206674460) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124496039062568972) (lf 9371864823832450269238) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315497005) (lf 6936714439023520940044) (lf 7315497005) (lf 7315497005))) (node (node (lf 10134659219) (lf 136348368306204) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 13825064990) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609906966672) (lf 123159530176596) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8121131109) (lf 7674584203072756809742) (lf 8121131109) (lf 8121131109))) (node (node (lf 981886983751221386) (lf 12483338298) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105016045559963) (lf 102266124582956) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794251) (lf 9298239989218691383372) (lf 1794251) (lf 1794251)) (node (lf 3449251) (lf 7674701299961603538964) (lf 3449251) (lf 3449251))) (node (node (lf 8412490009117514285188) (lf 1144030862511161428) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115941660810297348) (lf 9298086850338686091310) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13208364209916567371814) (lf 972854491970469900) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3424567) (lf 7674638252865355120666) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 286731) (lf 3227961) (lf 7674674281662374150170) (lf 286731)) (node (lf 56628540203047) (lf 1080983764853276677) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412634141899923931268) (lf 8855401021365870575662) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 972859989528608790) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624254603) (lf 3359083) (lf 8560081975002093977638) (lf 13624254603)) (node (lf 97318390243469) (lf 1117010363385823260) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980293) (lf 113262180548666) (lf 13758980293) (lf 13758980293)) (node (lf 16980484325) (lf 7969741114352389636108) (lf 16980484325) (lf 16980484325))) (node (node (lf 29139004465171) (lf 102263641554974) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482805) (lf 15301640222) (lf 1482805) (lf 1482805)) (node (lf 5704933395) (lf 138552693194836) (lf 5704933395) (lf 5704933395)) (node (lf 8389566517) (lf 6789194530728616263694) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537051025429) (lf 1080966172666970117) (lf 33537051025429) (lf 33537051025429)) (node (lf 855787295844155546) (lf 116559775957036) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16980386011) (lf 8412670173988967317582) (lf 16980386011) (lf 16980386011)) (node (lf 3211529) (lf 8560226080294565445652) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3539277) (lf 6789140497428692369440) (lf 1597587)) (node (lf 3288670245) (lf 245788) (lf 3288670245) (lf 3288670245)) (node (lf 5436416071) (lf 125356405981236) (lf 5436416071) (lf 5436416071)) (node (lf 132506789404841) (lf 7010402336126691033100) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 918813498284261508) (lf 3449251) (lf 7674701319752812838968) (lf 918813498284261508)) (node (lf 34637904994343) (lf 918828887084204062) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920480632667160590) (lf 9298077849736501100602) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523735087) (lf 7674701295563557027852) (lf 8523735087) (lf 8523735087))) (node (node (lf 1237015) (lf 11543814188) (lf 1237015) (lf 1237015)) (node (lf 103366241058964) (lf 1135020364117164062) (lf 103366241058964) (lf 103366241058964)) (node (lf 48934106488855) (lf 139652607492186) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131065) (lf 7969669061156398088212) (lf 8121131065) (lf 8121131065))) (node (node (lf 34636831121423) (lf 14630838362) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100906021037) (lf 7896161321232462676012) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101255887) (lf 9371909876321398472788) (lf 15101255887) (lf 15101255887)) (node (lf 3293461) (lf 6789122477532624715798) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1171591) (lf 3359063) (lf 7010591498306157215776) (lf 1171591)) (node (lf 1400875) (lf 981884780365135900) (lf 1400875) (lf 1400875)) (node (lf 14564335817) (lf 8265096207105371308084) (lf 14564335817) (lf 14564335817)) (node (lf 893027) (lf 5682272791614206427148) (lf 893027) (lf 893027))) (node (node (lf 927837190347636870) (lf 3441023) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 105015105904783) (lf 819754091852234782) (lf 105015105904783) (lf 105015105904783)) (node (lf 53331750412365) (lf 9298185936127558189114) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194609) (lf 6493929531958414721038) (lf 7584194609) (lf 7584194609))) (node (node (lf 3825410069) (lf 954858787440328750) (lf 3825410069) (lf 3825410069)) (node (lf 12416639127) (lf 1080983764853276702) (lf 12416639127) (lf 12416639127)) (node (lf 66526426882133) (lf 136355548954736) (lf 66526426882133) (lf 66526426882133)) (node (lf 14020088513050675347516) (lf 6936696429023057936404) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15033704600) (lf 16912449541) (lf 15033704600) (lf 15033704600)) (node (lf 69823216672815) (lf 8412526041208705155118) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510288929) (lf 8486529214475047567450) (lf 6510288929) (lf 6510288929)) (node (lf 3260709) (lf 8560081966206000955414) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1253509) (lf 3375457) (lf 7969930276531855818784) (lf 1253509)) (node (lf 1417261) (lf 16643981340) (lf 1417261) (lf 1417261)) (node (lf 14698537163) (lf 113261912113206) (lf 14698537163) (lf 14698537163)) (node (lf 130857723052202) (lf 6125039685380314759180) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 10805715085) (lf 1105948) (lf 10805715085) (lf 10805715085)) (node (lf 132503030849705) (lf 1144014369366392862) (lf 132503030849705) (lf 132503030849705)) (node (lf 132506252353743) (lf 116562057658446) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085498367650955440) (lf 7674539167076483022862) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1269787) (lf 1116991672560844852) (lf 1269787) (lf 1269787)) (node (lf 9150418326558640242840) (lf 1144052852273938462) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8265118743802991411352) (lf 9371909871923351961676) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 8389599329) (lf 7969786154746709934100) (lf 8389599329) (lf 8389599329))) (node (node (lf 88253503491431971867082756) (lf 1144026464464650316) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624713411) (lf 126455514972206) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132933) (lf 9298276031209849946212) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244337) (lf 7674566195271317061658) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 7674692296060883664922) (lf 1138821)) (node (lf 100617059360931) (lf 1117012563415990362) (lf 100617059360931) (lf 100617059360931)) (node (lf 1630279) (lf 9372062977818008420398) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 855785090914435128) (lf 1908841) (lf 1908841))) (node (node (lf 11476885643) (lf 3506539) (lf 8560118003799113007142) (lf 11476885643)) (node (lf 130304007577741) (lf 1080983764853276700) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 123157785346106) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484269) (lf 7674638245168773726220) (lf 16980484269) (lf 16980484269))) (node (node (lf 83418980732527781374738436) (lf 113258757996574) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 64324987297813) (lf 16912449566) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972369429) (lf 125358687682646) (lf 48933972369429) (lf 48933972369429)) (node (lf 2089209) (lf 6936804512115580141582) (lf 2089209) (lf 2089209))) (node (node (lf 33537319477261) (lf 13691314252) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064504365) (lf 125355869110316) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101239501) (lf 9371900865823608832078) (lf 15101239501) (lf 15101239501)) (node (lf 3326217) (lf 6493947550754970746902) (lf 3326217) (lf 3326217)))) (node (node (node (lf 172037) (lf 3457359) (lf 6789149504627947126816) (lf 172037)) (node (lf 7046832169) (lf 138546786844700) (lf 7046832169) (lf 7046832169)) (node (lf 5973286981) (lf 138550545711156) (lf 5973286981) (lf 5973286981)) (node (lf 132506789388457) (lf 5682263784414951669772) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1171471) (lf 3187075) (lf 7231979464182001549372) (lf 1171471)) (node (lf 34637770711055) (lf 1144008871808172062) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027448519) (lf 8265096210403906191418) (lf 14027448519) (lf 14027448519)) (node (lf 16175194319) (lf 5534689832924518449166) (lf 16175194319) (lf 16175194319))) (node (node (lf 84023517546404981246148614) (lf 963864887317676076) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930775) (lf 1026937269984591902) (lf 34638441930775) (lf 34638441930775)) (node (lf 1540278906820018198) (lf 136354475212896) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 66527500640313) (lf 6789095454835348815892) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 34636696838159) (lf 15033491552) (lf 34636696838159) (lf 34636696838159)) (node (lf 138551150198964) (lf 9298122878036193493036) (lf 138551150198964) (lf 138551150198964)) (node (lf 17114554583) (lf 9371954912317672259668) (lf 17114554583) (lf 17114554583)) (node (lf 3277079) (lf 7305631311597431685142) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598023) (lf 3490135) (lf 8560118000500578123808) (lf 598023)) (node (lf 3020251147) (lf 12482723868) (lf 3020251147) (lf 3020251147)) (node (lf 5302231115) (lf 9298122882434240004148) (lf 5302231115) (lf 5302231115)) (node (lf 909387) (lf 7969669056758351577100) (lf 909387) (lf 909387))) (node (node (lf 3288473615) (lf 3244417) (lf 3288473615) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 1080962874132037662) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843418185) (lf 9298276008120105762874) (lf 62127843418185) (lf 62127843418185)) (node (lf 7583965233) (lf 7231799294908138962958) (lf 7583965233) (lf 7583965233))) (node (node (lf 5973155865) (lf 1116988374025961518) (lf 5973155865) (lf 5973155865)) (node (lf 66524279136309) (lf 1135030259721961502) (lf 66524279136309) (lf 66524279136309)) (node (lf 103972048106303450790821912) (lf 139654620758136) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8523735103) (lf 7674566191972782178324) (lf 8523735103) (lf 8523735103))) (node (node (lf 1335331) (lf 17046741118) (lf 1335331) (lf 1335331)) (node (lf 140200551866551) (lf 7896026214343152943150) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843409) (lf 9150621008329054142554) (lf 1843409) (lf 1843409)) (node (lf 3227943) (lf 7010609507207108591638) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1384593) (lf 3375461) (lf 7231871364596804927524) (lf 1384593)) (node (lf 90671650296583557193433100) (lf 1035940071326973980) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679437) (lf 123157516910646) (lf 1679437) (lf 1679437)) (node (lf 7584194637) (lf 7010483400919983849484) (lf 7584194637) (lf 7584194637))) (node (node (lf 14027071633) (lf 116557292929052) (lf 14027071633) (lf 14027071633)) (node (lf 797232803100295312) (lf 963872580610506782) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123709085556881) (lf 126457662455886) (lf 123709085556881) (lf 123709085556881)) (node (lf 958515) (lf 6789122473134578204686) (lf 958515) (lf 958515))) (node (node (lf 50031738740763) (lf 981884783385329718) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576115755) (lf 6862999537914772619308) (lf 34638576115755) (lf 34638576115755)) (node (lf 9150593986187708924056) (lf 9371927886321861476428) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 1729451534465302640) (lf 7969822183543728963604) (lf 1729451534465302640) (lf 1729451534465302640))) (node (node (lf 125905424130211) (lf 981901276059746388) (lf 125905424130211) (lf 125905424130211)) (node (lf 42336097181763) (lf 139649654702126) (lf 42336097181763) (lf 42336097181763)) (node (lf 129757943210148) (lf 9298276032309361573990) (lf 129757943210148) (lf 129757943210148)) (node (lf 3375413) (lf 7010501423015074758682) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 7674701303260138422298) (lf 1138823)) (node (lf 8486322021408760414342) (lf 1080987063388209157) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127007486173379) (lf 8855274923874838855732) (lf 127007486173379) (lf 127007486173379)) (node (lf 66528037642341) (lf 1044942873944719428) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42333143932939) (lf 3359091) (lf 7674674293757002055728) (lf 42333143932939)) (node (lf 130304812884109) (lf 1080989262411497500) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906480325) (lf 136351925076026) (lf 15906480325) (lf 15906480325)) (node (lf 7584211047) (lf 7010591487311040937996) (lf 7584211047) (lf 7584211047))) (node (node (lf 117108257235091) (lf 126452897726494) (lf 117108257235091) (lf 117108257235091)) (node (lf 93091568025198314593222676) (lf 1008918473160097822) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308434414017740820) (lf 138552827412566) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2089191) (lf 7969849201842958352398) (lf 2089191) (lf 2089191))) (node (node (lf 10478020867438799962124) (lf 14227767301) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 68723570860077) (lf 138550008840236) (lf 68723570860077) (lf 68723570860077)) (node (lf 123159933780172) (lf 9371972923417646891086) (lf 123159933780172) (lf 123159933780172)) (node (lf 3260685) (lf 7231817313704694988822) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1220741) (lf 3260753) (lf 6789194540624220913696) (lf 1220741)) (node (lf 12416524455) (lf 1135001672419213340) (lf 12416524455) (lf 12416524455)) (node (lf 7047159881) (lf 8265060178308352278580) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803241) (lf 6493920523659648335884) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 81605370723237347941498886) (lf 3416479) (lf 7674728344649111994430) (lf 81605370723237347941498886)) (node (lf 105015240155307) (lf 11677319198) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027448463) (lf 8265105217603160948794) (lf 14027448463) (lf 14027448463)) (node (lf 16040911023) (lf 6789068429939049660430) (lf 16040911023) (lf 16040911023))) (node (node (lf 963870386017198214) (lf 1026915281966759980) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 11437260579666835947558) (lf 1144030862041055262) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 14564384967) (lf 131956697071716) (lf 14564384967) (lf 14564384967)) (node (lf 16711884985) (lf 7305604288900155785236) (lf 16711884985) (lf 16711884985))) (node (node (lf 10551816850382935736334) (lf 15436128358) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564735) (lf 9371927868729675431980) (lf 1564735) (lf 1564735)) (node (lf 123159933796558) (lf 9372062998708729348180) (lf 123159933796558) (lf 123159933796558)) (node (lf 3522845) (lf 6125057705276382412822) (lf 3522845) (lf 3522845)))) (node (node (node (lf 598057) (lf 3277145) (lf 7969840204539308245024) (lf 598057)) (node (lf 12550774955) (lf 13825064988) (lf 12550774955) (lf 12550774955)) (node (lf 6107553867) (lf 8855446060660679245876) (lf 6107553867) (lf 6107553867)) (node (lf 614443) (lf 6789095450437302304780) (lf 614443) (lf 614443))) (node (node (lf 5435957261) (lf 95666437472284) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 837769590141796382) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 119860458373196) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507057856721) (lf 5903651735997144842254) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14563877015) (lf 12080685108) (lf 14563877015) (lf 14563877015)) (node (lf 11511308765289750265880) (lf 1135032458745249822) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136903762043093) (lf 9371873843126332932172) (lf 136903762043093) (lf 136903762043093)) (node (lf 17114718399) (lf 6789140490831622602772) (lf 17114718399) (lf 17114718399))) (node (node (lf 11476967587) (lf 954875280248963148) (lf 11476967587) (lf 11476967587)) (node (lf 1144019321196298414) (lf 9297996778346138517550) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15101272273) (lf 9372081016405773746266) (lf 15101272273) (lf 15101272273)) (node (lf 3457325) (lf 8560226081394077073430) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646761) (lf 3506533) (lf 8560081973902582349860) (lf 1646761)) (node (lf 90673421238059478307602444) (lf 1080977167783411740) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249124497688531386436) (lf 136351656640566) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315693613) (lf 7969714092754625363980) (lf 7315693613) (lf 7315693613))) (node (node (lf 1543675923) (lf 123154228576284) (lf 1543675923) (lf 1543675923)) (node (lf 1080961229026295952) (lf 1135009369000722462) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8855446076609906966728) (lf 139651802185806) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 679987) (lf 7305631307199385174030) (lf 679987) (lf 679987))) (node (node (lf 119857170497674) (lf 1116992772206690358) (lf 119857170497674) (lf 119857170497674)) (node (lf 94905178115550791936065562) (lf 9371756731943835041836) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1558312547386998810) (lf 9371972922318135263308) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3227907) (lf 7969840197942238478356) (lf 3227907) (lf 3227907))) (node (node (lf 125905692598437) (lf 1080980467727859796) (lf 125905692598437) (lf 125905692598437)) (node (lf 55530505183301) (lf 9371864819434403758126) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 9372081032898448162936) (lf 1892455) (lf 1892455)) (node (lf 3522869) (lf 6789194537325686030362) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204363) (lf 3375437) (lf 7969930273233320935450) (lf 1204363)) (node (lf 2751782949) (lf 1144046255808168048) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489772093574) (lf 116560312827956) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132506789404901) (lf 5903597691702104670220) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 80999653353768227677749252) (lf 3506547) (lf 7305793455477668479024) (lf 80999653353768227677749252)) (node (lf 8707709976289488486540) (lf 1117024657037197340) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 7822338323837052616762) (lf 1695823) (lf 1695823)) (node (lf 8523735143) (lf 7010609501709550452748) (lf 8523735143) (lf 8523735143))) (node (node (lf 954846693886673028) (lf 139647037456414) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103915996881045) (lf 1135019264605519902) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307415701) (lf 126458467762266) (lf 119311307415701) (lf 119311307415701)) (node (lf 1892535) (lf 5903633724897170210836) (lf 1892535) (lf 1892535))) (node (node (lf 18144022454287) (lf 14362402902) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570810909) (lf 9150503889449974857772) (lf 68723570810909) (lf 68723570810909)) (node (lf 138553499222220) (lf 9372062995410194464846) (lf 138553499222220) (lf 138553499222220)) (node (lf 3244303) (lf 8559982887014198624278) (lf 3244303) (lf 3244303)))) (node (node (node (lf 122887) (lf 3424597) (lf 7674638256163890004000) (lf 122887)) (node (lf 15637749925) (lf 12080021532) (lf 15637749925) (lf 15637749925)) (node (lf 15638012103) (lf 8265069185507607035956) (lf 15638012103) (lf 15638012103)) (node (lf 9150634525732254580904) (lf 7231790286609372577804) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 783705509597364358) (lf 3539325) (lf 7969930296323065118788) (lf 783705509597364358)) (node (lf 105015240155279) (lf 1035923578652311582) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040714383) (lf 8855419042361449857082) (lf 16040714383) (lf 16040714383)) (node (lf 9372026984762097385646) (lf 7969660050658608447502) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2214797335) (lf 1135001673023848492) (lf 2214797335) (lf 2214797335)) (node (lf 105015777091751) (lf 1117010363385823262) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430036119) (lf 131956831289446) (lf 14430036119) (lf 14430036119)) (node (lf 1040507) (lf 6051252713483388846100) (lf 1040507) (lf 1040507))) (node (node (lf 53328528793629) (lf 16107233392) (lf 53328528793629) (lf 53328528793629)) (node (lf 34638576082975) (lf 9372062976718496792620) (lf 34638576082975) (lf 34638576082975)) (node (lf 139652608213198) (lf 9298239994716249522262) (lf 139652608213198) (lf 139652608213198)) (node (lf 3277089) (lf 7305658333195195957270) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1253511) (lf 3473755) (lf 7674701306558673305632) (lf 1253511)) (node (lf 11745452171) (lf 15033171996) (lf 11745452171) (lf 11745452171)) (node (lf 13758980291) (lf 102266795671606) (lf 13758980291) (lf 13758980291)) (node (lf 1941675) (lf 7674539165976971395084) (lf 1941675) (lf 1941675))) (node (node (lf 9731956877) (lf 100064618266652) (lf 9731956877) (lf 9731956877)) (node (lf 11216124826914795094032) (lf 963870381587218462) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709085573325) (lf 131955086458956) (lf 123709085573325) (lf 123709085573325)) (node (lf 1085498367919587536) (lf 6936669404126758780942) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12416458905) (lf 981883683739484212) (lf 12416458905) (lf 12416458905)) (node (lf 136901614280857) (lf 1135039055815114782) (lf 136901614280857) (lf 136901614280857)) (node (lf 123709622493337) (lf 9371900864724097204300) (lf 123709622493337) (lf 123709622493337)) (node (lf 8523817073) (lf 6789194534027151147028) (lf 8523817073) (lf 8523817073))) (node (node (lf 55528357404707) (lf 1026932874152804428) (lf 55528357404707) (lf 55528357404707)) (node (lf 1144019321196298414) (lf 117659421818926) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 57731139018789) (lf 9372063005305799114848) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457327) (lf 6936696432321592819738) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1812062219) (lf 3457383) (lf 7969930278730879074340) (lf 1812062219)) (node (lf 103915460059301) (lf 1080980466318344220) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124497688531337228) (lf 8043744286519220420662) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16175177957) (lf 7010501415318493364236) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403094675) (lf 139647037456412) (lf 10403094675) (lf 10403094675)) (node (lf 3557187603) (lf 14227767326) (lf 3557187603) (lf 3557187603)) (node (lf 8855446076609906933904) (lf 125358553464916) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8121131093) (lf 6936723447322287325198) (lf 8121131093) (lf 8121131093))) (node (node (lf 18143888236565) (lf 12483354682) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916399583387) (lf 8264979109117012951084) (lf 103916399583387) (lf 103916399583387)) (node (lf 1794203) (lf 9372026965513663807564) (lf 1794203) (lf 1794203)) (node (lf 3514795) (lf 7969849205141493235732) (lf 3514795) (lf 3514795))) (node (node (lf 8412526037914533249156) (lf 981902375437156438) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840311491) (lf 7896161322331974303790) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208364209366475784230) (lf 828740403405979662) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3473719) (lf 7969786158045244817434) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 286739) (lf 3277113) (lf 7969822186842263846938) (lf 286739)) (node (lf 88858040197222780681601030) (lf 1080983766262743130) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670170696942895236) (lf 9150548926545760272430) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108608413863) (lf 972862188551864346) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403045515) (lf 3391851) (lf 6936804525309719674918) (lf 10403045515)) (node (lf 130304007577765) (lf 1135024762163740700) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980237) (lf 116560715481146) (lf 13758980237) (lf 13758980237)) (node (lf 15906676941) (lf 6789194529629104635916) (lf 15906676941) (lf 15906676941))) (node (node (lf 29139004497941) (lf 245765) (lf 29139004497941) (lf 29139004497941)) (node (lf 29140480991253) (lf 15435874334) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107619411) (lf 139652204838996) (lf 6107619411) (lf 6107619411)) (node (lf 7852564565) (lf 7010555459613533536270) (lf 7852564565) (lf 7852564565))) (node (node (lf 33537051025421) (lf 1080966174076698682) (lf 33537051025421) (lf 33537051025421)) (node (lf 103366643761306) (lf 117659287601196) (lf 103366643761306) (lf 103366643761306)) (node (lf 14698586317) (lf 8486457150283939741774) (lf 14698586317) (lf 14698586317)) (node (lf 3227913) (lf 8560262109091584475156) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597603) (lf 3359055) (lf 6936714450018637217824) (lf 1597603)) (node (lf 3825541157) (lf 123151745007644) (lf 3825541157) (lf 3825541157)) (node (lf 5973286983) (lf 126455917625396) (lf 5973286983) (lf 5973286983)) (node (lf 136904835915945) (lf 7305550241306580729868) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7527046280383705464964) (lf 3473785) (lf 7969849224932702535736) (lf 7527046280383705464964)) (node (lf 26941189316623) (lf 1008900880973791262) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300615) (lf 9371864826031473524794) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449731119) (lf 7969849200743446724620) (lf 7449731119) (lf 7449731119))) (node (node (lf 47832447049751) (lf 918828890909671468) (lf 47832447049751) (lf 47832447049751)) (node (lf 846777897163456660) (lf 1144027563506122782) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1540279456911474758) (lf 125359358771296) (lf 1540279456911474758) (lf 1540279456911474758)) (node (lf 8121032793) (lf 5903651739295679725588) (lf 8121032793) (lf 8121032793))) (node (node (lf 17044242358287) (lf 15033171973) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100905971885) (lf 8265096202707324796972) (lf 139100905971885) (lf 139100905971885)) (node (lf 17114603735) (lf 8855419056655101018196) (lf 17114603735) (lf 17114603735)) (node (lf 3162391) (lf 6936696430122569564182) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1237127) (lf 3408215) (lf 7305739403486046912544) (lf 1237127)) (node (lf 3154485291) (lf 1116992771199516700) (lf 3154485291) (lf 3154485291)) (node (lf 15638077641) (lf 8412670159695316156468) (lf 15638077641) (lf 15638077641)) (node (lf 893003) (lf 5903633720499123699724) (lf 893003) (lf 893003))) (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (node (lf 131404458745999) (lf 12080021534) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843434573) (lf 9371972912422530613306) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584161873) (lf 6789077437138304417806) (lf 7584161873) (lf 7584161873))) (node (node (lf 5972893717) (lf 981880385204600878) (lf 5972893717) (lf 5972893717)) (node (lf 12282290327) (lf 1117012562409111582) (lf 12282290327) (lf 12282290327)) (node (lf 66526963769431) (lf 138554572243056) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980484285) (lf 7010483405318030360596) (lf 16980484285) (lf 16980484285))) (node (node (lf 15033704592) (lf 16912523388) (lf 15033704592) (lf 15033704592)) (node (lf 69823216672799) (lf 9150395804158429397038) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510223393) (lf 8855464095949909688410) (lf 6510223393) (lf 6510223393)) (node (lf 3309861) (lf 6936804516513626652694) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1384581) (lf 3440993) (lf 8560226086891635212320) (lf 1384581)) (node (lf 24741897609229) (lf 16912449564) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893197963) (lf 116560447045686) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 6493974566855176880140) (lf 1941613) (lf 1941613))) (node (node (lf 11879456909) (lf 112159112134684) (lf 11879456909) (lf 11879456909)) (node (lf 132503030849681) (lf 12482723870) (lf 132503030849681) (lf 132503030849681)) (node (lf 132505178595473) (lf 117661569302606) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085497268139327664) (lf 7969687072256372719630) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 32437673631771) (lf 12214902838) (lf 32437673631771) (lf 32437673631771)) (node (lf 1116994424628641944) (lf 6641611587432091074604) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 9150593986187843240088) (lf 8855419052257054507084) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 8389533793) (lf 8560081965106489327636) (lf 8389533793) (lf 8389533793))) (node (node (lf 88255274378863047984037892) (lf 1144026464598868044) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624729795) (lf 131953073193006) (lf 13624729795) (lf 13624729795)) (node (lf 130307766132901) (lf 9372063007504822370404) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260721) (lf 7969714100451206758426) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 7969840201240773361690) (lf 1204357)) (node (lf 127005338427555) (lf 1144034161180262490) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630151012419) (lf 100067638165556) (lf 56630151012419) (lf 56630151012419)) (node (lf 62129454243941) (lf 972878681226281016) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13624369291) (lf 3539307) (lf 7010609516003201613862) (lf 13624369291)) (node (lf 103915460010125) (lf 1117012562409111580) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906513101) (lf 125356808634426) (lf 15906513101) (lf 15906513101)) (node (lf 15906480301) (lf 7969786150348663422988) (lf 15906480301) (lf 15906480301))) (node (node (lf 83418980840614172431630340) (lf 117656804573214) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337380) (lf 17046683678) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 126458199326806) (lf 48933972254741) (lf 48933972254741)) (node (lf 2040039) (lf 7010591488410552565774) (lf 2040039) (lf 2040039))) (node (node (lf 33537050976269) (lf 13825064965) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504349) (lf 126455380754476) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980386005) (lf 8855401038958056620110) (lf 16980386005) (lf 16980386005)) (node (lf 3178765) (lf 6789095455934860443670) (lf 3178765) (lf 3178765)))) (node (node (node (lf 303109) (lf 3490127) (lf 7010510433512864399392) (lf 303109)) (node (lf 7046897705) (lf 139646432690204) (lf 7046897705) (lf 7046897705)) (node (lf 7047028805) (lf 139650057355316) (lf 7047028805) (lf 7047028805)) (node (lf 136904835899593) (lf 5903624713299868942348) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 43433863667727) (lf 3219847) (lf 7674701321951836094524) (lf 43433863667727)) (node (lf 91277957943850287122169894) (lf 810743593928343582) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405666967751) (lf 8412670162993851039802) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194287) (lf 5682263785514463297550) (lf 16175194287) (lf 16175194287))) (node (node (lf 819738705199775878) (lf 981879285692973100) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 31339772698647) (lf 1080980466318344222) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384967) (lf 138553498501216) (lf 14564384967) (lf 14564384967)) (node (lf 13872496542763149099064) (lf 6936669407425293664276) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10551816850933027127318) (lf 15301640197) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 138551150198956) (lf 9371909854331165917228) (lf 138551150198956) (lf 138551150198956)) (node (lf 17114554575) (lf 9371981933915436531796) (lf 17114554575) (lf 17114554575)) (node (lf 3375389) (lf 7674566193072293806102) (lf 3375389) (lf 3375389)))) (node (node (node (lf 598021) (lf 3539287) (lf 7010609512704666730528) (lf 598021)) (node (lf 3959808043) (lf 1008908577555300380) (lf 3959808043) (lf 3959808043)) (node (lf 5167996995) (lf 8486484157588052852788) (lf 5167996995) (lf 5167996995)) (node (lf 909355) (lf 5903651734897633214476) (lf 909355) (lf 909355))) (node (node (lf 5435957263) (lf 3342721) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715651726) (lf 1116991671687872542) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192781) (lf 113263388508236) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192074449) (lf 7305586271203111387150) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10268893333) (lf 1144009971790233646) (lf 10268893333) (lf 10268893333)) (node (lf 66524279136281) (lf 1035953265466703902) (lf 66524279136281) (lf 66524279136281)) (node (lf 103972048137830297584074776) (lf 139654889193596) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1720444884832075838) (lf 7969714097152671875092) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 2617548835) (lf 17046683655) (lf 2617548835) (lf 2617548835)) (node (lf 140200551866543) (lf 8264961095818015064110) (lf 140200551866543) (lf 140200551866543)) (node (lf 1843361) (lf 9298239996915272777818) (lf 1843361) (lf 1843361)) (node (lf 3260711) (lf 7674701301061115166742) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1646737) (lf 3391845) (lf 6789194542823244169252) (lf 1646737)) (node (lf 90673421238059478307651620) (lf 1117004865827602460) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388872717) (lf 125356540198966) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194605) (lf 7231844329804901122060) (lf 7584194605) (lf 7584194605))) (node (node (lf 14027202705) (lf 117656670355484) (lf 14027202705) (lf 14027202705)) (node (lf 1080961229026328744) (lf 1008908577555300382) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 132505178579089) (lf 131955220676686) (lf 132505178579089) (lf 132505178579089)) (node (lf 1007667) (lf 6936696425724523053070) (lf 1007667) (lf 1007667))) (node (node (lf 120409073868947) (lf 1008906381149601846) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550665770) (lf 98967589650476) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1794139) (lf 8855446073854818779212) (lf 1794139) (lf 1794139)) (node (lf 1729451534465302624) (lf 8560117993903508357140) (lf 1729451534465302624) (lf 1729451534465302624))) (node (node (lf 99517413499043) (lf 1008922873689800788) (lf 99517413499043) (lf 99517413499043)) (node (lf 55530236715075) (lf 7822338317239982850094) (lf 55530236715075) (lf 55530236715075)) (node (lf 1062977070777794724) (lf 9372063008604333998182) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3424565) (lf 6789149501329412243482) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 7969849208440028119066) (lf 1204359)) (node (lf 8486322024707362447494) (lf 1080987064797626464) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7896134315035445444742) (lf 9297996781644673400884) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500738633) (lf 5460875833932270125068) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 24740957921293) (lf 3391859) (lf 7969822198936891752496) (lf 24740957921293)) (node (lf 6936768500368374268044) (lf 1135032458745249820) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758931085) (lf 138550948364346) (lf 13758931085) (lf 13758931085)) (node (lf 8523751535) (lf 7674674273965792755724) (lf 8523751535) (lf 8523751535))) (node (node (lf 117110136283283) (lf 136348502523934) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447589) (lf 1026932871938015262) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308436063486509076) (lf 139652339056726) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2089175) (lf 7674728318260832927758) (lf 2089175) (lf 2089175))) (node (node (lf 10478020865789331144716) (lf 14228168788) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 68723570860061) (lf 139649520484396) (lf 68723570860061) (lf 68723570860061)) (node (lf 138553499271380) (lf 9371981930616901648462) (lf 138553499271380) (lf 138553499271380)) (node (lf 3293453) (lf 7305604289999667413014) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1351813) (lf 3342673) (lf 6936768493214165762080) (lf 1351813)) (node (lf 15637749927) (lf 11677319196) (lf 15637749927) (lf 15637749927)) (node (lf 13490512069) (lf 8855355988668131672116) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579048063176) (lf 6789068428839538032652) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 96216999387275) (lf 3441021) (lf 7969930293024530235454) (lf 96216999387275)) (node (lf 97318524510351) (lf 918829986595848222) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893198023) (lf 8855401027962940342330) (lf 13893198023) (lf 13893198023)) (node (lf 17114718415) (lf 6936642382528994508814) (lf 17114718415) (lf 17114718415))) (node (node (lf 963870385950048390) (lf 1035922481355735084) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11437260579666835947542) (lf 1026938369496236062) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 119311441649815) (lf 136354743648356) (lf 119311441649815) (lf 119311441649815)) (node (lf 136904835801273) (lf 7674539170375017906196) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1318945) (lf 15436144742) (lf 1318945) (lf 1318945)) (node (lf 34638576148527) (lf 8855473077860397006892) (lf 34638576148527) (lf 34638576148527)) (node (lf 139653010899158) (lf 9150566962934502342742) (lf 139653010899158) (lf 139653010899158)) (node (lf 3490079) (lf 7305649325995941199894) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79791760605869320014184452) (lf 3359067) (lf 8560136014899087638560) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 14227767324) (lf 11611234443) (lf 11611234443)) (node (lf 6107521091) (lf 9371972909123995729972) (lf 6107521091) (lf 6107521091)) (node (lf 109412288176133264657432618) (lf 6936669403027247153164) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3288604689) (lf 95666571690012) (lf 3288604689) (lf 3288604689)) (node (lf 26941189365777) (lf 12214255646) (lf 26941189365777) (lf 26941189365777)) (node (lf 101553901350691461298487312) (lf 123158993305676) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507057856689) (lf 6125012664882062114830) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10805780629) (lf 918833288956182580) (lf 10805780629) (lf 10805780629)) (node (lf 11511308765289616048152) (lf 1144039658134208542) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 119311441764505) (lf 7896161338824648720460) (lf 119311441764505) (lf 119311441764505)) (node (lf 8523849849) (lf 6936714443421567451156) (lf 8523849849) (lf 8523849849))) (node (node (lf 11476983971) (lf 963882479369502796) (lf 11476983971) (lf 11476983971)) (node (lf 139650796044470) (lf 112161863598126) (lf 139650796044470) (lf 139650796044470)) (node (lf 827491) (lf 9150666047623862812768) (lf 827491) (lf 827491)) (node (lf 3506477) (lf 6125039693076896153626) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7379454317793767374980) (lf 3359079) (lf 8560118002699601379364) (lf 7379454317793767374980)) (node (lf 97318390292645) (lf 1117005965339246620) (lf 97318390292645) (lf 97318390292645)) (node (lf 12248998395249496195084) (lf 138550679928886) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8389501005) (lf 8560009903114404757516) (lf 8389501005) (lf 8389501005))) (node (node (lf 3422724115) (lf 125353251864604) (lf 3422724115) (lf 3422724115)) (node (lf 1080961228892078224) (lf 1144016568389681182) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8265082710607389065360) (lf 117661971955796) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13651140117477859147826) (lf 7674566188674247294990) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 119859250946194) (lf 1144014369970962486) (lf 119859250946194) (lf 119859250946194)) (node (lf 94905178124557991190806554) (lf 100067101294636) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12765696388194831515674) (lf 9371981929517390020684) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293443) (lf 8560136008302017871892) (lf 3293443) (lf 3293443))) (node (node (lf 125906229502117) (lf 1117009264746889300) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 8265069182209072152622) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 666609717308719116) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359031) (lf 6936768489915630878746) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335435) (lf 3440973) (lf 8560226083593100328986) (lf 1335435)) (node (lf 3288670247) (lf 1144050653720461432) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489704943750) (lf 117659824472116) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835916005) (lf 6124958620587021942796) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 81000834017446539126980612) (lf 3539315) (lf 8560172052492199690288) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 1144052852273938460) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523106831) (lf 8265060181606887161914) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927759) (lf 7674692288364302270476) (lf 7449927759) (lf 7449927759))) (node (node (lf 7822230218758660702340) (lf 810742499852582956) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103366442524836) (lf 1144026463994478622) (lf 103366442524836) (lf 103366442524836)) (node (lf 14295802005) (lf 131956025983066) (lf 14295802005) (lf 14295802005)) (node (lf 1761463) (lf 6789077440436839301140) (lf 1761463) (lf 1761463))) (node (node (lf 34636831121435) (lf 14630469637) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570745373) (lf 9371864818334892130348) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101288663) (lf 8043744303011894837332) (lf 15101288663) (lf 15101288663)) (node (lf 3195157) (lf 6051252714582900473878) (lf 3195157) (lf 3195157)))) (node (node (node (lf 188423) (lf 3473749) (lf 7969786161343779700768) (lf 188423)) (node (lf 12416589993) (lf 1035926877187244060) (lf 12416589993) (lf 12416589993)) (node (lf 14027399365) (lf 8855364995867386429492) (lf 14027399365) (lf 14027399365)) (node (lf 9150666052579047833768) (lf 7674512144379207122956) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 927820697673220230) (lf 3359103) (lf 8560226106682844512324) (lf 927820697673220230)) (node (lf 131404458762415) (lf 1080959575597105182) (lf 131404458762415) (lf 131404458762415)) (node (lf 8781587041621250719886) (lf 9298140900131284402234) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1974385) (lf 5682272792713718054926) (lf 1974385) (lf 1974385))) (node (node (lf 3825410071) (lf 1144008872412823596) (lf 3825410071) (lf 3825410071)) (node (lf 105015777091735) (lf 1135024762163740702) (lf 105015777091735) (lf 105015777091735)) (node (lf 1761431) (lf 136354877866086) (lf 1761431) (lf 1761431)) (node (lf 1007707) (lf 6125039689778361270292) (lf 1007707) (lf 1007707))) (node (node (lf 10625756950164884619280) (lf 16643981317) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 69823216705583) (lf 9372080991117006307372) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843297) (lf 9298276023513268551766) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 6789194535126662774806) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1384583) (lf 3490139) (lf 7969849211738563002400) (lf 1384583)) (node (lf 12550758563) (lf 15301640220) (lf 12550758563) (lf 12550758563)) (node (lf 14698520779) (lf 8264979114614571089974) (lf 14698520779) (lf 14698520779)) (node (lf 1958091) (lf 7969687071156861091852) (lf 1958091) (lf 1958091))) (node (node (lf 10805715087) (lf 102258473926661) (lf 10805715087) (lf 10805715087)) (node (lf 11216124826914660876304) (lf 1008906378532012062) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132505178595533) (lf 136353133035596) (lf 132505178595533) (lf 132505178595533)) (node (lf 1085498367919587504) (lf 7010456380421731205134) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14563942553) (lf 1008905281503756340) (lf 14563942553) (lf 14563942553)) (node (lf 833265998702641304) (lf 1144046255204073502) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 136903762026697) (lf 8855401037858544992332) (lf 136903762026697) (lf 136903762026697)) (node (lf 8523817057) (lf 6936768486617095995412) (lf 8523817057) (lf 8523817057))) (node (node (lf 29140078370853) (lf 1080976069681348684) (lf 29140078370853) (lf 29140078370853)) (node (lf 1597507) (lf 119858445107246) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280644) (lf 9372081019704308629600) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522863) (lf 7010483408616565243930) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9597722763) (lf 3506535) (lf 8560226089090658467876) (lf 9597722763)) (node (lf 95119232770189) (lf 1117009263874179100) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 9298122883533751631926) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980517101) (lf 7231862344203410636812) (lf 16980517101) (lf 16980517101))) (node (node (lf 10403111059) (lf 94567060045854) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 14362001438) (lf 3959873587) (lf 3959873587)) (node (lf 8855446076609772716176) (lf 126458065109076) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8121131061) (lf 7010510423617259749390) (lf 8121131061) (lf 8121131061))) (node (node (lf 18143888236557) (lf 918836583665713157) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911211163) (lf 9297996777246626889772) (lf 105015911211163) (lf 105015911211163)) (node (lf 14698504347) (lf 9298276018015710412876) (lf 14698504347) (lf 14698504347)) (node (lf 3547567) (lf 7969876226739257507860) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113556504708) (lf 1080981567239487574) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 8855392014166615818286) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407277777095) (lf 720657310883774484) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522871) (lf 8560081968405024210970) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 548899) (lf 3359035) (lf 7010609509406131847194) (lf 548899)) (node (lf 88859811084653856798556166) (lf 1080983764853276679) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172895966150788) (lf 9150566940944269787182) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 972865487086747680) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 3441003) (lf 7010591501604692099110) (lf 11476787339)) (node (lf 103915728511117) (lf 1008926169741606940) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027432133) (lf 117660227125306) (lf 14027432133) (lf 14027432133)) (node (lf 15906676909) (lf 6936768482219049484300) (lf 15906676909) (lf 15906676909))) (node (node (lf 46732801187861) (lf 1089566) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638464533) (lf 16107044894) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107586627) (lf 119861129461846) (lf 6107586627) (lf 6107586627)) (node (lf 7852564533) (lf 7674638246268285353998) (lf 7852564533) (lf 7852564533))) (node (node (lf 18143888187405) (lf 13690830853) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466155389082) (lf 119858310889516) (lf 104466155389082) (lf 104466155389082)) (node (lf 16980336853) (lf 8855392031758801862734) (lf 16980336853) (lf 16980336853)) (node (lf 3260681) (lf 5903651740395191353366) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 7010501426313609642016) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 131948911771676) (lf 7046766629) (lf 7046766629)) (node (lf 7047028807) (lf 131953475846196) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803301) (lf 7674485122781442850828) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 918828891447050372) (lf 3506553) (lf 7969930289725995352120) (lf 918828891447050372)) (node (lf 34637904994319) (lf 1116987273641295902) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027448523) (lf 8265069188806141919290) (lf 14027448523) (lf 14027448523)) (node (lf 16175194343) (lf 7969930265536739541004) (lf 16175194343) (lf 16175194343))) (node (node (lf 84022336846697872777953286) (lf 954857687928700972) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499191) (lf 963886874261880862) (lf 1499191) (lf 1499191)) (node (lf 1540279456911474710) (lf 126458870415456) (lf 1540279456911474710) (lf 1540279456911474710)) (node (lf 8121032761) (lf 6125012668180596998164) (lf 8121032761) (lf 8121032761))) (node (node (lf 34636696870935) (lf 15033475168) (lf 34636696870935) (lf 34636696870935)) (node (lf 103916332548268) (lf 9150539918246993887276) (lf 103916332548268) (lf 103916332548268)) (node (lf 17114603727) (lf 8412724220483030745172) (lf 17114603727) (lf 17114603727)) (node (lf 3211543) (lf 7010483406417541988374) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1368199) (lf 3424599) (lf 7674674284960909033504) (lf 1368199)) (node (lf 3020251171) (lf 1135007169977434140) (lf 3020251171) (lf 3020251171)) (node (lf 15638143177) (lf 8855392017465150701620) (lf 15638143177) (lf 15638143177)) (node (lf 892971) (lf 6124994649384040972300) (lf 892971) (lf 892971))) (node (node (lf 1140973581) (lf 3506559) (lf 1140973581) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 918833285130780702) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523155985) (lf 9298239979323086733370) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584161841) (lf 6936651389728249266190) (lf 7584161841) (lf 7584161841))) (node (node (lf 3825475609) (lf 1008901982968873006) (lf 3825475609) (lf 3825475609)) (node (lf 855785096552431766) (lf 1135026961187029022) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 66526963769429) (lf 139654083887216) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980476092) (lf 7231844334202947633172) (lf 16980476092) (lf 16980476092))) (node (node (lf 123156108083344) (lf 16912539772) (lf 123156108083344) (lf 123156108083344)) (node (lf 69823216607263) (lf 100067235512366) (lf 69823216607263) (lf 69823216607263)) (node (lf 1585320401054597152) (lf 9298185953719744233562) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162407) (lf 7010591492808599076886) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646725) (lf 3490145) (lf 6789149506826970382372) (lf 1646725)) (node (lf 26941055082509) (lf 17046683676) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504387) (lf 117659958689846) (lf 14698504387) (lf 14698504387)) (node (lf 7584194661) (lf 6789122472035066576908) (lf 7584194661) (lf 7584194661))) (node (node (lf 14026940557) (lf 113258757996572) (lf 14026940557) (lf 14026940557)) (node (lf 132503030833321) (lf 918836583665713182) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178579145) (lf 119860592590926) (lf 132505178579145) (lf 132505178579145)) (node (lf 958563) (lf 6125039686479826386958) (lf 958563) (lf 958563))) (node (node (lf 50029859676187) (lf 918834388602028086) (lf 50029859676187) (lf 50029859676187)) (node (lf 1116994424494424216) (lf 95669054717996) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9150562459341049888920) (lf 9150566957436944203852) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 8121098337) (lf 6936804515414115024916) (lf 8121098337) (lf 8121098337))) (node (node (lf 88255274414891845003001860) (lf 963886877550231636) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 111063963566275) (lf 136351119769646) (lf 111063963566275) (lf 111063963566275)) (node (lf 128108474179749) (lf 9372081021903331885156) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309873) (lf 8560009910810986151962) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 8560136011600552755226) (lf 1335429)) (node (lf 6715398561535624495238) (lf 1026943869269082208) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 56630687948871) (lf 102266661453876) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755045) (lf 972878682836893752) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 7969849215037097885734) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 1135026961187029020) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027432077) (lf 126456320278586) (lf 14027432077) (lf 14027432077)) (node (lf 9298240007367613317292) (lf 8560081960708442816524) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 83418980840616371656237060) (lf 119855827861534) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93091568025198314593337364) (lf 954875276826345502) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308436063486623812) (lf 131955757547606) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2040023) (lf 7969822180245194080270) (lf 2040023) (lf 2040023))) (node (node (lf 10477894764999764770828) (lf 13825515598) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 68723570860085) (lf 131952938975276) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980385997) (lf 9371909873022863589454) (lf 16980385997) (lf 16980385997)) (node (lf 3195149) (lf 6936669408524805292054) (lf 3195149) (lf 3195149)))) (node (node (node (lf 565253) (lf 3178833) (lf 7674593220167616217120) (lf 565253)) (node (lf 11342766245) (lf 11543085084) (lf 11342766245) (lf 11342766245)) (node (lf 5973352521) (lf 7600977391653600460852) (lf 5973352521) (lf 5973352521)) (node (lf 136904835899561) (lf 6051198665889813790732) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 81604190059559036492267526) (lf 3375485) (lf 7674728343549600366652) (lf 81604190059559036492267526)) (node (lf 91277957943850287122137102) (lf 819750793317302302) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858267791) (lf 9371900854828492554298) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718439) (lf 5903624714399380570126) (lf 17114718439) (lf 17114718439))) (node (node (lf 963853893275631750) (lf 981879285827190828) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 30239992635415) (lf 1117009263874179102) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777879) (lf 139653010145376) (lf 1777879) (lf 1777879)) (node (lf 16712016089) (lf 7010456383720266088468) (lf 16712016089) (lf 16712016089))) (node (node (lf 10551816850933027127310) (lf 15301910628) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1135011022429913260) (lf 8486484153190006341676) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 17114521807) (lf 9150666041026793046100) (lf 17114521807) (lf 17114521807)) (node (lf 3440925) (lf 7969714098252183502870) (lf 3440925) (lf 3440925)))) (node (node (node (lf 598033) (lf 3178841) (lf 7231970441589584003104) (lf 598033)) (node (lf 11745468587) (lf 1135009369000722460) (lf 11745468587) (lf 11745468587)) (node (lf 6107537483) (lf 9298140896832749518900) (lf 6107537483) (lf 6107537483)) (node (lf 811083) (lf 6125012663782550487052) (lf 811083) (lf 811083))) (node (node (lf 2214731789) (lf 1105925) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715618958) (lf 1135006070465789982) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192777) (lf 116561923440716) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074417) (lf 7674521152677973508110) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805780631) (lf 837768490630152197) (lf 10805780631) (lf 10805780631)) (node (lf 66524279119897) (lf 1080989262411497502) (lf 66524279119897) (lf 66524279119897)) (node (lf 103972048137830297449857048) (lf 7896134317226884448332) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2089199) (lf 8560009907512451268628) (lf 2089199) (lf 2089199))) (node (node (lf 2885984291) (lf 17046757502) (lf 2885984291) (lf 2885984291)) (node (lf 140200551833775) (lf 9150404811357684154414) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101272273) (lf 9372026973210245202010) (lf 15101272273) (lf 15101272273)) (node (lf 3375405) (lf 7969849206241004863510) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1384601) (lf 3424613) (lf 7231916400593078714404) (lf 1384601)) (node (lf 90673421238059478307651596) (lf 1135019264605519900) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162573) (lf 126456051843126) (lf 59928820162573) (lf 59928820162573)) (node (lf 8389501029) (lf 7305631306099873546252) (lf 8389501029) (lf 8389501029))) (node (node (lf 7674638256168252850316) (lf 119855693643804) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8855234388183685070992) (lf 1080966172666970142) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132506252353737) (lf 136353267253326) (lf 132506252353737) (lf 132506252353737)) (node (lf 811091) (lf 7010483402019495477262) (lf 811091) (lf 811091))) (node (node (lf 120409073868939) (lf 1026920779659116598) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178124558541550665754) (lf 7896017206044386557996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1558312547387064394) (lf 9298167931624653324364) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3162371) (lf 7010609506107596963860) (lf 3162371) (lf 3162371))) (node (node (lf 125905692565667) (lf 1008922873824018516) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530505150531) (lf 8855355985369596788782) (lf 55530505150531) (lf 55530505150531)) (node (lf 127558718357668) (lf 9372063014101892137072) (lf 127558718357668) (lf 127558718357668)) (node (lf 3473717) (lf 7010510430214329516058) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1335431) (lf 3260741) (lf 8560145018799807512602) (lf 1335431)) (node (lf 8486322024707295297670) (lf 1144037459715145824) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486430125394151096454) (lf 112162266251316) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205487591464) (lf 5534662810227242549260) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 42333143965709) (lf 3424627) (lf 8560118009296671146032) (lf 42333143965709)) (node (lf 8707709976289488486564) (lf 1117019159478976540) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906480269) (lf 139650460008506) (lf 15906480269) (lf 15906480269)) (node (lf 7584211023) (lf 7969822179145682452492) (lf 7584211023) (lf 7584211023))) (node (node (lf 117110136316053) (lf 139646903238686) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916265447573) (lf 1080976068271767582) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564368581) (lf 123159932829786) (lf 14564368581) (lf 14564368581)) (node (lf 2089143) (lf 7969930266636251168782) (lf 2089143) (lf 2089143))) (node (node (lf 10478020867438799912972) (lf 14228185172) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 33538661785629) (lf 7822338316140471222316) (lf 33538661785629) (lf 33538661785629)) (node (lf 138553499271372) (lf 9150666037728258162766) (lf 138553499271372) (lf 138553499271372)) (node (lf 3326221) (lf 7674539171474529533974) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1613957) (lf 3375445) (lf 7010555469509138186272) (lf 1613957)) (node (lf 11879653541) (lf 1080959575597105180) (lf 11879653541) (lf 11879653541)) (node (lf 14027399367) (lf 9150503893848021368884) (lf 14027399367) (lf 14027399367)) (node (lf 9150666052579048063144) (lf 6936642381429482881036) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 113811198713999) (lf 3473789) (lf 8560226103384309628990) (lf 113811198713999)) (node (lf 105015240155303) (lf 954858784151683102) (lf 105015240155303) (lf 105015240155303)) (node (lf 13893197967) (lf 9298122885732774887482) (lf 13893197967) (lf 13893197967)) (node (lf 17114718383) (lf 7010429358823966933006) (lf 17114718383) (lf 17114718383))) (node (node (lf 1253401) (lf 1116987274514333740) (lf 1253401) (lf 1253401)) (node (lf 11437233557518980268054) (lf 1035945568885194782) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 14564384919) (lf 138553766936676) (lf 14564384919) (lf 14564384919)) (node (lf 136904768684216) (lf 7969687075554907602964) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 18144022470681) (lf 16107044869) (lf 18144022470681) (lf 18144022470681)) (node (lf 34638576148511) (lf 9150666019036560490540) (lf 34638576148511) (lf 34638576148511)) (node (lf 139653010899150) (lf 9371972927815693402198) (lf 139653010899150) (lf 139653010899150)) (node (lf 3522847) (lf 6936723451720333836310) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1106053) (lf 3391835) (lf 7231979448788838760480) (lf 1106053)) (node (lf 11745452195) (lf 14362001436) (lf 11745452195) (lf 11745452195)) (node (lf 6107521035) (lf 9372062981116543303732) (lf 6107521035) (lf 6107521035)) (node (lf 1958125) (lf 7010456379322219577356) (lf 1958125) (lf 1958125))) (node (node (lf 5436088337) (lf 98959536390149) (lf 5436088337) (lf 5436088337)) (node (lf 62125695688749) (lf 918834384642424862) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553901350691461298454544) (lf 125358016593996) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507057660081) (lf 6493947546356924235790) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12416393365) (lf 954862085975212084) (lf 12416393365) (lf 12416393365)) (node (lf 136901614297269) (lf 1117019159478976542) (lf 136901614297269) (lf 136901614297269)) (node (lf 123709622509721) (lf 8855392030659290234956) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523849841) (lf 6789149498030877360148) (lf 8523849841) (lf 8523849841))) (node (node (lf 93469629776035) (lf 1008918475643289676) (lf 93469629776035) (lf 93469629776035)) (node (lf 139650796044462) (lf 113261375242286) (lf 139650796044462) (lf 139650796044462)) (node (lf 843875) (lf 9298240000213807661152) (lf 843875) (lf 843875)) (node (lf 3522861) (lf 6493974574551758274586) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1006739467) (lf 3408231) (lf 7674701308757696561188) (lf 1006739467)) (node (lf 103915728511147) (lf 1135020364117164060) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124497688531386380) (lf 139650191573046) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8389500973) (lf 6493992581253686394892) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812127763) (lf 131950321729564) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 13690830878) (lf 3691421747) (lf 3691421747)) (node (lf 8855378520966094717072) (lf 119860995244116) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8389599349) (lf 7969714093854136991758) (lf 8389599349) (lf 8389599349))) (node (node (lf 119859250946186) (lf 12482723845) (lf 119859250946186) (lf 119859250946186)) (node (lf 105016045559979) (lf 8264961094718503436332) (lf 105016045559979) (lf 105016045559979)) (node (lf 12765696388194831515674) (lf 9150666036628746534988) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3416479) (lf 7231979442191768993812) (lf 3416479) (lf 3416479))) (node (node (lf 6641602578041397330052) (lf 1117009264881107028) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 8855364992568851546158) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208364209916567371846) (lf 792710506875322380) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3408183) (lf 7010555466210603302938) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597579) (lf 3457357) (lf 6125057710773940551712) (lf 1597579)) (node (lf 3825541159) (lf 1144050653854679160) (lf 3825541159) (lf 3825541159)) (node (lf 1646665) (lf 119858847760436) (lf 1646665) (lf 1646665)) (node (lf 128108608659657) (lf 6493893502061884063756) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 81000834017453136398098436) (lf 3252619) (lf 8560181059691454447664) (lf 81000834017453136398098436)) (node (lf 8707709976289488437388) (lf 810742494416699422) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920481182758551622) (lf 8855355991966666555450) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449927727) (lf 7969840193544191967244) (lf 7449927727) (lf 7449927727))) (node (node (lf 954862087049461892) (lf 819749699241558060) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103366442524820) (lf 1026933971449659422) (lf 103366442524820) (lf 103366442524820)) (node (lf 118761551593620) (lf 136354072559706) (lf 118761551593620) (lf 118761551593620)) (node (lf 1144050660230742198) (lf 7010438369321756573716) (lf 1144050660230742198) (lf 1144050660230742198))) (node (node (lf 18144022421519) (lf 14630821978) (lf 18144022421519) (lf 18144022421519)) (node (lf 103916399665325) (lf 8855364991469339918380) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101288655) (lf 8855401042256591503444) (lf 15101288655) (lf 15101288655)) (node (lf 3227925) (lf 6125039690877872898070) (lf 3227925) (lf 3227925)))) (node (node (node (lf 319495) (lf 3490133) (lf 8560081971703559094304) (lf 319495)) (node (lf 15637815465) (lf 1144013269854748700) (lf 15637815465) (lf 15637815465)) (node (lf 14564270277) (lf 9371873829932193398836) (lf 14564270277) (lf 14564270277)) (node (lf 9150666052578913616040) (lf 7969660049559096819724) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7600842263877932630150) (lf 3383707) (lf 8560262135479863541828) (lf 7600842263877932630150)) (node (lf 131403519221903) (lf 1116988373152940062) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712209) (lf 8855446063959214129210) (lf 1712209) (lf 1712209)) (node (lf 7584210993) (lf 5903633721598635327502) (lf 7584210993) (lf 7584210993))) (node (node (lf 5972893719) (lf 11678031918) (lf 5972893719) (lf 5972893719)) (node (lf 12819308727) (lf 1144031961552699422) (lf 12819308727) (lf 12819308727)) (node (lf 1777753) (lf 138553901154406) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 6493974571253223391252) (lf 1007675) (lf 1007675))) (node (node (lf 10805772432) (lf 16644087928) (lf 10805772432) (lf 10805772432)) (node (lf 69823216705567) (lf 6715425586424339398702) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510288977) (lf 9372062999808240975958) (lf 6510288977) (lf 6510288977)) (node (lf 3195173) (lf 7010555464011580047382) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646727) (lf 3539291) (lf 8560145022098342395936) (lf 1646727)) (node (lf 12550758539) (lf 15435874332) (lf 12550758539) (lf 12550758539)) (node (lf 13758980235) (lf 9297996782744185028662) (lf 13758980235) (lf 13758980235)) (node (lf 1958059) (lf 8559982881516640485388) (lf 1958059) (lf 1958059))) (node (node (lf 11879456911) (lf 229381) (lf 11879456911) (lf 11879456911)) (node (lf 97318524526737) (lf 1116992771199516702) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912858316945) (lf 138552156323916) (lf 114912858316945) (lf 114912858316945)) (node (lf 8892402629997261095088) (lf 7231817309306648477710) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14564139161) (lf 1026919680013271092) (lf 14564139161) (lf 14564139161)) (node (lf 1116994424628740264) (lf 1135043453861691422) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 136903762026649) (lf 9150548943038434689100) (lf 136903762026649) (lf 136903762026649)) (node (lf 8523751521) (lf 7231916391796985692180) (lf 8523751521) (lf 8523751521))) (node (node (lf 55528357437477) (lf 1117004866700378188) (lf 55528357437477) (lf 55528357437477)) (node (lf 4765294659) (lf 123156980039726) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 9298194966416557129828) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178801) (lf 7231844337501482516506) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10403029131) (lf 3309929) (lf 6789194543922755797030) (lf 10403029131)) (node (lf 103915460059277) (lf 981902372551442460) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027432139) (lf 9372080996614564446262) (lf 14027432139) (lf 14027432139)) (node (lf 16175177933) (lf 7010510422517748121612) (lf 16175177933) (lf 16175177933))) (node (node (lf 84672462880915) (lf 95666571690014) (lf 84672462880915) (lf 84672462880915)) (node (lf 3959840803) (lf 14630469662) (lf 3959840803) (lf 3959840803)) (node (lf 5839167571) (lf 131955623329876) (lf 5839167571) (lf 5839167571)) (node (lf 8389566565) (lf 7305658328797149446158) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537319477275) (lf 954865384644313146) (lf 33537319477275) (lf 33537319477275)) (node (lf 104466222637226) (lf 112161729380396) (lf 104466222637226) (lf 104466222637226)) (node (lf 15101288661) (lf 9372062994310682837068) (lf 15101288661) (lf 15101288661)) (node (lf 3383707) (lf 8560172037099036901396) (lf 3383707) (lf 3383707))) (node (node (lf 8412526040113757855876) (lf 1117010364392734806) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125908377247941) (lf 9150539919346505515054) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407277777063) (lf 792714904921833492) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178809) (lf 6936804518712649908250) (lf 3178809) (lf 3178809)))))))
set_option maxRecDepth 524288 in
private def p34112 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x80c86890871eb20c1c83450d18e920f620e3c5cd038d3fb612690d09fab1c2c4e54f3d9faa398c0c08f3c9eaf3fb47ab817b2055485e13b8662a42b1aac27186e0a4271884908c6a70db93dde2828570905722444154ea1806600c401b8f7720ae061c750520f9e8e39a40c08fda9e8f05ec0c38e549cdb00cc01880371e8e39b40c08fdea41b1cfc12683b506d9482e186887190e222443f7520987920ec41bf5207806200d4170824f053121be43788a30fa1481632f86e0a4071f6c40650f5a1ea1bd23ecc033006a4802157c69f04061f64157520186ae0c828ffc2b505760e1a8fec6ab09c61b6a8fdc6ad04b20f2416851f980c201941755089806a00dc833908b0bb6422243cc879114620a28fbc6270bd147d63ac89a6a3e7224443851f18ab2147a419c3c518b51eee34d85f6837b135c0de8833111e1eea3c2c89f0f0a01528e3c4d7238e01528f7cab3077a2b928f6c40b097947ae43788a3116947a610f9142a3cf0adc108484f909e1e9645587a4a3cb21ec42d47b98f7206f244ac8b3112a1bd23cec8ad0f39478e215854ea3c3200c3f151df89e201d28eec3bd17d11fe645187f8a3b71c1c44bc8a3112e1bd2428c89f10a11e664558798a3b332541dc8c74a3af1a6c25e840b0e9a45c42fb51d590f620328aec52522ba17da3c7c8ad0f1d474e69c87591a49474641b8510a39f1d0c3ee874c8fef20243fb51cd8a9e1e1e02a878710a5471e8e38784a39713648e4c851238f227c418485d8f361f0644f87c082ef14142b8885d10d2203c46383710c9a1d320bac177003605d28e2cd370cee2e2a8e1c2e10d5a0b322bbc371237a15da8e0c22303c546fe39e82fd02d643742b891bd9022205442f51bb90b214ac423c8a3108d20b6434882ca37303b403a51038e7e05a488151b7902a20428dac7fb10f7224443d51598e7e0ee48ac51b38e7e0bf41db836ca36343ac45751af80e60bd28d6c3cd0d6e198c2be8386904b22fc412515f8bae457a8d5c0df017946a60928338a34f103c2fb51a58cfa1d1a874c679013243a28d1c23d06cd468604c83f508f1467e26e84bca33b110403a519b8a0a15ba8ccc78700a9200e44f8802a32f141429351958c0a18ea3bfc77f0f9d464e33f86daa3231ab43704889911219528c7c681231b118c8c148b1824a02b40d847778eee22c28c5c2590cc546068c0884690ab22fc42a518984be05bc1c248678d5644b23bdc77b10cd450602a914106a9461e07e81348acb150429345618ac201c42b242f1847e0baa176c2f100d60bb28c2c6810761460e3558662a303228c461517f88ca118401345fb8bae17ea8bec45922d1220e3bf88830ca945ee3a18655115e22fc44150c590ba431487d51798ef621728bbc8b310ad119e046816d08ce009a27cc4f910ad45d60118172a2e70e8c3458296a2e34594461516f916e207e448881ea2db19b4262844b013211da8b5d15108f145a6346912ca2cf1a0c2f5514b8d0e44b23eed14b11791df63be87dc8fb317e43ec9165914621e28b1c24d0559458612282d705590d861b08654a2bf103c2fd515d90f62244424515b8caa216c4488888a1cf439c3a6515985fa0db28abc24d05fa0dd28aac56f08ee45468a88854a2a722f48a8c8bf1035453e81b8fbf03323fda8a6c855229722fc45747db91221f6a8a4c7db112223128a3c20f0d66084a8a2c047041e1acc887514386a601548a0c8050f0f223c3c3513f806a08bc0e881faa27b03a40e4513b808e08c415b820e814300c414380a0a273174437051378b7e1b2c26b51358066055c03a5133894e173c27a5131a0b2109c82f512f83aa0982896c2530cc544ae35884590cc5407e1108227203d44a6023823300e9449e07d8118a24b0f4435b83d4a24705c40b9837d0afa198a890c0fb02ae046288fc45d0cc5447621b84ab09f5446e024843b00e9419636386cb20c9446614382f4a22f0a344425115910a028c3468296910b00c405046ed8de21bb432a85f9110a22cc43b51138fc21efe45687bea21b011c886510f845e443a888c15b038d443e02381d104254436109800f00e9442e07180eb1d29442602382310429441e39c91050ae60dbc42a86eb0efe22bc3a151058e72201c407877f0ef622bc42e85710ae61ba43228742a1cb1cfc227816921ca1dfc403885522070dcc3798574a1cb1eb440d90e503254406129829d052e0e1403f80e5014543fe0f083970ef143f63418746a1f71cec1e2874ca1f31c0439d84ff21ef43dc3a188af0efe201c449836d0ca21bd287bc6430c8e1bd41b690f5912e228c40550f38e760efc86f90d50e991de61fa8705013217542f0886f0ef21f4440e90f1a1a6194c23c50ef80d2158a876c8210caa1dec44550eb917e201a27cc777118113ce279806d09f143a6261844b08ed42b68558e9b08da42b2869c67921a5439e86a8370a19f17543838673219d43962e28476a1c71a242c950e183b20b4c13650df8e760efc0b2839104920dc286ec16b06e9436e09281aca1b307d486bc3ff0be14356460880991662022869c09904e1434617c836ca19f07842f050cd888218f21b0c8b311090d7e1b0806f06bd432e17e8372a1931cf4280856ea18f22fc45e50c58ef6231a0e2c0990325070e0e180690389430e225840f093d18de034806f05e918d631a80730c6d) (ReplayFast.packedGroup 6 0x498e1df881110ad4986307872ca4bf3f842918fe4a4bb0214061525b8f061f9c16d52598c1e466e338919aa3cf479c899525783ea0c7292ac8c122ee44ca929d14d0e85494633b8742a49f0fd42a084ff0e0a143a926c7a50ee9492e04280bca4931d0c8a6889c8f772314461887b108e1eec292860b0a7f14fc39b41c583760712923c50f107e21ca922c68507fe17a2921c4c31165490612683950e8646c41b8523f81c2030291ec82b10b548ee3448746a47314b42b452358a0a48b6227856ea2f71ce4126839522f548ae11f8638a443114c2b751e78a1e475e41d8858a383059c8dfc44f0ae546b63c187e705b9466e1fa85dca2c319bc3a1515d847e18f2414c829108e14928abc0df018145561228888a2930f8420c51378a2e159a899c44f2191446639d91d698070104601511584b246b22bbc73f0aed440e39e9154a1ef1ce487b50dd808648d216fc2df2455432e2eb915ca187113c8814fed876e46fa0bbc73f02ed3dde01891149e8f0f048a442af8bae0aba466c42f226d1de633c8778917f1cfc86e48b38d3a430a456c47f245922ae39d9220914706247a348a18e7e3fb23ddc5d70f75227e02391e6913b1cec7bb489b8e7a466a44cc02d2381224e34c916091230ed48ab488f888644ca443c0e522310dc639f83708bbb17542ee4109805604222fbc5d70bed079601681e483cf00b40f341e3805a078a1fbc02f07ed0fe601783f8813b00a404e409b8052026a04fc029013d04ae01e812a825300f40944127807a049a086c02b021902be01d80ae816700ec05940b1807602c2103c03f040d082601f8208840b00fc102410f8056043a0f4c02d03d1042e015810a90eb1cfc86545f98bae17e241cc8b3107121b6459886c90d322fc4434843917e21d240bc8bf10851fd645f87f4902b223c40b47cd911e1f323e1c88f0f851e4e44787928fcb223c3f24773913e1dca3e5c89f0f951ea644f87a88f3f227c3cf47fd902a1ff23f9c8150fe51f5e40a87d68f6f20543db47b3902a1eca425c869109520fe434883e904321a441047b590d21ed23d8c8690f61222644888889103228c45047ed91461fb241dc8a31075204e4098880906b204c41a487f90262332430c86110fd1f9e43087e68f8b21843e24771915a1dc23b7c8ab0edd1f1e45587c68deb227437a488d91361bd2445c8990de9221e44986f48cab223432a478b911619523c4c8870ca901563c580548f071e2402a47818f0601523bac78100a900263ba80088ee71dcc00447718ee2002291bc3f50ce21c1423c8091053a07642f050e7877a1a8c39d8169049a439a408c811102a23243a64857877e05ac1b786f30e760dc4329864d0e9a230445988570ae90db639f836c86eb1cfc1ba436f8e7e0dba1b9c73f06e51d0e39c87428e9b1cec3a645738e7a15ca2b7c73d0add15c639e85708aeb1cf42ba45df8baa177a2f0c5d50bc143fe33c90fea453010c914521d8d0248728d5c04323553d5633f8f54a387093c8e15145845e45128a3c047228d028607280a0a2e7094c8b95187808a461a890c0332241449e0199126841f011c1074211808e0842109c0470425085e02382168833012420c441d8092107220bc049082d105602484148837012420d4215808e08520fcc03503f1029e01880a6814700c4051411f8066047a08dc033023504660198118817f010c05f40c38086030a097c045025d04c60228130826b011409a4133808a04ca060c043018102ee02180ba817b010c05e40a580620292054c03101510476019811c825b01140964121806604820fbc03503ed07fe01a81fe83f700d40fd41fd806a07f2201c0370805100601b8400880f00dc2034405806e1012204c037081112a602184a8a4471ce491151f78cf647da903c681240d1dbe3b780089807108c8e34abd9806049455e52358176021c0448662a46715ec0ba52319c8a3c6c0c08f86a16342c482885bf20a542c62e285c3216148be011801b08d148b625385cb09e912a607084a9245148ae12780e101ce0b2c8878298a453022405e52278086011c16551498d4602b487d91490561489633981e104d9488e39e873b1ba5488634f874ca43f17542eb8ddea43b0ba445e520982ba0722834cd3f081e344a7d4ced31c3606047574ef19de23ea40d28fde9f6b004c00a81729f672c2c69681bb14c93d5635584dd0dc122f635584e50dc1201e355863109c21b6a3bfc5d70d3e080c2fc43a98efe201a008c9c50022254c3ec8965006e47dc4d786ff0cde1ce490c83890e8622bc45f88bd0e16272c48390fb0d361c344d94057a41e3cb2008d069240e1ab44e28739006e47dc0198031006a0c0c38189af124619bc1cc81e100220ea44bc8f551cf20be41248057117e201c1b9818111c1015e2ea886b0f9e177c136860b05a61b72008cfd506062714834803723ee26bc903892303c248243378703120e00340318057025a25942ea8061002200d403280670e1a1c3c4d9910d0832266434d81251f663ed487d85f5118a47cc2ef520984b2481c90447d391221f4a8e7c453219141a64e290691faa1ce401b91f7135e24fc4a9866f0dfe1a8c3ec921912ca0e241e191cea4371aac36e5219806600d419150d19fae3cfc0c08e64a0d31c443868fd500c60c0c032835d00ae003c1078033006a24fc4b289b30786)) (q (ReplayFast.packedGroup 6 0x2e7c5b480ad1c3122c66388bf7118e1ed44608777078a2af44588a3714e6311c3a186470cea2fbc6ab8d51186a041c7a34a73973246243a180c30e023bb45fe80ad1b0d28de1ce8185070a462412980c3014e2e7c5b480ad1c3522c65398a81116228da995d35b265635129adc8171a8d3d1e05683c725f20bdc7a388c3118e1fb43da830f065a06c29acc541020e13fc288534b81c602a2358c6b10cc537a604281729b730f1c6d7c6a30e99367e0d28eee9b2f1fb41874d7787422ede3a3865b070922ce083830e902f22cc6cf8d1d0b06161c2c485ad0b5634a467f8cdb0e2e33b468793050a82130c63885c7102e4d2a459cd9f1166168468e4a9b85ee37ba459cd291a8a4d542bd85ab0b5a1ce43b187510e262a6c2c28d0f0e160e1c6bb8d971bd2090c33a84c30896175c34e8361104e22ca54dd3550e2e31c42d585790b361c2c3a79169176e36e46d78a9b269e159609292810ac94d5e1139198a6ab367c68e53539a8e4be467652f78e024bda9a8c3cd26814d3e1ce9250a69b13fc29352518e0249429a5cd2919fe4b7c687534987960e026c6c6711b194d1e3c987a0a68b01a4179534387924d0612c8386a67b113c23c5335820e144a2a5d1990a954cb642a87aca5b30f34933454b90a6152a8f6c5d522a946ee34583a30e8d218e07e812e902f205c431433585ee0cd2654c357063d327e65484c3193d367e2b68d9f1a8e4cb496c885910be45e441d88470f6e46dc46393350b96163c5308cdb237616346488cff267a16ec687850123da350c37d928d0a8634cc28890fd020e49f61d08c26a3db059c99885010e7a49f48f68c270cb24cfe1d08746a67b168c67692f90e3a31c299dc3bf19214ce61c481d906254cd66cf8d470ada4cd42da52d9a5b233fc2c88cdb2382298296cc50125b14cd699a8d28a377215c86f91baa66f1a2c3a353358e1e1d746a153338b7e11ca996d32d1a8a367c6a393330b16298466d8167089e15cc8bc88c7266a1d546a153359a8e4cc487d869b0e1a34ea999cd9f1a8e351467f85010eaa350c99685cb0ada29842cc81670ae2216442f9179108e1edc4638d470e1e16ec687845923da4cc63888c70a3db43ec1e281250d2206cc29580ab23d94cbe0ec83e90be14cb66a28d9f1a8e4cae3ac8d28a65302640838194a64f01a408d5325871a215a991c4470c7d4c860f087070bbd4c1e17b8896a5c70e3c45051bb971e1a2c9444d9f9b3e46ec67685af1a1e141496cd3070ae146ee22993070ae5367e42c884723764c446cf85af0b4e4b646878d290b22336c971870b1a85367e42c884723764c4467693210b1a16946cf8d0f024a14ac20787131a754c862b6931f8e2a16ca8ddd311064e1d248dd8d44a5934b243a3531d87120e443a3868b171d4c6e1dd824d117d4c66127829aa62f093c1665315849e198a989c56d0b294c4638b8c70a61f02b420784a2a61b059c985c5010ae146ee8dd8d469b1b0fd42f04d7183ea0c8a5ccc6650cea19bc33b89dd173235c40fa9100957b06bc0d68125157a02b46c64c3d986a130c61e52d99a5233fc96c8d0ea37731c498585a50b4e1c4c5308d3b1a1e33b40b3840f024a141422991bb0ae54c2e694870b26131d8c6a1530782ce2982982c1bb14c14bb617e83b725d94c0e8bf86628fc71f8c4018354a60320e446052ff8d0a17a297ec64f0add4b9e381867725cd35b633a8d6c988f1c0c3808c4682ef05a40bb52878e064a1a97dd10510ad2fde87d92f90d462fda97cc6a121f54bde33a87428a4f04942a18526a5eb150c28752f38cea494a978c125081e14aa977c14d02594bb642f9179236e231c45f864d21f543160b58fed0ae21934862527d8a020bdc38492e924fa15ba975c1f50bd549f6325864f24fa43ea974c85922f2225c463864921f546d6101877f236a0cca973c3990e8537be2eb88969bb30edc6644dd59baa1d8c3aa8dd89bab37bc3ac8dd4a2ab1a948aa52e3824a14142a292e324694b9612f8382a5c749b429351b384920e4c8d94fcf833206747e752e190d222ba96fc1250acb13fc2b252dda37a15ca96dc65124f1367e28285011b3d4b660928541232d4b5e0929196a5ab0bf41b752d382a604ca37ac7f30de94b4622c85b2a59f08cc10a52cd80d601bc0e052cb8c1617aa964c65b06fd4b1e3298574a58b056c1b252c380d213f2960c16506dd4afe1bc8174a57b0a3c331414f829e04b295dc1f525731a1c2f852b780d215aa95ac24906e14ace35c8662a5630e14957c25907b14ab604380c2a557094c1bf52a981022212953c8b9254b1ec40c952a3a302149a950c3f50ce2216c94fd1f30bb94a760b381c4a53745e42b85299820e0e6c28992978e864a5641f88b8a5270f8420a52918ce2150438284ff07ea143c239928f903e20f2920c1652481212e425888ca51b1be4282854323cd02d612d80b505994a2e8de8856a5130e243a3528787361d0a942c6f90bb94a0e86e84bca5031ddc42243fd8d0a0ff42f4527f8e760efc17c874d24fb2254460527b87121d0a93cd179111949de34185e8a3cf0fd48f35275810a02ea8bdc44b22f549ce0af856a90fb090431e482d88a6141443b887d22ee20b44258575094606942955271859a0b3c12b8212a4df1494936c84710b149ae3f38782a4d3055c08c526784b20dfa932d2530ae5) (ReplayFast.packedGroup 6 0x417428b800704ce07a482e80a500a2013c029841f080a102401183e108d6416404e84230f22416c40184eb0ad61c8439a904306aa0c0c183811d1e89001e0358267009e014c2ec820907ba11ac04e87910f2e1f0441a81e50396001400381cd205a0d4c2de84eb20b64cac36584d086a707a482e80a5083e0d4c2578fa687bb082420f840107c241641ee84231dde038482d43dd883e082404882d303d2417405280ab01de0f747d385cf095f14dc2b1448984ce07a482e80a500a2013c026804b00a6107c0f287bd0f7e1f043b788010f22026c08d8f450206174c2b5847d8e421cd41aa9042882f026c0f287c50f290f762ec826703d24174029841703ca1ef428b80a5009a012c20f840100460f7408d876f01e63d1220bc2d3012202ac077806b03d241740e58005000e073481682090b9e0d4e0f4905d014a0144029841f0ac615ac29087210e6a18749b6904304261ffc1938352841307a428b905c840f026c9a3810a83d310bc212905b20b207a40708eef041212ac10341e98a763e9c2159057084a41641f08049085e416c219905f014a107c8c482350476090411f902d204e410c81b81cd065a156c235848b08fa122473582670c0a3bbc25784170bfa07a43314605809e014c15280770f9208122adc3e126ca100a103c43320be10ac82b842520b20f8420f84030bce409c2ec842f20b6014c20b855b0be6181407380ed205a39ac81b81cd054a081a29dc41f085e416c21290590856415c1f0853a840f099c10387c703c91f2604e878f0f9114ee255853b08294dce3948d2aa6e301fc05140a5814a41742159057084a4164217905b0866417c034841f09560f84243855b08054d96255855aa6c3022c0b9455b882e186c27b42098856415c217936283d3021c05e40a580a6107c0a9815f02b23e9c8218f4503d202949b0905b084610a4218905920ae417c5fb84130c0a17cc816832d26ca156c20285d90bce409c18381cd03ce08243e3c7c70f794d969b0905b0862417c2149057084641640f4841f26ca4dc49b58560a6e307a49b0905b0852415c211905917ee10c482f8605205a054c7d381591e8a03cc0af904300de0144029841f0a12157c31f85d90bce409c18381cd021a079c9b4c7c50f454d960f4936120b610a482b842320b22fdc218905f0c42145c2b05361814a4d949b481e900d2107c25590590842415c9b084090b9e15849b7c62709f94db6028804d00961e943b7812b039a0c9c109902ca6c312ac82c842126c14dae1f08bf70c3a10129b4c4ab22614d9e343866304fa17aa9b2c0a50956444e82c84210aaf145c82b45558eaa1d7469644118eba2c02052c1e9083e029482b842d0842417c82c8601083502960f4841120b605647a2815f208601a420f92932262155427a84f70ab61af436c8f47206e409c18380a48aab07a49b18411883e108c21490592526415a0f4c1591e8a057c034841f0aaa155c0f4841109ea416c211842920b2415c1f0840083d3444c82b81e926c7121c82d41e9884607a29b0c48720ad4d763b18d4ca6b733bc674875d19e5104620f935f0822416c9ae90271e8e4d6a208c41f084610a42089058a6bf107c82f9131085a1046208840120ad4d7620f84fd0d7a410c18386d9206e02949add057222710840f4c52d20b1029620f84090802176400f81e904c6099c0528e6a83d3013c02981e922260b729aac51902354d4e214905b085641742e9842120b2107c29684ab08364d4c27d84f300d2158c2c287130b614d4e2109059083e10a482d84ab08564174296841b0ba610b482f93530c4201a4389856109ea16142d85353883e10b4215842120be417482c852d083618842b4532b883e126c211842f20b241741f0852d08294abe03e80db01794a6604080e701451ac68bf86b0a33b08e40fc511181d244428c4c0372339452621785c101ae471a7a3c5e70811361e17e90f69aa3032c064903a988f055c18b8366986b01ec05844d581ae033477444d189a2013c26a486182ae0c8a3c1c0df0576437219ec33d026518663c188610c312ff6381929897ef10d48a44bef872228ea5cfcb9f07160e345174b9f96f20e5c5254b998576037c1754b69873628ba15bc33b056e4b3a540c7591a8922c61c283810e224aba40bd3551162160c69493551162205c2bd85870b1235dc9828a6115020e241d18cdb1a1e33fc6138b8f0e12041c2a084ff013214440cb87b310812a066bb90fd2376336c67f8c27171e43fc6994817a6aa22c42c188170af615e42d48d290b0616246a384f303864c145308a810e8a0e8c66d871d18e22da412c86630d2243ec462881f19da43a45c74b6998e20f641e28b6920b52a069828a611aee336c8dd8c27150241445b4c4c319d92af60ac812095030e5c5c74a3784a60e0a458d3550af6205c99585cd0afe16042cf859d1a8e351453088b11a1e33fc38084ff150231c49a18b69031605fc1ce8389146d2a066768cdb089619d41e29353024a231446188c1118e207c42387770f6a14ac540818b02fe11dc24e81b2916322c49a18abd07122da667f8be50e0236e43ee8a80957b0e148c482530186298455e8eed19da02b45f24abd873a2e3a458cc7111620e249a988c10eee2a043808cfe95031d0c33a8cda916322c412c838494e702640cb4a37870a462412980c3014e))) (q (q (ReplayFast.packedGroup 6 0x1b82979d0eb0fd54bae00d80a2902b20543d552e5a60a2c1a935d2c706e5482611d8298a32b475c288518983762bea898c169223b14142b848d585d21b82469c8d311aa01d2889c43d0805436e201851ea1b30b9c82bc2410db93a860ab812097872304404836e8f731e143dc42d9a4d60b62226c0e709e90bee17086dc8207040c17d830e87df19c41f7844d08f12ea6038806f0c712e9e28c8abc9747217c8db836e9133114c2b947ff88761ffa3c3c7870a91217689f87c5106b1a1c2f447ff846a46523e4c3e108091f1e11982128f8b07440fb47c381ca22123e0c7030dfe2f0a3dec25d06fd1e8e2f8823b0bd105be0b792e484131be4104479781ca03b424c47958dae1b44331479381d248223c8c6a70c421b6a3c6c4950a3d1cd633e933e8dcb4bcc91a46e38dca195c371462f8cfe13a436d46258bae469a302c6c5093d0136026806d2411178e0a881328ab701fc1c14557846e0baa29dc473097e1b6a29bc61b0d4e1b6a29ac7250a1d14ce44187ce8a37222444544eba3e6216a26dc5dd08e613464108872895f110420444ad85ee21a2252c44108051246415849e891719ec31385eb06321cda244c1d90be11206124836c88fb0ffc8fb442383a2083a20bc68d21b10fb61e290da87d7211c97843dd86460c740ab811a86c707d434382968413184c2ee42078d0e4baa0f4c07d01b6221405192af0176014622c86b900a1079624b84850cc5078e12e8384839b1b4c3668662809f110433f804e839719ec31d415d8c7a04760378568821703b427e410980d215a2052c06f2689027e09380050409026e21d841a80a7014c2a385451745014e5d38541175101463469314809b05742b4404b890212443314009844a00b401e813d2331001e0f4905d0b92001c81b800901da416c2149057084641640f4905d014a107c29685170ac5002600390370012415c21684210852417c82c905b0db24474004836320ad00260039037014a00dc004905b084610c482c905f047e446a004c1e920ba029420f85170ba6121c20485630ad613f427a862726bd001e0f4905d014a107c0038e6b0012012c82c84230842416c82b80e70916145c2e9840926de15aa025c1e920ba14b4026804b03d24174052841f0ac62fdc1049056809b012c0038e6b001200c40f4905d014a107c026856726d6189482b911b0852039c82d404f8bc6100a025c1e920ba012c82d84290aad012e25581e920ba14b40038e6b0012029401880e7223607a482e841f083618942e78568801307a482e841f20be44c4218842d20b6415c073848b07c2100c00484ad094a4d9c054400987c21004949855109e9001e0f4905d014a107c025800720be44c4218842d20b6415c1f084010a5a158c26d8414800f012c0039027083e002482b8f47009e0f8482c842326c500260f4905d009602942109059083e0022027c5e70809012e0f4905d0096417c2168556809b07a4296905c809707a482e9113000e409c11d803505a607a482e80a5083e446c39786010a6618f431d841b0cf622f2004c72f0a66159a003c1e920ba02940288f45000e3f7407d9354800f099c029811d000e01447a2809b046a40b40e6810b0606078c3e28109013e415c214905b03d24174027804d009601e404e83eb07e6146400480f10911042e0f4905d014a14640904109813e415c08e8267000e01447a2809b046a40b40e680530f221e343e0889903ca0c0c1f680a5009a012c08c912701e21dbc03c8fdc813f0474133800700a23d1404d8235205a07340f4905d0a3602940278053083e046c090802301f60c0c2008fdd03c611ac03c87c1013d026e01981e920ba029420f911b00ea416400a842120ae146c08d4051823a001c13381e920ba029420f8051013640b40e6935320ae3a8428b810b1dde01dc1528109223601d482c801908464d8c200410983d24174052804f00a6107c12081092086416c183932b03c62174059410b83d2417428b80a5083e010c8c4810920b6108c82c83e1080a18bc0e541098a2e174c243856b0c6613f204fc7910139026e052841f008e08d403a93531d41014608e800704ce07a482e80a500a2013c20f809f0216000c00281cd013640b43c88047046a1e7c8c4810920ae0c1c1b190430e6a15aa085c09f023a001c13381e920ba029420f8207060e410c12087350ad60d8c82b810b23110d8e0f4905d041310a42e9905a840f0144027805303c61f143d187950212000404d410b809e014c20f804300323bbc20280770bb2105a04fc2670a12042c04f90590842082482b410b80a2013c0018005040d027e003811d014a012413383632312415c20f8075001a07a482e8051013e1e8408580f31f4e14d4097409f809e014c3c987c3013e0fcc0f2436380a2014c11a8241205a410c0e68307021e4da40f1411d83d2417482f842d20ae145c898905f085a415c1f081d9083e0472003c1d9083e001c82f9131085a415c1f08209023b101420086850bd5001e003935320ad001e0358267014a014c20f80070002000c03b80791dde3f74070905b084641641f08209080a17640f287bd0f7e1e94400811d06a703ec08d411d83d2417402880531e8a047423e81cb883e07a482e80a50a6644da08ec1e920ba0294028841f06060c1c821873506c644dc19385210a6a04ac7d3400783d2) (ReplayFast.packedGroup 6 0x1f343d548938406224aa4bc6930c2217e2a4ac02b005e144aa49c6850bd94bae03492eaa92320fc3f8548f898a4b822eec6730bb94526225914889a3134499e548d8a1e522e41f888ca913175c34e8888a37b05a4a3f91bd06e1521e34e8882a90b15d43298370a5eb13fc97a5483a5c220843f854818d72118c331420987ea0822a3fc169289d49ae42a90eb24d506463d98190a8fb01c4037863ea8630394a18547ba89e4cb40ca53efa7de513aa3cc8550ae951de40594758aea193c44b542d8a0205a4a16547382d22d22a16c82d289d50ae127942d2856451414b54718a861442a37c243111120b639f885910be225c8db865106e90836207882d0c49075e12b820d03ad51b601a8031052951ae3788888a23f19fc88f5469813219e4137546780de01a41755465889611e2a31c6791111518611e82eaa8bf0f8c234545d82ae0d4aa2dc1831fb15166129839f0709515e1cf92aaa8ab14042298574a8a701ac034836487070f3412c8382a8a3184c6f5544f8a02512aa26d1f3103e48daa25c44f0ae951269c480a2a88f06240c58e34a88b4e0403f829ca88703940545441847a0d92275c7050cce184c28083f5089e17742758574a87f0f249335439a87240d2a1ed41b284e10028bac01f22e94ac69588380a8773f5c0c28e64a8733a1c0be8ff4a86f01b403881bea86b456c2ba53bd81ce4ef2941c65f0cc24a0aa19c0e9037d50c611f82f4a85f01b48d7542d8536036c163542b8536036c98b51ab859246ac1685429a4ca0e1a3d1c7a30c7a17a2a13d41b00e611040fb85eaa84b19b413754238d3a103c41685faa84317ac86685f0a83f0d94190541d81be0bd2a0dc5f10f4607daa0cc87b0bf519562278655111246dc42d90c2a82f49948ce5415a2f215caa09c07f014d4676a0980fb0646467418f541387ba07e4037823902360c7aa08c6810dc1503e3ed87faa81b03e4097540b85a61b8aa04c66f280f1bfc2ef540590c20c729f3c2530d02500c14d81d90bbe182c9f384e909e24dc2a01c68104a60a5aa00d26503c54ffe307877ea7fb093c340866290cf1a042318866a4cb00740108172a3bf113c932453385ae0914299826e9cf300741289380988302641cb8e788ab7029c040855a986331042278c3089df13bc8ef53fb85f20e34960448185f20e2c24051198bae446286bc23f21ad45260a49148a5d31cec9745103889e440a9f8c68527e10576223815ca3cf1c148f3513785fa4fea07bc13f01ed436634090d895031d7c5404bef87162fba5b4c39916d110fe21f9136a34f1a748d348cd81b223329f5c0e527d504ae11d812aa7af12cc91f5387888a4f5a9a2c1150a3d354622093868413199c10446258d3a189229bc67b0a6d227e0668d5089ab036426a433d82a20cf2118c231113d224639f8890910f08f444347df81960b6c9a287de857f01f415f4423845e108a3e4c4350f914a4e21a9292a28b07448a253fb84920ee41b653f987960dfa9fbc1871ecd4c66170931887fb18a41fe53f582d215ca9f9c3a50e8d4fc630d8537090e17a29f7d1bd06e54fb627c874ca7d708dc14182f4a73308dc0fb42b7868208cc9cc82b686770cec89d53a781ce02a221bc4370956106a095c441274d03de29180f70255492e07084b324954fa635c84bc9e8f11047a353e78d021b7a9f2c0e527794f8e06f9274a1af1b6408590d70c7d4f86073848f26e14f7e3898634a7bb0b0c33153db8cae197c14b53d9811a022c33153d78db245729eac02503f14f4e25980e109e94f463558459279f19fc331416d82da009a9e6c675089e11ca3fbc2fd06721fdc1b653cb8ca61934415887b093e1b142fb53c984e64f1e06f90dca5c3112c23942cfa50e0bdc970410980da0422163c2cf0cbe0b1a9e2c5d70d26220a9e1c75b1bad0fb61f687b7119243ea9e0c0dd24954efe1c6836ea77b01fc44250cb881e183c8655199a332214c2a653bb8cf617aa86bc68521ad4ee613e8662a76f01bc03581bea76b012c05141c782aa071a9d9c5cd03854dae073936aa76312cc9d7c0e101790a7e1838354852b0a5432d829ea75b15ec2ca53ab8042083c9d4c71b04214e9e2f3863aa74b180c10953a3803622129d0c15f06c910162208404887710ec20c539f888e17242b4539d83ee20d40fd539b81c622129ccc70d06c94e5e1f0843508014e561208074a7271c5c2da40b180ee031c058491b8c4e19ec36e40db80fa036c05149179236245c03a539181f64d529c7c00b002601d29c6c3e308054e2e120863aa7130204041866290c714c443153878bce100a3e2c22f0f89235634088d490c7054c43142bf81b6221215ac67b23f909ce15a82bf0cc509ae135864704e54e1625b9228a6ab05649aa441589721052877c06d21dd154e2a9851e8f7303543dc538380f602ba451c8a31c5605fc71b5381852e0a7407280a290db21b443b537f99160ee463540f3827203cc093537d8c2234c29bdc0db00fa02ea9bcc03500620a729bbc1590a3215aa9bac14d01f2046a9b7c16919254db60aa81c8a6d7123c051486186be21841b24a1394261e129b4c06b00d20d9a9b3c07100e60d9a9b2c15502414d8e1b78191109f1ec440741298252213c2a4535f81f6047a9a9c60d1a794d1e60d8c2307ea305a995c14d26554d163cc80aea65703e408c53058b96)) (q (ReplayFast.packedGroup 6 0x2e2288ac73d10aa4bf425650cb824a059c8cb926d0ae1432639f82491c23112ca314bf58cfa2fd438c8d2697eb4a240798c6b05fa1cfc37d85d71bde21a440587eb226e2e249f98bf498071a843a688c122ee473a5facc21069622ca4d4c6fb24b11cae94492d48a4b2c04645873f01e631ac39085090e5615842928d088e572c0437d80f318d6322c3958d2f102a345c17e87a70eb634a433e8a5b135216a467449a98d422f0c879838d17124fcc610472b8e56322a4d2c235042921c610194968e5703cc63586fb1602205468b85ab0e7e1c8428485610e56342240ac3b705fa1cfc28081dd82d607742ba86530c9e43d445f47a79a5a1e9c3aa8d2e8f4f205468b87a719161c5468484ff1a5a03cc63586fb10e221142938b0090e345dc3bb90c9261619140b1927b070120563d38c8b0e2a34246968b0109fe03cc63585270a8613fc0798c6b109221ec3b087131a52349c2d68ce90d3a103c86585fb1a4a080c33d911517bd1e9e38a8d090e4214242b08d2d0e721cae0798c6b1602149617e854309fe1bec1db85271c22212a0eec3b705fa05ac41640f383ba296c0798501191614941d983c929e62f7c5808d2f0d46059ca81874c8a4b077452d85010df61c7468485430a4a30840838511106e21549858167160114960798c8b29e20fde1d0837f0cb64cfa189c72b06250fc6339878a86d7225c8bc864f0ae903ce07981dd0a021cf452d94dd184103ce38e8d090a86077452d816913522694280873d29e20c9c37d83f70baa1c5c697889d251a216c42c885f19aa20ec4238897236e1a24288850f232e0c0417f83f10e8e0e241d2817710ae2e241b580f30ce61c6c3d38d270ee21a6c22b888887ef296c0b48d090a020c9c69286830e2e34bc44e885b10b2217c3e9883b108e46dc288850f232e14941f4842107be17c495d81d917120e4412490df21a603cc40a83f690df0e44124866d28d5219e33382d7264221bc912484f82ca40320eec1dd0e2e0d3e3ad8d2e8417041c17c81e1264221c418841dd83ba53bc68b884f0e7653c46948c8b0cfa0d3c43383a3041633a45ef8bf5160236e44628c0319aa112c91b4c038b1253c21a7d4f10cfa296c5c4834f267e53c25e1c6a102ca0efc5e1874c914f0be412481e106e64bcc188484181320fd43398840909f1cec2ea94f11a52296c33e884f27e6308408382f923a1213ea788a5b0df62e241c882490ce6162466a83f501321c7468484ff0a86143c41e8841a3e6207c3e9919b08f651a430584bf28150d3e61090ff0b12335216ac16521be213c0ca41dda9fe0e24a7886fb134a34a452d8d171a4a19f4a848c8b07460e8438e8b891842342408384ff0a861c5c69794fd0b12335404c86790a2220f4420883f103e1f4c43d87b3114e06540b1934317be0914869946903b2077416a85eb0be2182c30d83e90e5a349c23d834f0bae469c60185f6aa13296c39f95091842041c17c871b1a4e175c8e8d1d10e3a3422a84d4f10e2e34bc2c48cd514b626941c486fb0e3a0e946848b890a865424580532fa1a64cbc28755098cf2026412484ff02ca437c406880b101e43cc40f87d31076211c3d8864b0d4211dc86994690a2214940c980d9044605046015507a7b205c2a7fd4ff1a49474637d84ff0a8621a48e85505a4aa36e2a81c4f90ae154061248b88a3af14448eb856e8a6b0fd429a919a8a371cec28d54ffa1fa53c2a7ec69b0e36349a28dc5d70d36146aa7dc0ab05a153e6875886aa9e353c469654f7897e1b8aa7ac61b0db9220e352844b110553ce1e58c8aa933114ca4c54f18eaa53be38b8d2ea9db1404a6ec6fb05f205a41c694dd0aea194c32790f506e553ae25f84a0a9d319ec2f454e78d020a621fdc3fb07cd5396a1f80510761538e340829aa9c31a6c2fd54df85f2527aa6ec2f90df6375e42f9179236e0dcc328888c9b2321549854d6fa96201d261dcd6f1b2213146eb4c33987630caa15c2e12855314e34593f29877314c2628c3aa9b74e9ca2186e0a9b30bf49a684ff29af52fc42254d580da10027b9c17b1ee550360a6940ca8df40dc7df819f1e0948de40f91f30baa19c4a379236a9a7175487a453b8ce20fd422786a90cfa44cc42d91f3103e14ec8cd54d1895e102421e86da8a77182c29d4f7ba14a3a847bd54bf8e7e2024a5f4bf58d462fd2a67c4f924412fd63508bf4a3171ab48c554cd80ee031c04e53fd8d5a4ff2a43c5d708a6521aa65c6b723155326344933ea98f12b43f554c59c1e12b22bbc1690aed530e97993faa94352841c354c186f6198aa5fd49b112952f626e8459093152ee0b5944ea597076496554b987424b62a5bc18d1c991f5e3eb885ea62b1a2c98a50eda1da4b82a5ac6830be152ce2978560a96300dc01a85f084131bec1fa92470411479e28091e6a4e74d9c9395471a60e2162827c4ff28e10b26734905108da413a105c2590d5a0b84913920707924d0c164820b08ce4ff2a57c1d1053152b60bd8ffaa957207c23946df8cf61b7c870d0e10bd552a635683d8a94f1e7c41854a5a712029a87bc2fd0e0243daa51c4332331528612983b0a8d751ac1b9549f8e021ce4a4ec4ff1bdd526e32886f106d943de27f90f6952305ac0b28a908bcb1794347517b8cea1a948bd54998d4a2222a2ac16928a91f360bd85108f57198414c4205840a) (q (ReplayFast.packedGroup 6 0xe241dc87490e420bf439f8369064e4a7c181834b06be4a84345858d14aa33dc67f816906de46dc4648e0519c6138c90a82e104ee0a1c1e98bd927a23a4c70590a30d460934667846f0ca94a8618192a0a53f4a7c34593f30b1a306a94fc3890b1a33dc5c19137101e163c52a9179199e46fe0b491bea4f705a4a2552258eba146c1c482fd0b0e295467c859f19c62f0c57d451b8a360e2437d875507720bf42aa92251a421404a5f88c11c0a33c4532817724db168c68952258a360e243aa855514ca48942cf8cf0a44b1d5417e888b97862c2a324c88b0e4a4a7a28dc6490a361bec1dc82fd0eba1d6c0798d1d0b1e2984a168cda8c9319243ae859f01e5192628d83890eb60bf46768a6117862c1a28dc3890c920e94936927b0df6489433e82fd23fa163c90a860b05a64fc452c8a2f14a214041249137089e19e428d880d14be47cc30d919b14b94fc61dc82fd27e22e1ca168b7ea7e30bf439f91371072202c4078cd322f24a96280816928e949ee2c19224a4db19241d28389244a1bec2c7858327e249b489b880d101e45e495286a124f6334c864883929e6175c1698d192786346a952cccd28fe339a324d2250e420c9c1af867d07120ee43a482fd06d24a8432486ab242a0b8413b83d327a2198c23192a50696382ca38880b25aa228451a816917b951c637d82fd0e7e1fb444b8e030a022962952cc1f14762f0460b8169049a4fba324c64907724a949f88e030fd6431c8759159284b19343a653f194b249ec52952a5983e49ec60c46498b3a1bec1dc82fd0e7e19248ac949b0c9a1d3446187ed112e13fc95246498df60ee417e873f101646dc3f688c90c924a9652b8e0318394a861b483a6a4db2e1c93d8b80a44b1d740d84f698d5649b2324c4ff112e19243a64e058d421d32701c6fb05fa537241cc24910724a323e6c6a30f993776748904102fa3ffa5fcc24f05952c86952880e90db036c1654839875251a23fac275050a198a3e6c6a117f11cae27486e28a4b21ec3bf42df8baa0fd4a46414d8d2a1a845904131829a04c2079c0f318d606c629283b30df60b7c0d8872b079a2f7c3e683890742296c610834b05ee041c18787ef0fd621ec3fa92251bb91f363958b0110da345c41c8ce90b5e1f3241cc86d1a2e06c487e8d250baa1bec41c8cd523ce44cc39292a090db06c487e8d2505be149439583cd17be162466a886d1bbb1c4c69348398a021cf416f81b10df61a2499f8c2128e2473a395c1b105be1bec2848d2f0e761cac68b85010eb634a433e933f18420d2c17b88390712296c083830f0fd612b42ea85d70b2634949f88d26907337740d8472b9a5e1cec0d882df01e61bec390850914b61d6c694867d267e30841af834b05ee041c3958389061e1fac86388390ac2342427f85431c1a12b241cc5a919d24be4580472b83620b7c697875b1a5219f499f8c2114b643f4692858923761cac66a41b18aaa34bc58081b11a2e1c543e6cd09105a296a0d8c5551a5e0b7c29283cd17be2c041d986fb0b5a16ac6748d09015a13fc2a18125269a211442688390f6e06c40d987cd14b50cd61a5833497eb094c175482d8a02150c865472ba1fe2e2216fc52507661bec645873f05fa1cac1c48a5b05be345c2808169105a51dca42472b97ea322c17e873f0a4a0ecc37d90fd1a4a175452d82df1a2e14047b442df94b62fd416f8c8b05fa14941d98b010b560594701880b0e560dd434595009c072c0417e873f01e61bec39085090ac2342427f8543024a225c70191871c09469e126839101320b5c1b683a928492fd616f8c8b0a4a0ecc37d8d2d14b60e546c390f70a0234242d58d1685bf322c29283b301e634bc1e9882f29e20e2452d82df1a2e14040bb8d090eb62fd469442df81e6520c69286830b1233543ad8d290d5a53d45c4824f05c252048d386e105be1b72a7ad28d0492026433c880d103e1f4ca3490d305a6076437085f1097e0fa423d548385fa1bec3ad8d290cfa1ab42c48cd50ce20fd4a798b8927e6093c1708c2129021b841a5810719d212fca41830ea9e74a341248841101953c64178ddd9a5e1d6c8d28d28905f1554697476f8df63772281c6b92629114628180d9089611443b7882f09ad53be0b48b40a9bb0d2ca62c107071a0c3aa4bc2fd06e921b69ff886d135114d637d8534a8d7150c96b41dd85fa1cf40ee54638d021b72a0cd41906d946ce1c991b3283346c43a153c38d4e469a6c8d34f02ce3644457504f8df6413a97ec65b0e8d4bce19180fb07b937761a582f7073622ca6eacdd5278637726cbcd9711694b1e1db93fa8413150c104528d872244da86cc23927b6436293dc3b918050b7e16f9114a4db13748c95259a832212291bc81106e94896101877f0e4e0cca8e8c39521ed469e33d94f4a22b111427a4dd58e421d846ea4f6982d2225c416880b0f4f4b1c1ba452581e631ac7b485251a5e0f1458045258e421e9c292911514b60fdc610810701e631ac17b834b06be1bec28492c90e2616ac1c48d270ac2342418785d709fe150ca6287ea9ed31c843d3852514b60fdc610810701e631ac1a5835f0a12469c7b483a326ca4d7c08f81212086400400d806902fa221474951a78a4a44548cbc57b0701445629287a701e631ac37d8d170a020fdc610834b05ee296c08391150fd60c3c1c48397266e) (ReplayFast.packedGroup 6 0xdac0d687630b4203ca0d7c1ad03ba0e540ed81af0df6338433a8743115e43ac6178b0c8a5b1d846a341b18fda220418692cb0e5906b60d785090fe621fc2cd81b1035e151c1b586fb0a121c8417e873f06d20c9c0d686a90cfa16ac2b08535111a14b427f92a51b0e192458185790cc6090c3e88c53262a0d7c56283d115660d2c1da90a48fa32a84a6d80991bf21f42296c88d035e334457e852d02ca30bc60e880f18a61ec40e28b84911b295c9528a228a6b14d40d6c76706d629842d58b0725ca343c1db8165035921fe3f985a106d521c654591d510e11fce0d786fb03b6077443f81b10a8e3534670888d109a30b40838e030fe21fcc41f88a90a2a1cb41f483f50c1649dc69c488d83b606bc0d88ce106d20c9c6298b9501320f5458681c3076e06ec0b28e6b28263f723e8c897111a1f4441f932e90ff076c1b585831a991ed61c68391185a35346298b948ca3167468a436b8ca20dac3b180f3035e1bec0ed82fd0e7e348c52c8cd3072a169433a87431a0e22d427f8def0e26346a328c6fb06d620540d782fd14462bdc1ca920c86d706bc28485930f6a19441b58aff0b4a4a9468347b58f6a19441c683911a42307c6298b868f6b2964328c6fb05fa1cfc280887f0f6a05a4328930a90ff0e24280836b0df60bf439f887f0c924a7ca76947f072221643898def184a34fc6298b8ca53f297487e8a6490ff06bc39f887f29da0e445bf81af19be314c60b487f835e29423f4c87f0fd148362808bc18e7e05a4a3f92db27dd0dae90681af03b60bf46918d4d19c20dac6168c5314ce05a45e08b94a41b06bc0ed82fd0e7e0e246918d4d19c2140487e86491a71381e1da8ab29b0f06bc57b92a519a121361a58c2c8c931bec324484b888613d2324c5d505be0fd433886488ef71d9c6a341af8ef606bc3b18d8701e506be0d7884d109614b4532484b909a1dec42581af14562d1c0838e030b561fc459e883f209d21360d78e070a5a212c4264e079096355e2c48afe90971cfc0d794ed0f6b1bec40a8a228ef706bc0ed8b0d14ce14b61db8d5686d71cfca768a6683bb076c53341af835e0dac0ee852d0362307c5628a3b0b560edc0b281bb035a3072296c1dd06d606bc2d08c1e8a4f3d542d9436b835e1bec40a8ac483bb06bc0ed8c2c835f4a7c0d8920d03ba0dac3b185470df6142439082fd0e7e070c0d785610a5a16245858fb31a26381c27f884b0a4d14b63b186fb05fa34846838aff0d121d1c27f92a0835f0da42d785ab19ce34840ba8aff0d121d1c1db81bb02ca0e247f28c2f0a5a203c7f0877b0f6a171c24e81aea41b077494f81b10ec62994426c58914b107761b586fb0a02077451187130a02077417e873f160a37bc42c920c86d74a7c0d8876306d506b627f8527024a21343db81aca53f4adc6c392d4a4db13a43704d87a4da1bec2d285a114b2341c57f839509fe0edc6c3526d8df614040ee856d0ec216949368afd09d2169c94f52d5a56e076c96a8a671a462c341ca859d076e43dc68a52d58df6076c28081dd16194ade2c792b725aa168469052d58df614040ee8b0a8ca3216442f8897236e194443a436b83b60dac6a685891a450dae28086fb03b60bf439f8d4d14ce314c344874702d22e541c4824910ea202c1b5880ea56f163c0ed8d4ca54b0edc37d94d8a5430edc293838929ad4a7e27f82fd0e7e077457c91cf10b2527c44b8b050baa14dc581526d960e077468e51b38cee46ca92ac1d5042d48360b4930aa3031a0ca5851378752434a876c06909e9371603692b69b4b112c8764d57a986380a617c2fd076e4b025e0c24927dd2a4e1a58bc083bb0edc0ee4a8b85fa483253dcd390c26351a128c251041d0f861f084028f4f20248bb87a685f71a0435682fa940f1ab436e4a038d5612f2448c6ab260504a609f8128911705a49df45df8baa19c4237c73f0d46093444443638e7e09243368888852f133461741db83b61d544458d210eba34b41dc92a1052e46dc9f888c91a26168c94f429783b61d5444592a114ca1d6c6a2875d1a5a11bc1dc82fd251a0dd444892d51726090c5f4838d0d021ab41708c2b242a0a5c36e86e106c64a7c0ec860b09d234dc4628cdf23e6177a445c75503b61d74696874906d20c9c1ea8b0b0b02076c3aa8a6502ca1d6c6a2875d1a5a11bc193888b0d0250ac5f48891236e23242cf92f919e1222e0ed875514ca1d7469682fd17260e442cf8bc319e120e692a874c8c2b533c70245df8df219c42ef4451a2ee15ca0edc1db0eb6114429ac67d2511114698e8a6087df4d348c092f883b711bc87e875b0eba1d1c332867d0d161a246948b8f0b1a160c3ad9137101e45e40ed8da514f646fc6ab41dba26e1d6c17e873f0df6076c5458a930a02534a0edc6fb226e203c8bc880b05fa1cfc95286fb226e202c41d880d103e47cc3ad875d1aca280c6e28a0707ea1de441c8099233614d40ed83ef08f211ec30a845088df11bc2aa875508de0e241dc888b0b3e4b74445875508de167c69083b914ca05a493693f1a36e232440791790a0a1d343258574a5bb4b54950cd2102d22992445c75508de0bf41c48cf11116299294fce0519e1489635682caa1470b84705c67d2429146e2c1858719f111be3ae851b07120ee417e922508de33e468b859119aa113c52d816925ba0dba237c75b0a36))))) (q (q (q (ReplayFast.packedGroup 6 0x325c8b385f10c1618a430d83e91a824cf440e916503621dfc5f585c30b7e1ab48c594db1cce3a5488588ac82531cf4533807d1a9a438464b85d50df204a44268c2d05ee46ec5ca839703c2065c186860f0fd6350425685050e3234520efc59119c1077639e92350a0a49e20e7d1bb1729065e1cb81dc825301f46a690e1192e0e843a3858d0cfa1dec6974105a1fa34e203eca6700fa14b2049c259256501f637b90e1192e0c9c03e91bf0126338433a81051a8204a45ca839d0e8622dc8f9881f0fa6065c0e78d3910fe341438c8d150dca15fc69141cf813219ec30d81ce832f026430581971a7219ec0e7c5e90bd60fa40ec90f0832f182c04c81970bb611e423d8653097e502ca344197813209ac86982d30ca653dc23b41298d4e338433a89cf13960e7ca2b94590d02094c8968163288a4f640ec81f503da34e42338d230e323454282944b10b647cca0493e70c1644ec30491fd07ca11a2082c09300fa438464b83270be604145ca839f28b21a04129944503b207d48878d390536183ca048beb10d6210c9ff41058126338433a91bf0b7a438464b807d0d7a1bdc4e789cb139a27241ce80990e8622dc45a88b923e6207c3e9887b11021ec40948cf309c61aac0828beb039e34e4307940903be17741f9859f1a46113c23b8197238e035c10d8192832f0d343968149028a065a0e7c25901321af433d918b089211e423b83e9085217c42f481d903e2182c13590d311220364326824b048e03c426b85f710620f7c3b941298dee024c6708675073a1d0c45c87b1116e21ec40f91f3013246fc225847907d2073c69c867b0251073e30789a90c4a0a7468241298126338437b8675073a1d0c45b881f0132112c23b84c7098211e41f487390bae455445c87b110f61f4c8df86bd025234140e78d390c1e189414ecd150aa2147c080857f032a348c10dc1671619073e1f4869d0bb217c42f481d90c1609ac2fb85f9081a08741fc82db0fce2062094c6f70cea1d0c45b881f089611e41f488af10aa21ec1fa91cf1a72348c2f4860b0c4a194204bc5052441024e04986f721c2325c04b91be820b09149ff877f1a72182c36f4097972a0e7433b80970d561ab43538cf317d6350412285810e86348c6c688ae812f2e541ce86770cfe13a431786e1012e040c22e84591a4633cc3a188af10aa473c15441038cfe462a04bc23f0c162e541ce86770cfe1ce45f582eb0e8622dc8f9887b012e1dfc3308d410f2e186c1f485dd1a71025e305867f10f61dfc6a0912b0c36198c6798d39089247b2049c67f237e13a403e90e1192e0c9ca2b80930dc20b841ec4093864e438464b94a928ad01f68df8c2d07360bdc42686f7053a338433a8743116e22d440f87ed116634142bf8d23089e024c68a807d012e11dc26385a319e5024e37b86e480fb213437b8c2d053a33841cd86750e8622dc40f88b511020bdc3f6830f061a22cc68281050afe348c73c81030ff216f44e689c91a2a154403e878704360cdc094816723bd01f642686f7064e1c841af8c2d00fa1d041d8829d19c20e6c33a8743116e207c45a888105ee1fb4187830d11663414082857f1a4639e4081868104c61af439c89cd13921cb4706860b044e0b3c8fe8781235a141c679909505c20a1c5f58e972932024c0e787709cf31bdc73c872d086210b49e64e79885610bc9e6429d853a1604691429d85ee0a74154c58b1a090a761cd8739116614043f587ed10d222d4321928680fb30b41cd82f7109a0c9c390835f0dee1ce48708c971c1246fc8bd8b9500fa33842c585811a0a348c4598501298d01f612986810736382439c89cf139611ac33a8743116e22d43f688b3061a34140ec857f28064e0414e8e791a460b84173801b00fa4e248a38beb11223c2c84282a9293233ca8dfc7631a5d45ee33b839b05ee4b9c45b88b5103e1fb4459830d1a0a07640f0858b0afe34e46708d230cf617c404c83e926794386390832706d206b40ed8d0521c2353437b91bf1a5e1d846a3917b06be213461683ab24161a04533839505fa162c2bf8ce11a4619d40b487431ffe22d445787ed21d60c3443a81d9048651128bdc1db21c235343b08d47237e34bc37b8a6723aa182c9058681040e47f469c8cf30baa183c6a086a70c5e1b7467082e122f62faa8eac1db21c2353437b91d524172e548d98b0ca3ab076c8708d4d0ec2351c8df8d2f14ce0e5437b81ad1a0a482c5f58a8b236e22ec3a1866f0cea4752905c6810d5a093c17092150dc233cc25f84e919c219d42258743116e47cc40f847725c202441f4829925760764a048d38a3ab34e420b8ce0a37f076c9ae90e183b6299c0d68d0505fa1d048708d2f0ef616443da867d19c2161c69181690c8e024404c8b9518a6213461686fd237e216442f87ed236e0c34545887503b22fac12182e1053146fe0ed81ad1a0a16446708a670b0e46fc6914647889e05a4323919b903621542b94647889e05a42b9885f0f6646dc0c988750b8a191c1b550e183b606b4436c58d1a090a6e356824f05c221b414d50d98cf64f0c30d90e0a14b19fc9364e03889e22226fcc2e721b1363639e94869b0f0974a1448a98e0a3632446c67f297921fe382919a8fe719cc99042cf8e060b3a3e8c44f09b514d6035863e86d7113c23b41dd8ce64c840f0920a835f19fc36e41ad835e) (ReplayFast.packedGroup 6 0x10c02382d0a7e31d845ae4a91952251cc51653ef85fa0924a0c53ed846a084a9f3c07100e60d929e6c07100e60d7294fc157253d4c766a3931d1a5d4f0e18b8ea0a2f745ec6a54e09992e38246a653bf873a2e52328c7050ca14e5664b938f876a31da9aec7f329f21202999d38f110919463378650a65f453491e5321888a1b726cac1bb14cd1a4e34986971b294c763b28d4ca63301b40358638a4c31d9c9305303846e07e2977cdc5088613ea6d5cdab1a551e76356879c90cf091443352e18cb6197c36e52dd9a9a351c3b08d4a8dbf1d5436f4dab81e636aa417c75d25b515562aa882f1a5515562aa8d490eb2352a2aac55526b94b6e0798cf8a5ab113c2298ccca417482c46052cb81e634aa79dc5c31e754ade5ee82d7170d4ad669487571a594acea508380a54f1d5c4dc52a58eaa26fa950c75d01e627b26cbcd970e854a7e18b835ca33f18c43198074906f1aac024804308b2467a400c6ab0cb2129c36d47bf8cee20da3cec68105c2470c37080ab29d5079e6488c950ec2324a002c14306aa20043ce87bf021a00140f3529184e643724cbc57b0b6926564ca899700e949e605180a90d024e22936c0f925dd49863af8d4aa4b349641e283c3157d49665e783c715bd2c861c880991642492292bd1a9281e0ac2445c2f9111549261c892b4a4830804a7d51e5a3ca457a156c69f055948f633b839d0e8543de1dc90f6a41b114c04b923d0945482e8bb88988f4f061c74d43758a0a4fc43d3837511825092901c8af10aa512a434c82107e11fde09287f688f70934434447588f6191423a51ed872619dc124880f117205a43a186eb06e5479e33886ff0e850fc62ea873f04920fc2156c3b51516080c90182aca3ab08ec0fc51bf84ba0e1a8d8d38901414656749817d2085464e95392e6a2cb215486385730c961d328afc69d22bd35c611a83468f131c2408383108c0b19d49434417873e51646b89257082e51721b0c69d081e175c3c4836122ca209c30286249bb722546ed85411b7d45ee03e8c76a2b3019401a803300c6507a575caeb035a2b6a8aac3a121f91e062ea8780a277184c3078d3aa217442c638512b990e06b4633510b835a3242883c6a9232543d637985708f6f169c67141b38aea217c3db81b28a4b149442d50f1871250fa2e3c1bb0b8d425634093189d2b05941b94e7984f21f0a704c39514cd36961dd9240908309144204d8d8db61b7407684f494f70ef41e18c5a939b0f1463449a98eaa2c2a452c099025122562a380f2837b052406b81bc911344cc8f3885b0e4a47cc43f47a9849a1ea22efc44b0bbd2206a1f8c7490d30eec1b84265a69e21043bc88b7103e0992420d34f108222da426c6ad05c24292132c65304c9210e072937090830e744204837848a0d8240cd46702651fc692991ce8fdf0e54883478187ea19c43c0450f89fe143a3f3c50107ea144a3e5c68127b61b82287c5410a1d1ea639d86a108962224462874c8f03130c6d244d187ea13444544771a4b214aa396c73b05fa43d48ac46df8eae350a328c87f23d61d0a317c7651a5518369a791b121bd1826356911e8bf31b5433145f3808200fca704551a7da2272296c6110c1a378a28ac07100de18e439b4507a18e3812132c26508f1131e261844b252112b6899885b103e113c1fa86712666479a206c16724910fe6222939487e719e404c910287cb473c083850123290f7e1d38746869b0bdc3848894866f00740108178861f20ac251409f8f521f2c04f430d85021f12154c70f02650a762278679013211dc214933c839f039417a41b1803e0074a1e412990fe0fd426841058d5a18ba03ec07d1a9a04a468281b1020a213461682f714ce1bec3a3867d0d161a0c53d8b95032e34e2082c1b121c2325c19392b1025234140e7807d1a9a06c42c18d2f0a8e162467092f303b2041437d83f5115221cc8f9883f114a143c28a84ff0202345418f8719069249846a041cf836204a46828a6700fa35348708c97039e04040838c2d0646076487e8d39053a22a4187429d866e21aa0e7c129036201f46a690e1192e0aa40e78d051a46140419b86fb106e144ca64829c839f299c03e8d4d21c2325c6168397039d0aa60948d051a46140439e81b10df601f46a690e1192e1c8419382a9106e0c3419b835f185a3824256433790aa348c68294c919c2513c0b18d76861b04a40d8807d1a9a438464b8349109a0c740ec830d061f5324670430d907a47cc68288a902090aa60948d050a0206c437d807d1a9a144428985471a5e163c14ecce107ea04120d8c1291a0a1bec533807d1a9a438464b83890742213461682f7020e22cc3f587f1107e06c4691873d0a0221a482785d71a2a1c646a041b1871204a468290e1192e01f46a683a1185a1bec533884d05ee22cc3f8883f0fde207c08383a3172a06c4670904f1a2a16a467990e90b3a34ba0d8c07d0b123532094c07d1a9a04a42c38d22825301f46a690e1192e04a469c868303624cfc616429b84b20e149ec81728497207c99e4247814e504c12f8384836301f46a6859100fa35340d8858d1a5d086e00d8069023106c63bd807d1a9a438464b81cf19c21bf41a582f714ce0e5c0d881d9061a1fc43d8929d161906c6670867914ce02641cb8263064e1c84181835f0dfa0d2c17b807d1a9a04a469c868321c2)) (q (ReplayFast.packedGroup 6 0x1f444d39181135e15dc4c486710baa26e402b893f0d461cec8d291bb071225e42c188e1049a19544cf47d187ca314c4a989b900ae24fc3ae89bf234a46ec1c4870d12f226cc1de88a1236e2324455457787ca26e402b893f00c60184018803700ca019c2c88589111a26544cf898f0a02114c8d291bb071225e447083bd049a15da240c39103c244dc24043e580ae24fc00889c50ebe1d6c3e883e518a626fc4d389230b1e52c43ec898912f2259453d88e105fa469a3e8c6bd00ae018403282f287cb1d7c0318061006200d4032806711b20f94345946d22e60a641c489a712f2090c470858d0b1e0ef44ca89890b0646f44cf43e58ebe0044019803707ca2474498858d0b1e199c383892711a2249408383f51ebe160c36386cb0fa224b246cd1810d7a01840198031006a00dc03382d711b2283c4ae81e11cee41bc7a888e909fa275c236907091d3164447989ec91b3460401880370b1a163c47488f503c2255c46c8e8912a923d6019803112be23d44f889db020e026471948e9806600c401a80371cee41bc7a88933013223a447a493392662742474c3f5013223a2798c4cd20e13a4e1838e929d030ddc3314e61806a00dca49484180ae0184018803500ca1a3412982f305311fc6083904e80230044031806100ca019c4ca92a523ea00dc01991f08fd71c043f84011a54e21044b292a50fb2254c01b91f70e8200444d7867f0d0226243f589229adf0ef49714841a54e21040328057001e0c9c1078741006200d401b8755140a4a844df858123ee1c340088989135e26cc34083f5040647e4491906b1d02099c8404a0580ae24fa420c8410e821cec01b8755254e26fc4cf895323ee004428082f7135e1a047ea8923116a4b9a420ca050e021d0402b80370eaa4a9c49f89bf12f200448fb94870cfe26bc49188e110822622502c7010e82281495380110cca1a049468922940b076c4df496185ee3f5249dc7010cea494c89948f3820e23ca499c8e5020e25523f5c3f5219d1cb647b810712c1082e382867304150f9649d9181126509963828701135e46044e241c9a18e1faa02bce6100ae00cc006800b006e09948c089af0392248c9038d6f18a626e4470897912a61d7c08389a70b1e160c4c4899f02f20fd479841c99cc209948c089af0e0a015c0318061006600c401a80370e5a26242c4858f133e269c3af89b903922384446898f0d42473c229917907e225e4a58895303c2041c79d83e48e5b4cfc3968a0512c94cfe1329181135e39841c488e121fe48644a94a059cc209948c089af140a1f6499f472da7de25e41248e6104ca46044d787050baa281402b872d09fe1c3c4cc53ef9cc209948c089af29624cfe4a990ff11c109967308a0500ae00dc4e292a70e02481c8fb8011124652644d7867f13120fd4867895324320e2413288e0a51b0ee41c993eea19f4b9c8f590ce9e6305a479851a18cf24682730c057006e281401994a10aa6533c2c68587230226bc2c894c300c601844b289991312269c4cf875f246a26e442f92070cfa46dc49181c911c2398494681e112f24cfc4a954cf940a528401b803300ae47c495054c98dfe1b92a61c71114094a868fa89c49cc300c401a89991312267c470850501320fcc2e28e60940b015c9528a048bdb19ec2f64a05938a530c4df8989140a015c2c792a0a98f46044d754c3938a2814a5094c3137e46044d78889133d530e50280570b064a844df4a0580ae26fc3aa8a05138952fe4af861312c128162c689bf00ae1d744d34a01940a184c50051db8cf617c27eac5d523b531060f08c4080af3f544e58057120d52f62bd817280af1c2c02b85bd221b018c019803700ce4432736cf4d1ce606047f240579cda1d040318061006600340058037134e06fc47091f1297a26fc4bc817102ca0e5402b83ad240e1d844dc4057806600c402b4e6d9cda269c2c689c4a21b1c548864e6d80c601842de81c1006200340058067138a23840dd85870b22267c0b9898902ce39b4726846d01323f8c491920709f9477e33a91dea97b0f34a5e8259001a002c0b98386a97b018c019803700ce15fc2d5910d8ad2147a6cfcfdd1b3e3e9a7eacfd522192e8e5d185709d130fd404c8e88a9630e8490c510da21a272a796ce371e8605f4796549b828e3daa886d10d29365286031806100ca019c4ca549b937e25e438b81ad12c952367f2850d1e4944364e5935113961c5c1e68259221935be1d18d6ea21b1adc031806100ca019c389910d291a0b42a4cc66f0cee24caa46c061001a002c6f485ad0179521e1cf92188d0b1a14a58548587ea433a9bcc1071e4935be127868b26f118a602380430cc2197416844358cf618a46b743e1886a0f82a41d147262e083aa3bcbeb25970efc5e84a79a59629e2a3ac279255149d6615875518510dd617e8374840b081409351c981be49d22a4c42f09a647242a447878a461e1a621c0f3188551ce3639472a26b090489a54738e4e350aa38c5bf1a5551763928d42a85b0e4c3a1451389fe144aa15c071023550a63aa8b448fbf0a9c3ef541f891e166aa0cc44326ed4ad628c93c295032a0495a40e382aa038c0e4540f8a9222542a6540b891e4e9a93ac2bb24e92e6611e82bb06ba2e641e8927528b150260ad9432a80734640f08b86a7ff34d43ae8d24976b1a5434d8bb4a7e7) (q (ReplayFast.packedGroup 6 0x1c1c45348278e7a53b237ec6fd260d1f6622290d68fa319aca47430d86360c323dcc2290f711e0614193e48e5b0e741cc8a3e85e70bcc1ce839b16d91a161ca8c2e8cab1c249ac464982ce2c1a307c817192111ee0b2847a8bef195c32c84bc8bdb068c0d58fac82db002c12e816c8bd71c34887457782b214649bb870f0ac50a3e13d828f0a1712ec25b866289ef0c841d844f58a624b4a238c471112a34ac2a08b3a88e32ca45938545165d05460a883430a7a04ca1fcd15709764f1a1a2c62324210c2e25480c1017a13ec27a80870d5a4f3a184c00b07f10c16213806485e72da451d42ef8e8a42c212dc07f29790826036806b0c7902fe34b840f0c2202e62fb8879093d019e1cf831c80cb00b49ab4061868a4e9202bc25b0172023a01bc4cd098a329a01ac3a10645004633d86270bd5002e008800b139500ce77482ab2051002e005870b0e2e4562018ce4d001f390c0cf8e18801b09141c8946907522a2a005c00b131200c4006860b1cc2003c104870b060900360058953001e00344e289890062248c1cc86850a1500c602b806100ca003c179800d10820eaca36400b85de263c50286a508960184033800f05de11ac27b800b00ae02fc4a9800d006600c401a80370aee17b478a8e271df23ae423883090616128441387770e8627122f6c0ad120d15de262800f1371143e330849885df00444e5800f13720bbc2d38765134d13ae3b2930880c7068c0d58fa0801f254c00889cb00ca018c2878367006a00dc00791db135d003e4df800f00ca019c2ec81978e2618ea007c4eb135e015c49f800f00ca1c4c38b8211136625941a5819689d700d401b85ec85df00344e2419784064222006c00d12a6065c90c400d860613ac0308067001a065c8d287470d1213f402b80650d160bbc8c08035127e26bc4dc89231312078416b8f308a7714ec2df85c31e9514ee7c085c51e9913ae0308197234a015c03287470d160bbc0068947142a2364498430580ca019c31f8057127e26bc4a98923137e26e43098304832f13ac0cb83a112f113ae1c4820900ae14ec30584eb127e2594545880d10f61dfc38989b289d7015c007800b032e0e841d2826123f208248c0806100ca019c3ec863f0cfa1aa4275453b832e015c1d291f90412136c4dc81970a761f6410483a50e260e841c48057127e248c16b85768a7708240cb8057074a47e426d853a8bbb061c0bd8e508a7714ec4dc455384ee1e520cbc2090e2e0824389819700ca143c1c482092302019c31d85530cfa1aa436e82d30aef015c49f89b312f22594156c24d0559154e0cb850f0712015c2a98577137e24fc4d9897910e225922bbc9851a8625c40d689f28aa7143c104800d221914ee00689bf0ece269a0cbc2090e2e0e8c28791810a7626fc4d789b311c2254c4b289230dfa183c17b834b032d14ee38982088a1f1c2c104450b80ae24fc4d789531246219c4dc44eb8dc222b4331430580ae018401a806504c60b5c0f082ef20e5099612281e1072e434a104c011139504a6101915e801b00444e5870b298e460402b806300c20194033800d1296234c104863f0252163c4a0412980ae08244a48011129a16844a281290b1a250a094c6130cce00cc01b84eb02520fd40c08f7e8413015c008894d0b42251437c858f0b1a250429d8942801b00440068a1d0b422824104858f0b1a277c4fa87050a7508260068011143a168450488f9230200cc01b806500ce350c31f86670b1a27d4382820918a6258c083858f13be0fd422787e71efe20f436294aa8413003447c8d430b1a27d4032805700c20bbc49b82d70412163c4ef4209806200dc744400d801a018c030806500ce16344ca400d8022272c2c7800d07ea2622006c30518a601940068067230218fc2c785a10a12018c01b85a50ace082450085dd13f50826280826511ee239410488ec84cb019c28480630ace09942a189fd13aa24a43338613114909960328067230218fc01b90bf0e26142a006cc530b42142402b8063001a002c01b80670d7a169439a88e1133e26648fc856712f205e4132854302d24062182c6f9230215dc1fa83050a76168428788ee860b1694182450b8c26183c50c430580ca019c31f83f50a12018c01980370ace195418286130e5a154c4fe430587ea00cc01a8037217e3dfc83c8e130a160c143244655806e52fc4ac85dd8a8642fa2bbc58f1311143e2c6850f00c600cc01b80670b4216944ad856713f6041c2a9c5431ef9143e00889f90b4227a21f2c73d0ca909962c7858d2302019403383e50e2618ec13284db8cfa1aa436e43e58022278c1fa89f884cb27cc1fa89dc802300444e283e50e76015c0318061006200dc0328067230224fc4dc89af0d4617542bb8923048a19cc13289890b2216244468995133e263c229915b239d09968c089af0aee248c3398057127e09142ea86a30e76018c0308033006e019403387d1134e1d744df8265132a161c2a9899f1332113c8ad889a84cb0f944dc867d0fa2269c8c089af0aee248c3398057127e09148fc86a30e7609941fa8781131e1aac36e86e10c1612fc2ee84db10e6113c41f899f0a1e16a44cc47d1a3020f944d78577124619cc02b893f048a47e42ea89b90e76018c030806500ce16347058995131e0fd4225888310d6206c43f860b0dc612fc239457787ca) (ReplayFast.packedGroup 6 0xfd492388a8920b0e5c08388dd813251ea44dc73d2869222e03892c2907f08ec1208320907b186ca744251849e09423eac67d0d521b6a3d6d389276903de01e80f7084a4932102c13f084a148ca0740af94f62f1c1dc8bd0813f4a6c01a400390b6217c8db886e8003087404f879b015e000400182048c930ef46d744ad846e0c721b5c34d1181063e0b4883c806b226c386818f107e00d41c4889b095a231c43987d50e7633f42c88cd914be0dac8dd8735171a309438787110e9a3434637864d0d22141491a82f728d221647ea82d3123634c21b5c8c710e6323c48e883c831f20fc3af880f14c2063c5c791bb18a632444458c26831f20fc46384ad11ba1d7c530859119b621cc69d80350712226c3ea880f0cf20264483874d120a193413881d903c234cc30e9166806b20fc8d2875f101e15b43a390fd0cca1a2c3448cdb171e298404c8907192219248b287ad10360dac2e28193031e0e5c0808c27006a0c7c11c940103f1241e0b4924891bb1d7c67f483d918e203c41e489b918e1d744398d3d11361d7438c8d10913720fc463875d0ebe350c33e88730faa203c2de85050e9a1934320864b1136216469e874714c60e2448388dd1925241e33e874707121cec39a871b237630a46398b9105ee43647ea93fe91bb05a441e483f907e16f43a48554907f1c343ac88c710e634fa256c8dd118e20fc256875f192221cc3af8d3b120e36bc5f24905a4fa3242256c83f095a1d7c0b48a60907f12b4463875d10e620fc4828169123a237e3868a62907f20fc28488c70eba16f42b685930cfe165449188df1241248e22c8102907f12b4463875d10e620fc48e870d26de298a48ecc8f02d2297a41fc501118e21cc48e8907107d247646385010eba21cc46f883f8c2a33aa256c5090b7a15b42ca88c7095a15b441f8905123a16f428485930eba1d1449188df8e1a237a491c8c70ebe21cc69d8c0319d624861d186ab08b213747b48f55047e0bac06f87970a7212f248ec56d0b7a14242c9875f10e609644838d3b27a2241c4398c0319d5241e386875f0eba350c12c85010a1216f42b687490b2618549e8935a920b231c3ae8c9310e61c3464748df9b5e2f9a46ec56d11b912b63af84ad0a1216f498948dd8a1216f42ca85bd11af438c3a348738d361d3241fc8c7101e20f41c4883f0d2a1a6c3ac88731a76233e8d28d3e90e71d74256870d1a9112b687e91a50e8e1a2469984ad19b520fe463874c907b50941b848238d4e19f43314821888a13f20fac39f03e9180e301910e8f2f11643cb80df17ee12f23d7c73d1c0519ae22d83e689a3029c054801b264d105e32a8709082d119e31386da882f13fca45431189a226b20f9c311137a119c014802b11be19ac4d6841703e6261c3d788230f6606540b3890483e719ac4d6841703e6162c4c98701252e24920f9c8cf005200ac3348677136e2484008862707fa07cc39584f105060a0403a88831c6d1ebe33a8928882f237c1c4839b072a0e744a88977124207d60fa841704a61a1ca2294588cd719bc37f866b10e6208441f8929124a261c2c589928cd700b4017866f120d081e313820688cf26742bf846680ff01fc0b84467937a0c4433588df07120e6c1ca839d119e26744a889771242515ca2c92f303da1c2c388846713920f643ab93fd136d19ae1888993133a1c042c089870cd6167c4c6466b8cea248c8b7874289a319bc48e88d2862326c44e189bd0b1e250c4a289210d16314c8dd87470b0626741c4802d0056134446e831111ad13461c48029005a00bc3d7897d129e13443848981126e2494335883d1306207c008862708ea0a04a7b47af805200ac0b489270f5e06524a1c943128b16344c94943928a163c4db89871286160c4ce49438cda00a4016802f0e7a1344227933d135a207440d90fd10764f144928249128525162c78029005616348d285830712264c4c388df133a19e4a3d893702d2250e3848977074225424a0c679267913c627882e90dc524fe340921d001647f249bc029005e4cf494789249267049495190fa9263189c15a492d908e13fca4f832f0a5523a61e188e8925300a4017933c86230be4188446582ca1192188c5010e125254a4883108f5f1ebc280883b2929249e37586e9005200ac0b4819524d61eb2492c501292924768f5891c924700a40179464923b00b401789078dfe1782005c00b233d2246005889089df002c27746b180161ac247cc00b22fd119e005846691ef002c89448f58016446a479c00b2201009e005802680eb002c03a4787827e1e1a477c6a30aa123b602d81be91d3080c46847e3827a1f8c16e48e5a3aa1cda470c6a929512366046846891a71bfc8b048d1a2be45c47024235842a4b3c11a87368a93002c22191b8824f04f4093449d827e148c24e854891670e6c8c941bd885e06f23f7c1690fdd14ce34c85328903092424048ab81be2e623dfc7390f7d1ed61ca87b4914f1c046d2416d811605b2182c041060922961e392ca90cf19dca1646fb8df64bd23f3c7050fcd083634e820c89a319c4268477b8eba1dea383c70910cd11961c5870680c308d4030405788ca015a441c15702b21cda16fc70505bd21be39f886e8a6719b429942cf8e720b3a43cd3d922450b561c882d490e31414865486b8cb64a0a433c2f92989210638488b28e0f)))) (q (q (ReplayFast.packedGroup 6 0x3a240ce81991f7d3a267fb81a11f150a5e35e8c3309920a5a309c61326fa34d2742c6371d0908b6115822c819f035406740d9819e03640688e709c5f00ac01680291c5d3a1608491af0ad139f655982d7154126fe26484cd199910e621c923893730cac198902a899f26fc4dc44cb899e132c58946138c264d4a73dc1a71fb5384e01e8e129c3f3b7c0cf8f928c7b18f431a823b2969367e01e8e1e89ab035426a49b99b3e26e476981ab1f0d39de1948f9e9cc3287426a4c998282326271bc2230452408a50ec0d9143908ae11582230452217483a49dd8a323d2a213c427213a108484f4427885a109c84d422d845a217610c885d13b908b6112822d20e5387e020803f1f75384e01f803b1d8134ee78681a11d8930d681d8ff903323f02058c0b1186a3942526cd3b1499380e4ce949a96973e640d090148bcb18bc5a54285850a179209cc143028204e47d140c5818a32e402180749b5f39c43628e749b4b3cd43628f389a7734ec0cd81991d5534ee78d81a51d5d26fe4dc89bf0346068475e4cbfa24a4f741e84b4b96be1d9c5a543258d8a3f0a11bc237047a0c925f1ce8f0d8a3a2a067cbe3019e035c7454be39cca034c81d40c797c63ba40638e64997332e46868cbe993f327c77a4d0d81a6033470d4cbf9ce2031c77a4cb9819e035c0648e26994f3f9c3628fe2993f17b482d4c9d9e961b147a74c99828e04ec78e489f83f20c8226ac89f09aa3c1a5f2d03b0d8a40fa4fecf650d8a3d824fccae507722c323d0c9fd13f23aaa182c237047a0c82087c10f060a1e825f1c0cf0192387a5edc9c70eae273a5ebcc8f190618946434bc9888e15a253dca7b0c5f1d843174bbf99e234fc1068d20955b1af45564ba384923fb25cccab317ba2f6c5f1820d17ad286641f8a1896d32e4416b8be6965f3d2c790819f1d7102de05b80ee955b4b7436f875b1a912a4678e8f41033e3aca545cb010eca2c2a543c6bd15032a0498e4a7b9a5a1d9c6a4414582820512526cead1e4a067c78c4a3f898a33a250ec0cb1de92866389863c942b3b8c507c19f1f2d25962e08964941300ec7664a058196034470d4787807a1e1a0a2c14502723eba500c13b02923c8a4fec19f03463c7a4fdcb8905ae2f7a4fcc1a11d6d27d615182a71d6127ce3658ea893e31b2c7c149ed87660ca41638bc693d302bc5f549e382a615a24efce73030a3f924eec9dd13be08ac10e908a93bf277483f8221212d277610f822d0452420a14fc225053d276e2e5848d1115275e1e383c5179127565148099154d228e4e2818b1145274604c933c93973bb47ed81a51f4927260c181851c5927169078f2c937f3e447ee819f1db926f61e08bd0937326e40d4819d034e3afa4dccd9f033606647644001854a00024dbca4b144605ac52c49b3958a30840dd8a3a93633a147ad81811fe526be52b923514b11fee101840f0ff526b60928fb8934f2984531872b8ece296a1bac50524de025a184c7092669056e0b5837481d7056c0758308820b1c04082872b22f222e4463893b8e8619043a6472b820a1404380856f0c8a192c136c743115e431c3a64105878e0efc1e2893b0eaa1d043a481050aaa1b7c6498c7317ce33749a186ad02c642944d382e11721041608287010eae0f1c1df83c5076624ec3a4826d115e2154985816302ce26b4395934118b526b61e38a348e574d0c525426d8e86234c4d641058eae0f149988759078e0f1449d85010022189c0ec89af020a19dc92888b7115e1f4c42a856f0ca609b438882d318c21cac635410596fe2e240828b66935f0f1c1d982fb114a2f545ef872b05024aaa4d6c6650e82335c8e291d31a662f8427482e12321269e985914d24a11fee05686a52352495c3fd8653061d267e21e810a933b05140a4814b1e810b36042808b059926662f393d51aa12656a06871d24d9264e638834b1a85263e76b8fd7033e3e2a4c6c4c507e5204640893fa8a2b2af428a498989fe4bc24c3cf2f1fba061c72b44898a0a48b442d881f0fa612221b0d3cb06c1122604c866d22064cf436583e9091209aa4c2c1691745260e5488af49303059c47745dba16e41dc2ed90b292fb008408c4979a03617147f24977899a0fca4b8c18102fa3d124b2c42f0a9d258e4b18a2529de2bb24b1c963149a059c65c496382ca05ac543495f92be41242df904692bf17142e190a6800b0894183800492bb0114023834690df02643368249089e51fc0b486c190b6217c40f87d3236e11dca3486c110dd06460dd930d02ce064442f46f58dea1e223dcc1470f71063e0b4838d282a063a28acea102421c3428a495b8492525a491c8171685003616b800c8f4f1e9c735904d031a3d123d3c7a70312248a45fc2fd049222fa4acc3a910e918e6386863892af0fd442d8859103e20ec99e818d0fcd25568bc930a806f00dc64f8cbe806f00dc64e84c91931254e4a986cb0d8e40724a9cff90d8a3ff21f2c39107c9254632d865727e5253e4a78bbf078e2b0a4a7c3c3078a2ab24a6c02f005a00a473e494b877a4e3a4a4c5d31095251e0c38e931cf525168219027060e3d1204fc169013d250e4a185c30b8a42d24a1d05d0b7e416a494d08f0b8640b2493c07300de158a1f2c2490cf20f92161c2c30952198a3d3c7a71edd249612683bd06e1248e7a2818b1c7124760c68e669153) (ReplayFast.packedGroup 6 0x47da7c1c3bf19293dde35683d69eeb11fc3704f7186b201d27b0c817160d064608381909ea34d3c4698b8a9dd3435432448a78cde229a770c7dd10e5210617b884084e748a4139456ba6fe34ba15ec70f0ad50ace15982bd0cc5029631b8503014927a63b38b08815f02bc9ca89e89d9b3af47798fab034a3f8275ecebd1dc2067c7ca4ebd83360664766400f82f6003a488c911160124662d4859292231d7c58645f3923217cc4884e07a5b634aa701c153099d2ca669580f3165106f62e081bc82830504701415b8772056a4b2c14912c90a7e0a1829e9a1b0edc70342858daa0a1245fc3b7117d28760438ebc9403035450e49998282280206bc0d71a19116e11d899887f7116c1fd40b98d3a02e26cbc7031b2d0abe1e082ae80c751bc0318ec303423ba2783c83318ed229638882a8877751dc45283bb192d1a369c4868c9df30e9415f4daba4c22176695882f1b55089e42e822684cf39ac13390269d9f0a9473f468d8d1a221271bce37204208948194ebd858244ba51fd2af26f6036c15f84590a0514b6077852c937f26fc51f4e8594ce1d7c52d41ff863e07fa730c01d03aa3dda72fc16502ce32f20bcc0fb02f1396e66f876119b939061d683ab051a0c820f7c1ef0be138f616190dc9c6b110c7e045e595460e44573400f830e003a063c5e5018d38ce7b28a229bbf3dc40be817b1c6936be65386cb0f25329e6538f351cb63f8a653cca71cb605f471e4ca79df23d2a296d20900e9013629693910099269e1c8839517250136296804d0e1617242b08109194e4dc2431cd030f431d8468043e187c24e3425e404d8b921c2c0268ca70ac1013629692330b9214b42bd870b023a1c5c9d087510e16047435e8fc30ac214b44e491bb1d0a499428b85b3009a218c38992c907ee0574749837b0e8a07dc4ee8be50c26142c4d98ddf134e3e0c0c387a09b4b00749f647fb87821fea5f1c37924652b3e719905a8a5b17242964a25959a1d845674a058e261c5c75e49f188ba4b42346c68d04fe198a3c9c5dd21a114b62968a248c5f2f944a98f6102f627c2296c7510a59179606a8a048a5b1e4c2c285910d7a1c4c38b870b25a6057492286bd02ba01342d9852d09663f52296c62f0bca14b45f14ca78b2229ea26ac4d51cc1108e64a87651915094612884230531283e7cd8ca70336283a653cee303323b3a51fca3f19a91e4e2e48793144b1c2c2b047938e1614642e48ca70f26161c53d47938b92013435e8fc30f26165c51290fd266e4f7c7428f070649329e2e4804d02121e4c45180a9266e29ea61ac2bb22ad27f67df8a62864b2f944a9819913fa1b2c19249fd97ca30d436389fc993b05fc0bd8f7497c73d4482f8fb1034e329a3c9c5c90e161e4c4f9c5190ac127765f186c713e51e4e38585c90ac21af47e189dd0f263f1428b8e8505024ae49ef8713134e32743098e411cbe369264ecdaf194e060464e4fd5899e17927e9c05f00b615a24eec70b0b92158428b81091fa6161c3a28f070b661ad44ee80430a164e1425c90dd010e0f9e12b83e701fe009a4eec70b0b92158408486bd1f863f4c3a285870b661ad4a248f071faa28545128f8313b92896512876714513f5638585c900993f4e38585c914f53f4625b92909f87110c2e78fc1911615a27dfc76114c93bc6051829327113b2e60b8cd719024d745bf4e1f9de2387c0cd81991d9528564c78fc31f7e3f0450a4fc5850e510a27ec44309f927f64fe89529f871b2c4c74fc1833606643658ece9f7f1b2c7cd498f931e3eee7dd819b03323b0a7ddcee9034a3e827cdcfad1dea06947f149fd83323f4a4f8c9fd0d9227c27c1caf7099a2c027b0c95317ca3d840bd86c71f053e2e1c383ac9ec33fe47b0817b20752f968328be49ef31e843d381890342068c7634f519ea2405c0cc8fd09d47416c7d681a71fc538ce75181871ef1143e7c5850f1c66062c7ae4f8ba06a39940c68f3e9f03008444f4e87981e306c60681ad1851000609e80008a1f061c0c48e8688bf196c287408f88be023a7bfd10f06413df67208e5f1e7117767be85dd02fa38ca72fc1871cbd27764ee8e5b1c7a05f479a4e5b82f6061c72d49dd9fc639c40c089dc941328bc16b8a34939315ec2cb413193922c2207cc0f9026127263b08b0a938b017c02d856280030cb4000435382b20d4a2b3c03d141108b603680690acd08ae1449216844f08b4115906d044e425a451c8a3138a2724a5b8f249efb17747944f719ca6061c7954f6595ca0e545854f5f95ca06ec645411d80e60472720c17b02fa39023d1c6870f453d4e5318a3b069629027a8c19d03423e6a79dc15f26ce15a2798c2a3054e3b9a796c38d07363252791c31b05313c860a391409e3b449c95983aa9e3309e414586629e0f1c5c9694c999ee205ec8054139993204e277fcf4f1cea06047f3427b84f64af277cc1811ce13b7e12792ac811302240614ed78baa175c6f04833877e20ca349c6950d2526f61db89bc9d8323e425e4ebd8d6e49c275ccc61099a31aa758cfc521420cc4842429185224ee23d5c6590f553abe1f380269d5741a46784ddfa15241f41838f828a5b14b4a288dde9d53010401f803b1dfd3a4e93b84470c7938ee341941a81b300ac01780291c75033e06780d8941301045044e8f8452088c7a9413982723c6c09e8f409d13)) (q (ReplayFast.packedGroup 6 0x25c1ba885b0b7e1242796c3910492026433c90e496d70e545b54bef999e02645c14b9f973e2fbc6074c4ba56e347260ac6ab08b246941158f5488cf19ec2334bab9e5a303c1ca8c2a96df2dbc5d54b7196e62dc460a4b73872e0e341cd8b7c8e5b312c396839b16e544a68948d4ca2ff058c88e4ba19b2630fc6a98ba121fe362a8b9ccdb0eb63372886d10d19a545c6282850119e9459605380a9274e3f14a6d801f003a01b403586e30d4e50f431d5161983634041a58c64a21b2e1c60f910d19ed457e67384c519a5456e16b8bd8a2b3029c10d80a8a29b4b542b9511ba2363402728d43b02fe062c72842f185e21b6a748ce9127ee4102299c099089e14ca8a0cd3519ba5324688513b8d3e1eba89bc39d172144be60f8c690696347a302d2030c0944ae282896097fb13fc5fe5129873630b2893cd1d22471d8468f4361881e0d82880c6691a8d2dbe1cd839d16dd1bd638483970de9128e207882b10f6128c920915ea1873d4467d4c4b98b20e5c5de4bab98960e5c5d54db58dee315e62b87031be5367667a912b1a2131ee63d8d9d035a36d2807cc69220233da3e7c24928d21f3c42a90eb21851b06336824902d2403c22780990d81446e3ad8cfe87cb113c1f283910ae9443687f8d18a21743f499c91daa20306b468f473f871a0be4384873ea1db1c2417c81690e7e515237ac5d503c21bd2437c39110dd3a6e3ad8d1e8dcf1d6c67745758dce15d20bcd04d1d361e9c0be8179200d2dc61c6839116e1435e66781ad18c12566124895928d11bbe207850521ae48b22bac6ef0de21cfc2ba50e38eaa347a434c8692341141e28388aea1b71d5464950d98ca234e2492c3f517f914fe1de89248a53025c10191e4865f13fc20788b7116a21ec423949f0c4a457c197860b0a7e14a286bc85b241a21ec155915ea1ab1d5c68750d1955a3512867c7571a39432e1c688a0a16f4a548274cad8e021bfc65650b58b22436a859c505081e48841ba885b10f61c9431250a98e060e6c3a182cf115e193ca3c44f989f221ca853c70323bd355631380111aaa1cda490c67d234a1c344904dd7881e02e239fc73f1bad403e282927a9bbf04040ca4be59bbe2f927f3c1e501512fd612c8bf49e9f4cdc0544f399e7205fc0c18f4e9e733ce40c48fe6869f34ac1a78d28993b403c64e9054a1431ab4774c2e1282122861de8ee91141427e6458391171142761d18a36a1370e5433489fb8e021d0a4c3c9fb1a5124964928e0492e3261c4b88e6b02f638e25f2cf411cce06047ec4925a1aa24924eec95317ca05f44ee5097991634bc1de8bde816b451c05a49bf937e34a27e4c6590cba1b6a78ec40f06e93c5e47c8eae9e2720045014ef19e263bc40544f13892e1a32780cf1d1e463e2a508ca7b14213a8e2e28f168f071e0c33e868b05d9357e4cc81451e99130e4df8ced0986336a309c6131a6644ec6a14d55847207da2a3cf130a8d13ee038806909f52d2e7808ea28a8f35542a38d5e957f2d2c7f2905d034e3eba558cab1157d18ae2e18fc8886b18ac21a508b83a64c0a784cf091dd537666ec905d1bb23f940d48ef68da312a436b86d1279101ee03d81a90fbd422625d93c88ef749843bd5085877e32027e7c2b307ad3f36151821d05b125a64b4812513cd35b63348d6c8db303b436c88209deb16fc77a4fc98b7e3f8a789c5450a823562784cfd90352410a020c04100763bca780cf01033a06647e64f01a02606847cb4e758336066476341278656049a03cc07b00f238a25a5cfcf169537666ec901503363c4a731c5c5203537660ce81a31dc91a1e07d802683df1a1c0f740c9827e03225ffc291145b039c51693a68193052c7d14001819240f477b90491f5e0004818413b828e04ec7e44b27854e0a8c7804a2da552012a2face630bea39d2510ca35145a0f1c1e18a2094932c9c5ff4a2d94920f045164c0581ce4dc229ac06d0a692ffe6388dd916b92c9e63883b9078a2bba06ace971c960cb474140c9964e03540648f08964f40f40658ef695d72c9c5758b3a8beb17d47374bfb97f6151c2a08c0497f72ffc2a28bfa988b1c0437f87031889317e1df83c518bd2dae1ce8b6a97a7477457983c717a5420e32d82caa1032e2c1fa8b7ea0ff41f467a85471a212fbe5cf8bef16d9376e6ed8da30a8a15046d9507d8a8a150468050798e220f527b8c35b1ee141de1798a6517260e5c61549a7a0ee269c5bc839d192941de5258a2f07262992130d10f03a60b1c13050758c660d6439b44e789da139c03a507380e243b2838cbd117d20e5451a506f8d02460a55bc7931c6e08a46ef4ab1956e2abc0d68ab0a0331aac26e90191ea941968328d42a0db31ac8708c8aa0d716542cb8517111941a664881691a393d666a18c710696309a0edd17b191231a40ed8d1e9dab012c3704ecf85ee0f0c8da4e239daa388c15182a71c39388e7678e229dab27d40c08eb79d6e0a8c1538ed49d6f3b741528fee93eb27d47ac82a51d6d41968858cfe8ef71dec6a1430b81c20c2a823c6a9282140fe0af91a2a057407458550239f1a3b640cf8fd8a043110c9e9501d8ec62c22508c4eb1a8927be1e18c0293b327bc50883f513b140669e484bc9ffb14048eb4fd5899e24227e1c2e305ca01d2133c267206d3f0606184ce9f7f196432e86e09f371d645854f9587d2) (q (ReplayFast.packedGroup 6 0xba4115888f115a10f428f42978aa60a5c2538e968ed71d442db429783860eac2c885531326518c22293d3018e48cc35e868b0e82098c9fe827b1876388414b87490ed61fa638b835e8ed71e4c5f28ab70e520b743f4876a852f070c1eb8971052e425a61dc5170be230ec74b84450b5e04740cb4c3b8a5e16d22a9c1c324660eac2c385790b124ff42a98ca7187609dc115918f0d5216e442e85bf0a5e388261dd0471875154e1d593fd0aa648cc0e1884b1c4230ec26d85ab0b5a44549b48be50e5234ac83e8d109877070c42e83d7052e25c2425c5611b8a16a442542979e4e0eec586403793be13cc4be8e9d18762dcc14b80371ada0be46cb4c339d3a2dcc6ee49f58d9e1b549ec497d93be42c44be862b0b7e3982494c57b114501ee2b08e2100f611c23c7ce2116e6329a153cc331dd90a96073878f09625122151ceb702f627d209dc2a5054600cc2e1813a85473adc4fa82a3054e05ec77342a592520a9484c85c3206d0a9675b89f5054a05ec7774e739f1e067c76d4ab1834206747c747e1a09a3f2c0cc90068f1f123c279421b8186086c060409d891e113203cce1305ba46b43f0878f1d1e3a347418079156202740dd8e729d1f11c42158e1e9d073a3403c809d1c520a947414e8d9dca533472e49498ac204242c2894883971b8c0e586e09c6f459c93b81f7004a10026edd3a929052fee11190668fbf3c447e581a5200d01ee6ed83c717f501de3ef807b00ee39725b9c72928e12dc637086e30d4e18ea569ce8d0a752b0ea0f88a28f4b1e945b8817f03123ca2557ce3704523a3c111817b1fd11e9681a8f5d02f63fd2213caaf15a62b0c4508ae2827752b47b14127931e11c45b980008163159c26780c7084e04ec3c287750f361e940588f051e06049c761413b819204ec81e40f79d1203da7bec1bb13953db608f92eb02413dae8ac85851ca501fe07d807e9eaf4f4474b4f498a5e0132212cc71084a03548244e9f850e3a2c1d749df9d3e277c0c5817f1cb93a5e2d98b458e2a16da578d04902fa3a5a323c54b16322b7c578864716892d5e2e18b570e4a1ca48254b578a9617d45ab488d911a11645fb90189e67165456585969cdf34ac4b18af58e523ffa4eac4711c41264e35486ab0b6d152e4ea8b18884b350c4c987290e4e42e20c0cb4915ea2c747968aaa808314245f28e210282147c394845b1a5638bc2e180410a9610947378e5903023d22748c1831fc9149e38a852698273ccc3948e90959714744464993932631c460983b7159535e66bc86df1af5153621791cb0a993bd677a84309e8340f42df903a9e7f16fc6944f3d8e4a3bfa0e8c1d1042114b641a85f1050214b279bcc271a863474648882719fd3cd6083839728f53cce7b587251ed93b3e8368d2a9c9f32748bd8c2117be31ac7678d26987b393c61e4f2b98520e346494f278eba324c1de8be68ef746941a7c77b069d3ac612992a894f74b7436f90d0942329ec5088d289d4f2eac51b90769ccf399c7588fcb065a4232736c7270e4a3ad2731d0b522ba459a1ffc3ff0a3d396672c8f33030e3f82710ce211cd925f62e285c31d4e05f47314215842a085c037897c9e3713cc27d859102413bfe7be8efe92b30e444ac4eb3994e16fc2e28e6c9d231c9c7c24345868a083a128c65b2409075634081d504a20d161a282169d1b17142e1817b20353a2e8ac85911ca539960728e649ccf3ac419583291f6d3916722818b02fe390a722ce45030a3e1a732d183289107560ea94ae9ca7048408f806927451eb607387ac993b34ac64e8c20923b3a44a23891c9c7f394c71f8e669ca705fc0c58e529c9f3cac0c4945a923b24748204e3f830a3f62718ce8b1ff205f481d4b739ff605f474640f7a072399481b9033207a3e847eb902900520ca410f80c901ed26661148b72828b26640a24da99e82308264ccc991e79357e13f82930cc52a4e5e38a9317cd10ce0798da8885b1a2c3449412828b05146af813f1e3510a62148433218210b485d4e219c4238fc0be8f369c43061c0bd8e5c99333264718817d1e4d32660c3817b1c9d2dce10e8f5696e33cfc7eb4b6b9e6a3262214c42f0851267698b9145058d050e7108eb3030e3baa0a0c141133a050a198c33120a505265b88b7316d503260a480c89d3f414c74f900c9e9b10bc7f84ebb80e204620a1d0490286051c7a644319c523aec77b4429885210c485f4433885610cc85e4ff1885642ba7b9c61d0bd13dbe826900702f63dba75dc1871d753d061c68c8a9933326482843319ee6403206ac0d502fa40547f883311f3139de73b8fa2923b24747a04e9f82fa3a7a74ece9d201605f48284f2b9e5605fc7a04f3f83063cfa730c1851ce107460e88e609e9708ec0fb45fd8bfa1aea79acf4b02fe062479a4f4b9fc6060c7a54c9d869631aa621cf39193926fe6218d2a8987130c4df4f6799ba0d2c6304eb5a0923dac0c38e96987b3ffc7b3817b208130ce75a817b1db51536217854c866f1ef419b4297852e30ca4c2c2fd13090a5e2de82971879460e072947503c94606241851ea27b4e249b550e583c219cc13850cba8ce44f25f6c0110502246a4c2c5051309151e5f68c9a80a7151c04c805292bb017402d836712b91bd617c86f49b1b1a9c33e861b0a6e363421e85e897db356c8658bec89231d8c688437588a6) (ReplayFast.packedGroup 6 0x3fc2d685850fd2065c619932b20e6046400d8751275e133a09dc13b20850776315897882770cb48164037803a004c00d8255112100060009337006d02760b48afe806f04ec01b809c827704ec01b81d18b2a165c5088acb1d2d065e8158b00827704ec34580010e8d04ee0009233006e070c451809d8b2e121424785551422264c78c9046806f027401b811f003604840348abd000204ec0518589032d04ee0009337246600040e18037013a2af409bc9df01ff15542d5907f1c0d02760009233038615e4494803701fe065c2c481dd069e217409b93fd0b520f5c04e8b6b21622b4c29d85bf1d2102761a781e9013a039c94c879500e61c640e8813a83bb48cc0008037038624a407f81970b1216b403c84f309862daa0cbc1c31756507c8588e06826f15542dc834f0d161624355921d289103fea5980378b0e03fc2aa8ba70b0e161405887e90b5a040400092330b0e2eac2c281c3006e15e49fe821b2656070c3a887130e2e133c10a902b1cce2b7207fc0010b0e16140e189290aaa02c650880798d021aa4a24913d11a9000607f800100f202c409b8121023e164c011801b1d2e01a4038845900a202ec1a786b50b5e1c4c20c84bc826f02c474b80ff075602c403c8001174e4cac91981370b5e077474f8a3f032d07761d580ff026e16bc28e80b100f200045d3868b2466070c0ee828f0972142c2f88277049e21ac29a89dd0899089e3a884ce83bb03fc09b85af016201e40008ba7265648cc0e18751099e076a0cbc19703b72c040e189e90899065e0e18153942a113209bc001069d02c603c800101fe2e9c99583ab2466070c2c385890af2048408f8ea100e201bc03480230042006c20080a3016202f41a7874f0ea21c4c38b8715262a08ac2678ddb0f4618d44ee8471084902c62d6834e80f3000407f8ba726560eac34582632466070c78d82a5093612c425984ab094e4c5413d822b018e054c2358591090e048408f8ea1129a17c4037813728fa03c41a793ab044e1d4438b87150162133c59489e900f1054e91981531e3612c42538663048612cc99581c30b2614742f8834f0ea21c4c38b8715099e184c06a41538b0e16244458120800303fc1d5868b00023a7c13f81532822264c2c385891ed9054e9b587ad0036264c2c3811e80030eac00081530b12264c55b4153800203fc1d5868b071248cc0a9904705a60b841fc932b03861d443898717099e2acc5828ae5055a2b520a9c00101fe2e9c99592330386054c090811f1d42164c0378069003615e49fe83d7275602ec2678347165202bc4a14153800203fc5d3932b07561a2c91981c30b0e264c2da941111aa0b8486e83d7099e1c740578943160100061d580010b120a5a000c0ff0002054c09085930b5a41ca0a9c0010d520eac2c38e97094e08ac1d585871d2e0eac00084db088a4f4c30580ff0a3a161c354932b0d1648cc0e184a70b5e41bc281827b048617c43a887130e2e133c06acaff16062bdc5598b0516122bf456a844f0baa1be433882030d3e1bb40ee400181fe2e9c99583ab071248cc0e181530242047c750859300e201bc839857927a616a4355850304560f5c9d584cf068e11c421380d50001054e07f932b07560e2491981c30b0e16d42db84b3094e140c1eb871d099e076c8bd8ab321ce2b9207fc3ab0d1648cc0e1819701fe0a1c146827f02a60a942308589092a07942f8834f0d5e18d4317811c88c3065c07f81530b2615e46af84338e9e0d3a152c48f0549054e1d580ff051a065c345815308660d3a226cd431a1e34a4834854512f110ce1d585910cba51242c38433010616cca2f852f0a3d10ce035806d08c216bc0848713284242d20a9c0ff0756161c6af81530d6a4c7a0a9c197069d03fe0cb83ab0d1648cc0e1834f0422113465380ff0b26047436586c50f263bfc0a9871513e1054e11f849904561abc866411d8386350c21992e519fe309c834937881ff070c91983ab032e1134653834f0b22154c07f888f03860d3c81f8be508fe0d3c02687171eb103fe0e19233194e1e4c365863d038648cc65387930756164428b84c3038648cc330834f07561a2c25b85af1fa604740f78e93106a187c29686b102a603fa2a9c3ab0b22070c9198197089a329c1a785530d8e08aa2a9c3ab0b22070c9198197089a329c1a785530d8f1ad4261455383861e4c365868b04f6154c31ecf3f1c41154e2c8834f0a2e17c408e847f8b5e130a08ec1c31e7604745f2932328e63bfa226c211069e11342c9848708fe154c710863d1dfe4bfc21e879304561abc309463d8d16111431e86af04f617c49ef45538ac216bc977444d8b2213cc25884a70b5e08ac71a87931c4210f477f88210e26082221ec6c728b908461a785890b5a13cc2618ca6832f0eac3458197050e09fc10889930f5a5042108c3ab032e28fc13f82870b0e15e42c4918f27fa357c41186a90b72084429782e987ae070c42e82e9128508461eb923326d6212c226801d00e6084409dc1c310ba04ec42e8be70eba2faa0cbc5531326065c2c9843d156f504413b8f56887b154c0cb8593052f137474b41978aa6264c0e1923307561a2c14b8ca728221b6c14082e1087a065c447ce2116e61fa45f2419785ce1a2c28b84470be2065a21ed233038616d41eb897105d31c740574297875616442a98993052e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a92093c12706560ca47238f8902fa3e7a093c1c5065a39fc816817d1fdd03c6728943880a7014c00080f10702014c093932b038603c42678041000228441a791bb0e264d44176821b102e1d1435a84b321ba082419241278082014c00081c3102e0d3c7a48e2101e225c48df871326a21c5c10b835f19322f94194872918e503c60208751069d0226331850b011101de70c81871d5901060e1804100a6000438b935106be0aac2088219060e2e9c147819723761d448df87150e26085c1c3824304be0d2c580895f086e01dca339387024216445ab80d595e2401203bc1c306be086403d8713042e1c540cb8ba726561af426d860b1e960354238812701e201da06ac1970a3a16442c3833101a91046155932b0002014c020935103861044267821b25660e1c259867d07f20942208c75100810aae020871706be070c0298be50432070c02988a30002010438b835f17ca3274147935103761d448df871312e2085c54983871932097c155834b1f510f7e56f8add0ec62b821a5c0c307f222f405d404180820d1e8d28554868b2f3c5e5854517990cc633d941a860f38fc6ee4219958a2c241a58ad4829704f40a58fae834f16d48c685b8834308640d381a11fb108667d1819d1f1907167d38e4902fa3e4203bc0771e1d01ee8ca90008083010410c80530002155403d81c50b6e161c090806f00d22fd41c341c58432014c00083870aaa086403d800100a6010484e932b038a19f40e186612112133c177d17b08222c220e2d34328ce04842c381438e3a16d203dc1c300a625c403d835f17ca45ec64e82ef0eba0f14639407b8386014c4b8800126861c7403d40418432014c0008555008207142db85870b1204848398142838b4cac08085550cfa014c00091bf03861aac0e288bd0dc21b7412c90dd09c2182c2678307068a2e9c19887191c9e2c243ae8b0c8663014c1af81c3099e0bbc2aa85b50b0e049c2388f7b164e2aca183c95d226a35c408e40418aaa19f410c81c300a600044b880410b6e16e42c385790e3a462c8bd882f24b101062aa81c300a61e4c10c89710cfa000484e91bf0d5607147aa88bd0dc21b7412c90dd09563d2c063807b0a4216a429785930e3a0d7c557804080f7070c2aa85b50b0e01ec42e428f8e8a461210cc00106ee070c02985550cfa0864355850b038a198c23184a7100216d411f828f26562e9c623871d055a0bbc4af8b0085df45ec64e875d16110ab60e18063193a44bc0b381dc851f070c0298ca70e3a14bc1af8e2116e62f9210cc0010b6e16e433e83770af21c744708662838b1aac33184a70dc1057695684ce828709441c340f1843a2fea031d02300c63bac0d28fa280c7066c0cc8ec480a7014c031800125921d441a7805300c64692029c063000203c450893ad139215ec74b8acb1eaa41ac26e8459052e014c14740f1942200041be89c90af64f443b540638af63a5c1778001055a1d14031845901e25302031c2ef00c603c635a834e80c715ec2c982ad0e8a00041bd850b03860c1c24d82ef07460de41c4926522ea058ca608449011a12d407880fd01f60d3c38985af0e2e0d7c03180f30286257c897857310be1ecc7ac876719ba2c240e28b9082870d7c0e18d2b193a39b46098e99030e412a079c04d1ec1018e2848f4b0c6a4fb40ae942728420b447318219028638bc1af81c3197232744c380f31f7a3ad484980632122132c3c34307894e12c4a6042ef80020ab41d1874506f20dec2bd92651f6a1af44c98e972982126c9e8850b112212d440084a70b2603c407e80fb0c163d2c3708509047e0bbc38b87130b5e084c16894671792050c07942a586562b520a1c1c306be257c29d89431526050c77a82ab205e2dcc8184143936617142e1830720f503ce0e1835f027232e464e8eb5160203cc548842f09ae20c43cf8851021a050c82282051f45050e0a182a515210bbe2da871d0a5e1c6410982d10386393c4a1917b0eba4962156ca11139200041bd857b1ead0a960d18946811b02342be8172852f499c9f1428f8b6e16d426e8539140504769d4834681ff1b3c36a887881e72b3c59785ed193e061c71340538e261ad42d78459097a2fdc28f4001800248cc02980ff051e03cc14b859103860e9c729940b16d6047436586c50f4a50c46214297851e03fc02980012466070c8ac83a701524da461e94430f4a01ac03690fd0c7e51cc62140f381fe014c00083a7173e48cc0e185870b123dac05493a716d64da46e280f2851f0a3c07fca110002014c1d39233038603fc7298555158616542cd86a9223e460c12840ff80a603fc4c980530002502c2cb867f23061b8207fc001074e2e7c91981c31ed616142aa940b015216ac5b59369021203ce61e8b730661014e00083a7173e48cc0e188a3174e277c07f8a11052e048475086372872014c87e8e6f087a51f42e1905480a7070c00083a7246628445cf8589114604845d3920f21fa014c0794297838648cc00083a701fe28442c8858711462e9c4ef932b173e1d1c1a787e91cde0bbc2e18f1b096639a48208f7d0e52152a07fc0ff051f19f400083de81e734ac59489bf01e632ac6d384651749014e4ef897d0b8641cc73485a900a503fe00083a7038648cc45180ff1e663a5a10ac7e1156239ec7d240ff80020e9c0e1923311462e9c4ef8b9f0aaa) (ReplayFast.packedGroup 6 0x367c0ed81e5062e045428e8eaf0e2e095c65f8b4b157e03dc2df898683cb033c6538e210f26051464c85bf085e2334365821d142620c20edc50b010e12dc25c80430a32145c08483e721b9051e0638715028d061e10d8b28828f051c00080c3030e1214020940b018e07942c885890d120e8407985b30ac21ad40ed91830d1a01b40e88a15132a286431741d18ac211320c3c0c70e2a030c0a3859101e6061c4ca81d0830f030c0a385910ac2000406380f3044e11c41a2831701aa1d4438b8187054a2c22113c0c701e6089a174c3311611051e0638715028d054e5728b0115422bdc7968afe828f000406183a1018e03cc020838905d20c5c4ca814703ca13447e280a9274e161c084815303b5051e4ca814706521c5c3a884cf06a20dec15280d506632c042a28afc854b1ca4152833086f7061c394807a8653161c38b8751099e11c419880d5054a061a174c0c3018e01043a282e90e9e5292174c0f3018e030c174815117ca1d44389897103a2161c9c9813509ea04cc0108e2100de084c3948c99065231ca0e8c56103a2381a174c00101860e8406380f300820e241bd871312e2133c1a28587272602c40c0831505d20b1c1198a0485d30d441698305274238843928eff0fb2329c2df82e883030c845f2910f03010dee3a880c686a3191c69543458ac22752174caed16822c4c3e78aa48187031c02083ad01e64d4406182e914220226354867f04b64ab404442e98082030c1d680c701e64d442cb85ad255a1d441c340c38186031c0798995044e065a061c0c70e2a031c0798041075a1c5c0009351018627c41a8834502a204cc09a832100de01a4a33801b2756445c174879286a34d4450886a90cfe198c12f834a868b0eb40cb8a11099e1aa433f8e808187031c0798041075a1c5c9a880c302a204cc09a806f00d2519c00d93ab01521e4c05d82e98ea232647118be513da25c2061c0c701e601041d69351032e284411385970b5a4ab406091570212030a0c0c12715a9031e0c085550b1216dc22c8689018e0d3c29c90188303031c0008555074203cc02083890e8a0ba44ca814703010bbe91f82db06161b44356932083030d3c0c0859310ba16a438e83d505de133c55f85bf169648fc07086d1222a281a0c0c34f0b0e1c742db83d51d9e096c26781810eba191a174c5550e8a031c00083a101e601041a78345281602a4a5289930d5a161c6e282e8868b1c741ea897105de20cc8bd425b896e0d12063c55501e601042da85b90b0e16243a280c7132a096a063c5b50002010407985550b0e16243a285b90742096c18b84d10ac216d42dc846300020c0c1a78dab068a031c586882f16110d1635584b302974f2437040c780c6133c1eb83d51f9e0a8419380c70296263a12dc561069e217435594a503a341fc71040f381e603ec12d800103a20e8491941d181e615ec0e840f3868a1c542bd800101e60d449d640f38af600040798351874205d2079c34500820eb44e4837b0af616cc4f886b527a2530424980f30a3d0d16000923307421552198ce4b1f5e05f47cc432b8d9e17e2188c08314050b6e25984f2855b111c4f140c38d52022433f85970b3616b428f80c303ab007c0ea42ab8b2e0a4e9e885b684ab19fc7ba866283ab19ec33f804f22261b8a0a5c11d029506860d0807a829708a416d91e106a1051e28c94b2825b387c21584211d7a418208ec147029503f64b880b195aa3434572404180020e940588287052609fc0208a11023a01e207cc311138502c60588277008200041d28a110d5208ac2bc8f570b2d02c60e1804100020e7c1d280b106361eac38b871501f21d4450880538d521a0402993fd0cc609541a584cf032d02c600083a514220104000839f074a065c05885270b2d02c691987930d021aa436e90470af216ac2d68717039a4ff476f894903aa0f446ec8e2312e226f41a2405381f61aa43409506808300041d285548003010402980b1000203f409691bb1d16070ca058b6b26920d7c61e838325921d4c10482ed1eb21b2c3d242098cfa0aaa096c0b10ef6014a058c053008200041d18e8b0162014c00081c3074603f4020871726a207941768745281604b42c8804128160d7c0e1800104120864594895f1e922c1a104c2ed102e3d2470381bb0ece2da47a0412d83d202a405394a500d2006c3a986af025a0824267862f160d079633e86a906625292058c05300020e8c020834f0162162419585b681631d148b294a50b0e264a029c0fd008200040f480530aaa4d24058940b03ca4cac5d38f6b06be0ab40cb41e5808202c4a05907700a603f4000855526920d7c0e181e9187a086464e8f7d09ea42c2058c55500a603f40208001146e094c3a981e50161104633f8ed50dc2094c516405380a601041d88293050e00041298555023a2842198c6a90cfe28b48d886e0865719fc35591b11ea903f6020800101fa0cac216874686570cac1bd83a3282610cc0f2432b8af64f84216899305573994370411d8d523b5207eca110082096c07e857b24ca2724242849702c60244000899302060794a60916925520df483b806b26d204741078e6718d62b545ba8c0d18ea06ec45942438dc2504433f941280974ef460282530095014e5088041076201e42aa40418082014c580821b93d22c1a0e2ce7d160d061e82e901502fa)) (q (ReplayFast.packedGroup 6 0x11c614482b2816b036c05380a9058e007405a444d9f8a036c21b8a14865f205c6d780db086e1092193cb6127e22d8a017c02f019d0a16584854315f9033e2cc85a114f500be01780ce8303288c1df8a4a8283288c1e28a40819f16642bd85a10b3a167c06788a307cd03663ab844d0879035e17c90f8819f16642bc857b01b21cc41f381410e4238846538be5085e035c38883210c061c3464c8181075a0f541318281019d060641f832128b20cbc3c9941d0c6e0bb414281330566133c0c040d787560ec419792b30f260a24115842f186a0acc06b85fd0d760f642ff832719323aa48f4432f8d963d82067c03f12e2033c7e68792805f0cbc017444796160e6c562432f851616642d0865b0af6167c238847f065d0a2e1459442865f111c19783e716d61e943658cdb192233b46a28d47077e1a841ca84938e0209b2242c411070511fe2cc857b070911c62cc86570b42196c32c80db1f8a357c77880a70d1e01ac00e861d0b3215ec3888213059611961ec8f8a88c333143288cae84db19d4136444d898a2c8a097c757025e2cb221ecb170eae2c6a017c5990af200ba219c3bd1495109e1e28bc687270efc642402f81b616642bd85a10b3a0e4c01784270be24fac223843d142a205c2194447961a07443d28b6b0d962c1a213c5990af6036c3058427085a0a34219843d8e2210de09992eb026910ce83c84ce885b197c1c24427a8921c3498c43e783a2299a197c41d1a090a367198410805f16642d0859d0b3e0e4c2bd80db07123f141f3865f0d2200bc30e85f10d760a3405483ad1f161cc40349343114a0ecc1978425942a205a197cafb08422cfc5ac8b63164a2b8c555832f24a110863a688c10eee4bdc585402f9f8a0e242cc857b01b6182c01786b30822108468290d91a99108620e84211a8a34dc5f48cf107ea13140568f14884319443ab8d32883b340c3ab8cfe88232bec2088b550ca22d8a208cb0b025f19443ab8b4e805f1a4432f80db09aa182c5d493190d761cc405182a1003e006c20e812f0ace104450a802e88230e2420883890e2239041c383b30e9a2cfc5998b5916aa2d8c5718b25065e234a208c8c5118247cc43d877707fe21fc59a8b4d0c4a2c7a1ffcb2b11a62cc21f3cd5f29490f7e9ed823b03f61c44a2c83d513390e4e670838399be1d5c66d435587221b021a8c5d328310d1e2e79020868b09d484541b5836a3de219bc20113d90cc626f8796819b033424e43298ce2255a177c3bf10210ba638288a885bb15ec7da42ad991e28c41c98a988557510419042a5a2ae30d41708f8a84af299412ac75514c5090e49382f4844f3a14530421d94b2297c5118a57041a294a108c3c7144507460e88a6083cb205c51341d18eae2992084c3910f9d01fea0988d90521019e000804100962654029c151063d012e020800100a60744354804b00ce51641c2824701021f0c208406780a60744354812d00ce074402091a500fe16ac35486e10cfe165a03fc04103a2014c0338717234a1aa412894111fce269c08490b11a56322c6358b011a5a2e2437b91b280cf074402986a9028d012e00080410d5201fc02586a90e2e090c9f2878105ce2184033407f8d5205d403f857d06461e045ff824283b70a0c2ab41878d5a4ff4a52414b802a016c08d412d81ca460c93c402f825a00ba0a3c0e7091e49e2017c98f00c6387c114811d005e496a09bc7510701014e02081d1234a051c45180530b2a16ac4f9813680a7051c02080530002228c08b81d10e2e510418385190e260c748878751234a049c0a583df0da2133a029c041028e014c1c0875103a1014e02081471146000402981d10d5246942cb85950cfe045c38b818720ae0d920c3c041028e228c02991a50b2a14644ef80010d7a0c0c0788307019208a43948d2b1a3e324c1aa85c302d220147ed8e4d0fca0e4406882dc80a7074402081470b561d448d288a313e6277c02989a7042a0ba2029c1d10082051c3a891a50af2014c4514147808200040c3857b03a21aa48d289c9275a051c0ed8337046e0c8c38b831f27420ffc8c087f52605051e0e88187008215ec0a381db81f6072a0a3c041234a1aa44e493ad0af6010400083230e2e0954128831f04724e840a341d180820d1a0e5c17526c20dfa0c3c18701f615ec4c988790cfa19fc4e441878082000449492331326500418f837d0646061c0d093030cf61d443a382aa83430b8419f875107b1061e11c923306fa0104a7181f90cf6198c19f875128a64f9c1ec9385115a0b2c30186e28297277c4be93728083070c02041478a3e121c2cb40f38d52072a063c5370395030e010811a808303cc00080c701860e840a38ef900821d140a589950342061c2d6857904220bbc07b41a1932a05445f285af0a620bbc3c74187932a05445f285b3096612dc12d9089194e1e4c5b994731c420ab477f40418002030c0a383a1018e03cc0208689029716242c887150295054e0b381651911052e2d985610966096c0e881871c0e1d9c0ee81651925010606387150002030c0a38ef90742031c07980410ac21d142c985ad0af20bbc38b8cbf01ee061c1088b4b157e0c5c5b981a081ef1aa40a540418002030c1d080410b0e054c0a380c301e6161c2d984b7096612e406386b50936000477c8043074201043a2825b2792142c0678087143a) (ReplayFast.packedGroup 6 0x1a0490e893f100e3dc408b8160837b0f541d689a7042a136c05a82c91d3a06f44ef4499893238248ef86ff1a710a6e388802f0afe16ec38691f7053614b429384df8d561a041298ee907b2361c26f452d8b761aac38691f7268a0f0c293cd23093b2bfc68d8d19170e273443986ff0fba48f21e1c68128b221e4a2b429b805e15fc2dd870d23ee0a6c1e1849d15ee31841e2848487871aac8fb83c31dd20bcc26a87030dfe308a28bc43d0e061bfc62a43c3a3ee0f641e18d870d02094c26fd2b3112203ec8f8449d963a358c63c8d731872059c337849c8787145c1e187030dfe253c62a43c389be253c1cd90a70dca059c56d83c31571145e28b87030dfe1f0462a8c4913022b2228bc4df0a2e0e741cd8b6f16ca260454f45178cea1b948ef874302ce22bc59b90c710e5137e396843c853716ec355870d23ee4d1414d84df059a0ecc242caf719a233842428cd889bf2bdc6688ce117aa059c4eb88ee853716ec35584df059a0ecc14d42cd84b2361c1c381731bd20b3416882e304250a6e14d84d50dfe2c0c69c8d0b090a34c214dc389073a4ac414d81630d022e145ca847f1719137e1ec945709be0e2426d443d8dca10f48ef44db896a135437f84db18d9137e0e592b089b72c0c69c8d0b02ce0f1447744d58dca477c0b38afc896b2acc5f08b6702ce1bfc1ce91de8707370c95d8bae805f12d46a284b514c20e0c25a8d430dee00bc2bf84d51aca19d436f8dcf1686205c65d83950e8622bc8758685262113561c184b509aa2c1c6a185a5102e1bdc0b384db05221b9466d44db9aba32d41ca91de89ab0e0c06c8383096a059c40b8d430dee35e436f91df072a332225ac38313fa0e0c017857f096a348453d84d5096a337c05fc44f0b4e16946788d13098a02fc3898d3e89ab352425ac4b50afe448a25ac7610969132e0b3911d113215cc2278d4e896f059c88e88990ae6113c6a985a31ac512d653d85a70b4a04c40b386691cb63444677914d0a0a13148bc8605131a440c45c8c2917224d1495d8d350e2e479c6398135031604947d644519182113c22844a795760ef464743279fbe3f8c2368e4c81b30364193449d8a0a42a224cc167130510f60b38b3e870700bc1c18a610e1e15fc385843d0e2215fc63884991b9a2d6c6dd881702b6331a24ccc710afe347458390d5102e056c648448582ce11fe34d8550887b373c5ae8df11af6113c40b867519921fbc3888a4887071c2c1c1403f807e087c790438387ce1c3c01783830afe503421e847f0eae2c2c3ab86951a42344c64a8153077e154223fc7110afe05d439085090b7a11fc5b18dd31b8231fc0b3812510e23e5c7c3876d12ca2144465447f8afe38245868d2318ee054c64b91050d0910f6017857f087a0e0a238c3c50aa110f638885bb08423384586843d01f602346f48d4d02c61c4420e8d151a4631dc42d88590a0a04943ed88470c0a14ac616840b27d21c341ec8beb1a82515c1e08893172910f62108ce1281a4ac42268d151a4631dc0b381251f2e3e4c2368e4288431a543ab8b0b18ea348468983c502ce154220ecd151a4648d467043df975a2e7491a8bb2870747c40174273a2ae033e06f8272805f00bc2cc85a107cd00be01780ce825f283c61a8b4a805f0e0c097802f07be16621c1c383005e04bc2cc87490e224dd42ce857b0e6e4f0c45883d51492108410a82911a890e0e017812f0b320e0c1efc71126ea15ec2d08737278622c470483d5042a2c321c1c02f025e0f7c38885990e9215ec2cf873727860c6445885ef07aa1d5c1c18cf11a6e476426285da87bf220c090433d835a2902159cf3d1c4104be09780ce816b02a4a21806b016904be017812e85230e54648412f8b3216842ce859f025e0f9a146c33d256504be2cc85790af61cdc097871102a20a341ea814d149207b4210414d8c5e05346218fc51dfd0a36a2c88b1062a17bc347828d0c5e0cbc583428d85da09641598f8a83db25c406d84ce825f16642bd812f03da05345838d47184e33b464886a105dd07b609785990af63d840a6c6c50c5e2dac7e28ca6825f16642bd8f3918863bfc1d58fc5076218bc41a881716b62c5c0978b5c805f00bc06740d98dbe2d6c3ad8b5e805f00bc2cc85a107ce166439885790b3e16842bd9375029a1074388870d05220c7430181ed060e0a341ea89a7024e3a7410a8c7101b22b8a146c30726ea182c95d8ba92632046c00d80bd07aa133c093828d15ad07b6398831d0e1a036c2688283257607b2148c70d0e220e249ba860b07aa0eb495d8ba92632046c00d80bd099e121458641ed83da0a441ef86ba883b4dd4090811f00d2006c05e80a30e220eac20e4421967231c45ad8b2d23a22bba20ec3d51756133c74e8b0d01b20e0c52490ac829b16642cf85a10af616743058711087a1cc4210823f25621664386857b28b24dd41c4831b029a507440b8a0f099e1a4c1d9841d19c210962628cf2884316642bd92b10b3215eca2c870d26ea0e2418d814d102e1094349841104b20e1c1d9841d19c233cc6a08d15089613146eb441d883a1d5c3a68d131d5634fc27f87ba88234ab4232414d961a2bec1c184110be2196c1c383b3029a108221ec7110242047c034801b017a16642bc857b26ea182c95892b307120ec41d983d908e21094586843d15f610448a586910841))) (q (q (ReplayFast.packedGroup 6 0x181c166443ba2ea129c37186010875129e9329303094d14c62bf8de9282645d493285350dc603bc8ea843b0c4623d408b8531064514d62bf92652606129c0e58531871213c4293d0e30eaa4502278c4d909bf22bc42a841c89b31d0c46986f71bc9129e95f8323063a045c19f944088c315cc44e844f1ac110de6b48dc7189e31045d84085810a3602214c755154e2c645a88c4115990f7e5a48b1d0e5a36d48ef429b843e473214cc72d1b6a035ca2186e3242a182c3328743116e22bc8f98855096e0f7c6e487f318a1035e3968db501ae45e445c852681af12dc1ef8d6b1b92310462840738d5619ec29b82b52836096c21d93451d8100fe387802f23ee00fc039923301ae16642cf857905361a049fe8791243e0a645b18b2316362d4c5798ac117a619c43d4429985320ef65d583ae85330eec1eb86810e220ef406d92ad22ae0adc14c831b12e10ef61eb828d059310dc26742b781b64ab48ab94e2853716642cf923323ee05dc1d689a70e2211846a6417796622d8c5918b1b16a62aa4579844b0d4221a206bc02f00e648cc01f857f0b761aac06b8681243a3ba412d9449051a2d8c7198b47167a2bcc5e98176851b0f5c1dd84cf281a25c206bc3ad134e2c2c38882c907aa0852039c03f005e01cc14685990af615e49fe80d70e22152a146c02f007e01cc29d80d78b32167c2bd91f70e421af42de871128b222c438684db02f207cc06b835b27861cc40a284290dc61b6ca21865b194e388477f8f8b054a0ecc15b8cb91c2632641108785238e473430c88cb1062174c3b484d91552082e702844b0a62231206bc70d161635346898d0318ea3aac69f8cf109fe1eec97c4073805e15fc2dd80730d0200dc06b94590e22137a06bc0d702c34d140b94073805e15fc2dd80730a72035e355870d24ca45d406b912123e1035e39b851f087603ec6f48ec0810b379c5de8c4118b101ce017857f0b7600fc9a28711026a01cc95880d7010a2c2a06bc7110d561c3412c841102c21cdc28f80d70c62045c7e18fbe82c30c5c8f840d78e6e147c1958117016e002a042c3d908ca133c32d825a80e71c449a2857f0b761aac386816322ea02340b98085140610ec20c87370dc601b403982eb23e20b3418b83b3119e34846a6847f1a2500fe01781610b3215ec2cf8579051a00fc10593fd17560a6c1d78b1d156a2b1c5738b0f16220ef406b43ff9ae632946ad88a717e50a6e33a86810f2247dc6228743116a20ec1d784f107560f5c14d84a715f62b1457294df15f90ebe1d5823587ae0eec2ed420b8b3215ec2cf8579051a00fc8fb8149075e08d430583ff0a5a2b1c5518ae7161e082c58a43ff8af608d4305873923ee0ffc29a90851d9514d66b18d73173a30e46528d5b09fe1bd21ffc57b046a188430591f7188a167c33a8743116e22bc43d90c721d60ffc29a83bf17ad14d64398c8f27f63092230c3d51066176a11ac7370dc63a8411a43ff9742173c6824235a886228a01fd1f70e221c3401f83f527fa08d405783ff0a6a2c721ffcccd1c0a23043bb855287eb1c441fa85e515ce2b5c5878b1d21ee2c421fac70d0e220f541d689a70a6a42142ed403f8e421c340f98711060647dc2be93fd015e08d401f8b0d07ea23043bb92f707fd0fd63a688730d462aea14dd0ab15f60fd458142359c120e548388c87191e320c4748c5a807f02bc11a83db0cea176c2308737007e182c14d92f70ca222dc43d8d3118da1dfc5f04461a786178c0f6403f8e421cdc305846102ca404c7ee8fef202a400421781b9007d176e10a93751edd15f68fb857d134e14b22bec71107aa0eb44d3821526ea10dc451429b853622bc86388731c0a361214dc74311a61bac6568bc31b050a362cc859f0af647dc14d853b0d02094c3c892b3070a0ecc1c4828d19c2154c45790c710e633622a9c8d319ad0a362cc857b0b3e0a6c29d825323ee15e4340912d070a0e2495983b30d22311433a8743116a22bc41d90c7051a1d34278cad116662d5459f810707ea144a146d1f70b3215ec2cf829b188a14ec12985790d0244b41c283890cea1d0c45790c725660ecc348874d23ee16642bd859f0536311429d82530af24ff4340912d0f220e141c486750e8622dc43d882b0d22154c225857d0b9e182c39b84f10dc63a840608fc51c420a342e9ca4d0a1a387a2e7c6511b6e18946f0457d9b4636b49878c008aa719d46c58d8f1b2630fc27f89248a970f64959453b8b3215ec29cc71107624ac2293c8d3247a2e2a14dd1f70e22516438688b105362bdc388945907121c340de8259070e0ecc29385359aa6358c6ba8c791ae6356c4c4928111a50a6e1c491f7053614b657d8af90a5a2c0c550844b116e14c640f91a085370e248fb81bd04b20e1c1d9829b0a4f149c283c5070a5b234c861452799c633ac7708f5089b74dd415485e3026a01bc7c0441181b604b405386e31b4a0b2a14dcd051a2a350463b8cf31ea213fc207869d024a22d44968770837b0f64232841104a2133ca3382a882f3197c470838682c300bc2bf829b02c21c441d58bab02ea16ec24d870d23ee1af41ea82c9042a05e40de852682f31aac340921d1dd200dca2480b102f10b26a0691f082c305d42dd849b23ee1af49a28711026a0f540b083ad134e085457f81bd82ea269c1ea83ad042a2bdc0ba81bc82c3) (ReplayFast.packedGroup 6 0x14e8fb807f0b7605d40298e33134e1a04850825b07ae133ca06851e80ff1c3c53291f700a6299c1c4870d0e224ac40a0816314b2295c23f8a5e80af4d141e1405394b2295c52894c914b900fe029859d00ae0e24029802f0b3200fc7198447060e50049a2945928ae1a0412994450e3a147c8ba83d911c2224403f80f4807f014c02b803f005e0fbc6a68d2119be059c227857322f2231c6dc8be9086b0e242d190a119e2269c97c888087df16641f7875508531c748bd43ef87360e541c48319192630a43408253268a0dfca2c871d02e623849ec405780ae00fc0a48b0d00af014c01f859d0b46166402b83ef082734840b38cf10d4222648bc88c721f6102e38e8c7487df438c3aa8cef19ba0fbc1e283af8e3a31ca02bc0571a9a16741d78d2307ff1bdc0b391df19c10ebe6e88d7f096e059c33a917923be22e462b92bb09b1015e2ce8d4d00ae1bdc1d786750e8622bc42a84b71a450fbe0b391df0dd218521d7cd6b173a4cbc25b40578b3a37445dd8d7f096e059c04c885f0f66377c28f4053807e00bc02b8052863344dc6a4430f8a86413c0808e20850b0a1457d430795420e7458542e7970a0e7468940538b3215ec2cf857900a60a76586814993522c22029c14905064ff41eb829d05ce0e2475382b7099e4dd402942e787760ebc95d82e70eaa1f343a688c519e22fa466f8c950bbe34da173c299199630246cc81650a7d0a6667786a105310a7670483af2576352c6a686f707fe19d43a188af21d60a365f5847b192d0a0e1d689a705060a343aa8b9319e20a7464a428d851a332c5dc8d99053b1a84879428d972234043068c928507352c6828d15192e150c427414982921a049fe827584a6516489686910d4e0a34141829d0eaa2fa46898d0304ea30aa14ecd4905332f9c66e8d01078e124a146cd4d2252082c089cd0519c234540898c2c8417302c6d98d9b1be635fc6df8ded25ee02b4225840f061e22da0a4c149231609649a1867b070e0ecc8bd820b05070e241c2420b83f61d546788d131a060fbc63a41fb83f62ee46be8d991b62082c6f141fb8a0e33ba0a4c14903f608061008d4884eb36e498087f084031f3439d8d03172633c45f48d1319be150c27f8679048a36e42258933118a31d4a44871b1a7d07ee3aa81fb070e196c32f92ad29b6133c9ba8971078e2f9a0fdc3b307b21c6c6778d3d17ce33745c886a11c0a175c22587bf118105266a693bf1a9607ec1c3865b0cbe4ab4a6d84cf1bb24dd40a8814883f71ce41ec871b19c234145ca8cf317d6350497b86a5048a175c70888b683df34148278d1482c338840a4c72917c9044e08390b725ed03d6340824f05c23c8c84a40c982ce1182042d3bf1a9901ce932867b28364f640b040578afe00fc01785bb0d56015c340921d28223ba48fe8073246603240428e331c12075c06bc39521b502162dd80d7161a021420540d787ae0eec06b8fc504b60a3206bcf6f281a0852064c68125764ae40f7843507560a0c13a88a302262242039c5bb0d5650441738ee90d02094c896807301ea51641c283890192149c69080d7081504360b3832681eb058c932808d268a07eca2283890192149c2a98b0a8193353467085171a4501ce34086ab225a094c95c81ef050223e41c280fb0a3d015e2bf85bb0936488c284803f005e1af42de805724660eb44d380c900e6149c20580f50606043207ac0f51a4101ce4d38d4d09be01ca064c6ab0936142435e85bd0cf648542f894db1146277c74e940d1e9a096c65c84d7106221440a4830701921ca42a7414982ae0c648d1410d829204346b48cbd1b8e313c5d883bf090104360b380f508c2403442d885f23e646dc42b8ccb19862df439287f281eb059c230885b10b2217c40f87b3236e215c6658cb71946330c5be850501320a742ea86f9112e0fcc0c98195037206dc07a810d294e135a042d4290eaa2d4458c94c9167501ce46984d9171619e46b940578afe00fc0178073010a015c83b83b1280207f410085271a42102c0b38539201a4d0c1af8af51a9108066a683b10b760a645864057805e00fc2bf8073010a0804214840b0b761aac02b80db014e510ca5285f704be1b8c3ff82cb03af348406bc1670a71015e2dd80d707124d1466f8d2102ce118429c885b22f209643e988c7070e0ecc02b88730e9a34fc32681d703b20c6c18a90d31c422f943948bb880af059c230853922f2015c4638f17004e21cc2098d3e885308042bf80d70712149a100c2011a990f7e0b38d22840315fc6a586f701ae0e24691843d09e235cc3398b9c81af0e149588381067e09441a2831c810b16ec355867b056a096ca6d860b010a506c1d89400810b19ec2f885370d564d140f888f90a3e0c6c18c89df07020c1c1d987291a96446469e40738afe16ec911803f005e49948ba941300e608041d881fd01ae021421b840b02c6118442c8539287e49d46898d37225631d206bd26503fa0ec40b180d708520f7a06bd26503fa0ec483b852701ad0806017857f0b7649948ba80730d5600fc9a293611bd222447608665087614c41008b63081726a45af42018b76353420593451bd24d840b186ab094e154c168871b040234fc34d85fb0a6a21da2a9cd210a7311848bc88c71b722fa2253d3611bd2058c25388c10a6b45dc2308d20894f1aac6dc8be905a2)) (q (ReplayFast.packedGroup 6 0x388464c8eff1972159c5268145001e08849188fa92332069492f4037807e00bc2bf8037023a03242d1871d082645ea064c51d0afe353406490a103ad03262dd81b3048203249a181d681930fa48ba84a523fa199469080c910b6207c5c989d119bd090633d82b50bce096c0eb91fb287e0d0427b41b387d204bc6908cdf0192352442d885923e6211c5c98c751a2634dc96b86790e4a4a120d0c25b097904be29b871e823b00dc017857f007e0fa438687110e1e16ec4988085023a348469f8c751a26059c34d8470823b36046f38671023902163408297100e45d420140378afe00dc2d1871d0e1e45ec3aa8d1f18e633bc0b3920b25f100de017851d0afe00fc1f481b3010a00dc871875502ce337468882410a0a51643029274806f02142dd9175025e0e240d08681006e094c8fe8d51270106863aa8318825f45d40b180850b760fa40d0824b0d0242848fe84a50a6e04bc1e390e324ea429c24241a182c61aac125941128ae0e7c0d0831e8497438c3aa8d1104831d5488e8cdd1722216c33a8099049502166918d4b22f60ffc1c49129010a4aac106c33f063d06ce2dd83e90e1a1c4449881b304da0a5c24e88b1071208341204297a14251642a5420d893a059c106866f238909b65fb893102c645d425284030e6e1b8c8fe8f1300e2199434088ab052e12741c4820d0483334468586ff09a9083688e840d22f21bfc4638c6d1a620f1443941b39a46338420e8d1518ee3b5c69c85050cea216c37f82cf23e6135461685e107120764191412f8eaa301c5e290a717e100fe0d9802f007e04bc2cc83e90b3e351466f8d4d19e21a547c187d122a61d320d9c02f007e04bc2cc83e9102e16742cf8d0319be35346898cf10d2a1f4440e881b1076431c37d90fb03663522097c57f025e397c66f8d211a9a32542278a7b0ae64bb40d9c71118e904be2bf881719be34846a68167089e15cc34a917914f6231c38890fb18e904766c08dd3177a12dc227809922d501ce0388400807f00bc01f80730b32167c08e875719fe336c648829119da1c041df86a104d90476017803f00e616642cf83e91a0a33cc6a38ce11c121f448b792f680e729ec28e857f2466054c039875719220a4497d8d1c80e7054c6a38d2319c2382464b814d0932429c8828c2f0bce30b49008c7680a7116c190403f805e29ec40b803f0eae338201fc817007e167c2bd859d0afe1d5c40b8053029a110420080230e2204d41978425025d014e1f481011a0a345467987010a264a3c3e8403f8b32205c01f87571a4500fe40b86690eae12dc42d917923e6207c45c92870eae33843ab86690a3a0fa4227847308f202643348c2d172a0e7c0fa83231a7207643629406805f014c53280531446014c5288053007e00bc38585a10b321c4c2d385a10b4a01cc0798a6314b2294c08e8a5681e71aa42d2868101e61b6a08ec6f70dca42cc15640738b4e16842d2871700e628d408e8a8914fe29c452180f98d3e103c3fd8125040603e208ec7170b4e169451a8a531482297c52b8203284503ce305821c80a7014c0798b0a81f31bcc3b840f3807e014c2d385a10b4a344c6908cf1012e21644238d130a0a1c5c63a81250a561c4c755408d83463f1a03bcbbf1a2501ce850807280a710dc01f802f0b4e168435485a500a633746698af719a2333437b84cb22f222e491e8b7f0d021b6c305820d0e263362029c437007e00bc2d385a10b4a16f402980f90e2603cc0ba86a900ae0234340904721421b6c8ab860b00ee2e6207ccf651612111c57f407782a601da079cc83072a118203bc11d015a503403b8fa8811b05d407c83ad134e054c74e900908da395202bc6a9025a49e4036806b01e5014e2cc80530e261c5c1af86a9268a0f0ca2993e700e65184371824101e5014e38b86a900ae1a048238079214244b436d922f0c1604d4046871322ae2e64029811d16122bf458290b315fd04760978e1f015a047202bc0f90e26015a08ec46d1c32385c0cc8e1a81f32c2457f8307088d015e2cc80730e2e1aa402b80f9071204da07cc50908c2112c0d985d70d3a0abc23780f9015a0474371860b07e21dfc43b91770f7e132c5c3411da2ae510ca339109197204cc0978e131c3e018c260846d023a38a470e872905350abe33d85e90dc2182c1698b9907e202b415741b39a7a111c68d405780ae1662039c7170d524b641e683b1268a0b3202bc07308de06cc1ce839b05ce2e045c38057081e02b4352920c836711bc932821724ba058c230832d015a10f435280ad0896344468f8d3d18e604943778505036511be25a8bdc865b49748c38b9907e202b41e0846f17c63c2c77d832d1d8d11be7868efd065a3b22230ccef19ce111e37b84d4854f228c06d82a6887b1c943938f0e88772bf45818aff29922bda21bc70b007d02760a9809d15c90fc66338c69041a31ba02bcb8d00ae3092029cce518c6339c6758525246900fe029859d00a600fc533857f0af6167c532875514c629545298a5107de06043888a571c0a288c46188470e1a29044c48a5e87df1c440a08e0511821ddc97b83891161095652590e11481014e2cc803f005e014c07aca6504aa299a03fca6d151a48d454140538e1e01fc38691f700a62a7490f8a6f151e2a5454c8a85149e141422786710d3615bc42d917908de0fc451c90a11465) (q (ReplayFast.packedGroup 6 0x10846a6403f807e348c2108922807f00fc2108f60807f02ac01f40b1a61644746d140ab9a0a36445ca4051a8ae01441ec4097812e1a546dd8b5b198e056c6384097812e2bcc59e8ae102d20ee42a8409782ce317c2a88da1196e31f428090c480ff205c5ad404f902e2d72017c3b723a10016058804f016216940588005005e031c532857f012e295c38985a700fe294452c86f70b4e1b9407989a680ff1c5c53a807f1451025e4fe8a60805f031c017851d0afe02c400285a713fa079438b871301562a3c5428a771456291c54c850501ee025a055c7130156295a03fca8d00fe2a5c522850501ef0fac42c40ab8b4e294c0558a6914da42cc53540ab8b4e294c38b80ab14c603cc52c86f721661b9451883991479031e38580b0817f112c3e884c51036209425040b1816216642ce800501ea00140588599017e299c2cf8a6503021c3452b8a5f14a6295420788d110e6230c4968711148102fe05f80c7000a095a063c00514cd02fe0588599000a167c2bd8a6714ca294452983ef14a902c600280f5000a1c442bf870f14ce05043868a5914a2295c52f84f924690216355865b0cc20682012c65b0cbe1b6a002c025000a013e2d08598800b00942d280250e2e013c9198005004a169c017851d0afe021408e88a307120eb408990a1168e2b845798b3d01622612042c02f004a001402785a70afe1c2c05f87131cbe48cc28e92930ea2015c07b8e591b3237ac2078dbc809f009438b8005005e00943a88085023a169c38986a90a3a15fc38580ab009e0d7c36d80c70c1601dc10c40858afe1c2c04280bf82622d6a042c8171a92396c05f8d20800b009438b802f004a001491985a70a3a15fc042811d11460eb408990a107a203f208ec6a900f2536c09681d5014d044e35483ad208e42848ab822b07a248bc09a84ce810b00142bf8085023a04c4089411d82261d8468f8c9318e634441ca83b71309044e1488d430dee347426a8cda81ef388407b8729088221f45f240f7829a0acc6a1405781b60b22002c02f004a021438b85a70a3a15fc08986a90e26015c055835f0ea2013c06380050431031e5f2891d22ea2364a6040ab8d521d446c39457023a0e1c9a8865b04a21b6ca33812b0555001608986a90b4e14742bf850900ae031c1af8751256645d446c9187009e1b6c07b8004809f196c147837e800b45d409580ab094a013c47981b5123a176417990531e8640943948004818f1aa43a88d8728ae04749a88387018e2064128411da2ea047437186db060a19ec0fc840327ce0c8208ec12b01560c8a089c5a70afe0fa40898131160d044e40b87611cb633bc3e88d1f1036215426540c782ba0e1a055d17511b2013ca6040858e16009202ac16907c900de04c8940804b00dc14e8025005e00dc04280ab01b2428434083e9018e044c2cc859d1eca0f5c08e812f00aa2acc57288a1158904be8508711040e02c425789711ede3f14371411d80e6122c20384af0046220c08d41138afe032638785ba818f1aac49880c8815700dc14e8085004a094c01b80d921421c441ec838680ab2c745b18b3f16662b4433a8bfc804b021401b802f0226009414e83ad0156015406388a280ab02ac2cc859f0b3a3d94039848b02ee14b41fa4025806e0a7408986bd010a00dc01785bd0e4202ac2cc93970a7616742cf870d11621c440f9817908ce534420384af0812136c32d801f004a1cdc371841f070e0a9423280a727860cec65c85670542329c7108eff028a326411094a3238e01543ba88130f32185c2078e59270638940be8ef281570c1c1f4857f0e1e16ec498843b167a2d1c58d8aa90a0a113c04c86790155044e01b80d9961a2c1c3ab8b0a815745ac9164085806e00bc2bd9233022602ac14e870f0e2216ec4988084815703642bd80aa822715ec01b830702260a7438785bb126210ec585411381b202ae3878711007f2c342108b06806f00fc0178037246602ac2cc859d0b3e15e4089811d21420f5c1dd897103da0ef40a88e41063d04764d383ad125208d4053944303aa061a089d37502261a0485083d7099e036c15b92ad0182455c0348f008227269c1d6828320f20852063c0a70152007ca6a40ab806e48cc01f802f0afe147405580c70d0242841eb83bb12e207b4089853d0b75044e355812d2429031e4d383ad1146029c0549443003e01b403586e3094a031c35683d707763dba055c70f0e1a16ec5fb86ab126202ac34080c9900e096c1f040ab934e0eb415388a301560c440534037807e00bc01b85990b3a15ec2cf85790192044c34090a104e9044e2cc857b022604749a182010eaa0c6414c411d82f206940978407095e534400f865b014e0e1c49482b307660e240fd41138b3215ec8bd871b2686353408e811303661b8c0de830505d619ec03684088227353489481131a9506f637186db28861a4449482b30712082a0d9c4411e8e1004190801f02a20cfc7e0411d823a01cc33d81b327761b6c18d842c836701cc9ba810108823d1c200801f00460d2c08d83dd02ae0e2467080631a9619d4391929703dd069638f8537023b101c2048023285501ce08f8121004601ca064c0370b32167c2bd859d005e4e5c01f85bd0e421c340f98711052e14ec0bc88b108ce53440de8407095e102426d865b004a1cdc371841f08220e1c15282312786) (ReplayFast.packedGroup 6 0xf8c8ba80a70e22329c4e6915f1c7205de04983d8823b500487e91bb0252443204bc04f01ae163c2c1858d012e1d141d083a3023a05dc583875b161105de1c4844f02ce15cc42d885910be207c41d87b3223614040ae83e902f2506c00e802124ca029c08f8e210a1a172ca3d846d194d047606b83a307421d141c4811d02ee2c1c550815b0912061e3878afc82ef163457d411d87460e843a28389089e163c2c1858d02ce15cc42d885910be45e440f87d310761ecc463811d0a0205741f48179296a3dcc0bb81d90c9a434c5da4179825e4ca49a3417787d2506c6c383b30e990576280803706122db208ec11d19fd025e2c1858d280243f404b91bb025205742c6911b21fa04a440b875b029b34d45c890ff185104a687e814c812f43f42c1858d2376025c094815d95f6056e5818aa121fe2b12094c58d089e163c0b3857322f2231c40b81290d2a43ec280844f0ae6216441d885b103e46ec87e812f23421c44636412f96da42041844129902e047634a90fb02271c44632404f81ae160c69185830b1a013c0948d050a0244cc42c883b02260e241d083a3025e2b446a58aab0fe2263459f85a31649044ea0090fd2266216441d885b089e044c08e868b04a6314ca268c54823b43f408e814da33a35da094d1bb1a0a04a41c483a1161a04be0b38c2d020e23745ca4129a376341487e8097023b44cc42c883b022630b204bc711012d044e08387e71a7103ce6ac8b191942359c2808167077e15c4079885f18a646dc9fd8c3681e72c640798b9b10be46dc86f410580aa1d2c48340fd90be46dc42b90df11120e2487e8b8a81ef093498d86f10f5d03ce6ac8b19261a359a06cca97148a29f45418a750d3a080c20784ff0ee1035e2e5800481ab086414280d4818f294c52b88e914bd02b616282c2805f0f0463b4005800a00bc056858114b102b60178a65015a00bc002858b018e295406b858b14aa298c52581ad0e2e290206bca230e221c0452088151495031e2d285a70b021c2c4fe81e5220e182c389821c8163103c52f40ad805e29940178005015a02c406385010e020f9c03f8a531496114c8e786a110b645e430a882b11720ecc2198867146a1e7451740c7800a00bc05680b103a201fc2808a530c2a05041088a23146a43c4082407f8b02162c2d1807e8163162c52a40ad805e299a03fc67f0b7601fc22c93d10d563d5480c853723061f2422f407f8cfe16ec028c88d007f1aac8c18f54805f01fc00285811a42001401f807f015a16942c0858b19ee014457f85810b161c5c63480b1005e3222058cc7b196102b603f80050b02348401f871700fe00142c08aff000a00fc03f85a50b4e16042c58cf70e16339c63480ad25b21c4c1c48d0704b20f3435b87010e7213fc0588849108a1ddc9a7874311a6199432086430c8a532c1a684a309060e0c62640b1a69a26246e540ad8b02169c673858b0b4a33dc05886a9214a02240968d07024a2f7405680c70a86347a063ced126ea10c2058d123102d01fe03f8b0b007e1c5c058807f007e00147b2858102ea162c2d285a715f62be48e787eb10b219a441d8b070d524294096870b15d60c3c58440b180fe00fc00285810b16169c2d2870b15f62be48e7885b22f221ec45c934f01b2031c35b83cd26a209646c380b1160e441c85289f501ad0366389803e818f2bf456a8ab302522c12058c669250e1d845129457154d01fe01f800500fe1c5c2c5870b02ce169c2d280c710b2211c05840d7a7da46aa058cd131a92340c9a68c7480ff00fc00280510e2e1694058858b00fe059c44c885f236e216441d858102ea162c6ce80d70d52429409680d9061e324c3428c7281b332143428c6481af059c44c91791172419406b909b03cd02c638b85a50161035e4318cfe8163059c2c5807f113221643f680b11a22319c67a876f1b2230745c2875128ad02c60b3889910b621ec2c580b1220e182c31281671132216442380d70e2634f49a68c6e81af1c4c67e40b182ce226442c8847102e1c4c3d0876118e6262469e407f8b4e33940b3911d10b2211c6318cef269a338a028c70b007f00142c080b11a4202c45858051016201fc01f80050b16059c6a48d032616217c8bc91b7118e1d6c6dc8d4517d2035c64a843510ad035e3ad8d450206116467892f90815031e44c930b1b1102c603f80050b0201448718005007e01fc02880b10b161d546808cef239e1a840a49179118e43ec1d740b18b4600fa055c1670ae1025ea0b92b080ff0144214803e80a31c3c01fc005007e16042c5805100fe34840a4807f0b7611640b38aad1a923514689911d22f2231c6dc8be91a06040c850854302ea269c1d6900c80ff16ec871875702921d546a186ab0eaa340408280d722fa0c62028c5810b76162c6a68d23155a2c3402880ab10be45e48db88b9247a351c3558b95109a45f4704828c80a31bdc3808db2807f00142c085bb007e19fc7aa86ab0f22460c446403f800a16042c5803f00a235346908711012d014602890cf0eae2c1c1488167220a215c64840519a46382458680ab22f222e488089fb1a0900fe01f805100fe34846a685bb01b2059c21094e51a261a542a883c717d101460288d230eae248a028c0510eae3d82028c04f00a222bc42a80d90157059c05840518cd24a1c616403f8b761c44028803f00fe))))) (q (q (q (ReplayFast.packedGroup 6 0x762c1801d15fe160c2c791bb0b1a047438b801d1a3a443487e86830b96025c9a885a70b4a312c176915f089a38c200ec58d0b06163c00e8afb01b61cf48dd811d160e2b1457b8107072e02640ad8683012e4d4473e82ed156614cc6fb8e8b1bfd036e8dd8aa0803b00740b3858d0b06163c8dd811d009e036c8dd811d0a02305c3858cdd0ae2216441d87f10b4a334206dc50102ce02642d38817131a3cd460c404f8a0246ec08e8b6d16fe513c42d8859103e20ec3f6815d025e0fa487e94b507121c5c0ec8b7505ee1e2200ec1670b1a163c8dd8cff1706333c227919b22da1eda006c0d70b06003400e804f14b2035c006801d009e163433e92891446292c0b58a6710ae203c4aa8a54809f013c06d858315fd036e027858302ea348c06d8c8901e60efc0b28c53183e041c1c682f927f6202c40791b70fda1ec44648707032a0d2404881051a3e0dec5e183d72146339a082c70d10e6346a079c5830b1a33da06dc58d0b06163c0278d230cfa4a2467b8c89170e334c1df816502ea1af486f80990cf20924590880d05aa036c40f87d3005614344d0946921a611e423a82232291013e2c7858d009e2c340828afb15ca2bdc629947f02d21404079410595ee2bec5728aa128fe217c8db8104809f163c0b3804f02a64c2c42f91b702f2314c0c7908519024fec60b418f82ce4c2c42f91b7089e06cc1df818f10ae0e2419490fd184506ce0b3930b10b21fb441d8501181e041c38483090fce14441f48c8d23ee442c3948c9282f3059c027858302ea054c985885f236e216c40f867d0b1e4a2442b8b791902059c04c80370366036e72e80db29b63ddc6ec415382ce163c2c1858d02a6314c0bc85730892113c61893fd0a8d05e642f91b718364c94642415382ce054c64d8b9721be0e4440791790ae6192c931415382ce113c2b9885f236e0e4c64292491705013e2c78ce110da013c0b3944f10be46dc6298501234a0e2464b828d185a428c8768cf2809f163c670886d02ce160c0ba944f009e0e243da832921fa3312027c167289e217c8db885b103e113c5ca80990cf22744a3d84770a1a12fc72e828d0d5a082200ec0d7001a163c2c1858d003a013c52c8a2314aa29448dd87350cfa14048998a3b0e12054c42d91f3145e521452e8a41012e4d0ca828a3482a70bdc974404f81ae003400e85830b1e054c0278cd30b0605e457f41818c4e00446aa873703d61c449e68e3682f300740c0858302f2160c2c791bb170e0e5c04c87350cfa163488680970b9614dc68d85d70d3606f45ee9343225e27346348873039221020dec6790e7636e412288c51c221f4c673826f05a6382a0c0c583237605e45c390ff1a32032649880c882f31cd460f404f801a035c00e81530b1e160c2c6817915ee14048dd87350156216c42c917923e620ec3f688c716fe013c60b81070e120e5c184851107d233746dc8bd50302335c0f083130fe506068dd867d012e442c9a18f66809f140439d870d182e1c2466c8a9b009d05e62c1858f23761cd42c685bd02f22a845628099072e041c33c8709126e43fc227850122660fcc7fe885b10b2217c217881f0fa621ec3f687b3006e29cc1f48b03296a20f488581d90be61ee41354179889e14048dd873502ce02ac42d885910be207c41d87b3030202648d08037034206d4611839702f106d633e90fd012e0e248b28e5d03671434a3d41a187d246948fb838902f1060628080ab10b21fb441d818116da041c3848309025e2e447fe83e90e52442a0c0c5010156216441d8b6d06123e54097415381ae163c2c68ccf01ae160c2c68cf701ae46ec2c68afb089e1cd433e81670ae6216c8bc91f3103e1f4c4638c1b1706026433c8397006e11dc1f484bf1b722f648c58fbf1f920b4c305826b0fe60764a5a8cfa803b160c2c7858d003a299a07ec5d70d3e1e2a04bd17524ca50f200ed1bb0e6a2c346828d2319c230b45ca81671209003606b801d012e00340c080d70b1e160c2c68a6114b2294452a86951071003604b858f0b0616340068ae515fe2c1c57d8af702d221bca3f85011542314c079c73f158900362c7858301e6347474d869519120efc0a9800d05de307a006cc8919a605d46298711170e0f546348099001a395c05a8bdc81e7160c0a9858f0b1a03f466d8ccf19024c2c9768c610eb61c4407940fd8b06054c2c6844f0ae6217c8db81a1223606cc79b8c911a86314c07e41b38eb6324c43788571722314c79541a18b06054c227857303423244976933083431634227858302a615cc0d09179118e217c8db869521f606cc99b838910ae1c4462d41b38e22069662d886f16e9068664292ed0225025e53385830b1e163467080971a0a351c6918d4b192e21bc5ca8c53104e30b2094c2f9020e4d8a04bcb0d1a0a348c64b87b52976217c8db8c2f0e2231da00ec01d01ae163c04b8a510b1a160c5118a6114b2295434a913322f2231c87d875b14821c44531409794ce007606b801d0b1e160c6708cd30b1a163c04b411d87425004094409795ee336c66781670d2a4c2c8bc88c722e643ec027c71118c1007602780d7012e16342c1858f023a0e8c1d087451a3a2e1c04c85cb1d3633dc60f810715fe068400e802124ca0974053811f1c5638b4653819b22be142c70a41a199ee307c083910d15fe506ca1e8073003e) (ReplayFast.packedGroup 6 0x174c29189e680ff238c023c045009500e63548662802f1cd416e801700b601640df8043008a3f5200bc05b002a238c08c8059037e19f40238013002e011402e8161234a46ec1bc8377110a07dc64c8e2f0e2223841ae86630e1e04e45f2821f007203142bc807e818b1c2c0f2407f93e2164a01cc67d0d7a238c02d80390026006402e805f0b7a01fc2c184690936138c8fe872f018a329c710842f238d058602d8015023219f402e836704321c5c38e816106f21d1a0b0c05911c6016c0df867d04ea228c1bb89c102c217240d3427580b6016402e805f26663ac4137c3a307090866471800111c219f402c80150026006402f858d0b1e028c200887900ba016c1b3801511c6046402c81bf008601145f2821922c2174c2e48e2084db1d2412bcbdb1375095612782e10d5a489a125c9c70eb226aa120c3cd0481091e4e7875f135509063148951299508d6118870f133508c64e78755138108ae41b898a84471d644e74221844227dc2a289e6844322542a089fe8093012402180451d990876384949c84232eac5328bab04220e3c5254211975628ea042c7c90109082e8428ce084134ac41ea420787424ac20f6c58d0039063e0c78f06803b007438a870f069d00762c38b450b5e07b4387871d0386019c00e420194b607ee0e58a6683e7070c0334087810e142a06ec0dd26d907be81b8f0503363fda0f6c71503d906d60da83d883db1c743878bb70082296c8bd81cb8eba298a08ac2bb0f0503560008c5303d604544b181750386381c02080670b22427c7ed8f5f01aa2e2466a81091a2d03567af8b8919aa345c06a8d28822b070c00081eb1c0e0e84a5c8591234a46ec1768987048e03c428781150ea2072a0f5c5871c0d079e2c485b708b2040c49041e58b0e05720e6c44500d222b40e684fb13b612c433141dba4d208e4010939c83b3371438790ee83af006c75d41d589660c2a07dc57b01f637a20dac67d2315027e0b4809f006a1bcc8bc93f50ca6192c91b41a5a27e2fe2096c71111c103fe03f80ff0e1e00fc2c085ba81ff01fc354812d214901fe2c587110b1e1c842c085c900fe1c2c2e684e9000a20dc0a580ff11d6236c47888e711f627bc51a40ff89d2010c65c8045028a20dc23586bd0b7a16ec7da8521036901fe38586ad214a17240d286270b0213a42c7846b0d7a16f4390807f0b9a0014022804300320054023814b028a32e4202845f05a203fc4718e21194e153429085ba837b016c02c81be836b38842a68ca68367173408241ad81ca076a0d2c70f0b023da427491070b7506864fc818f878a0edc64b41799cca460c145416b8e16057638785b482b70f044d64153872a441412491ed06e645e487a414d85f2092474a412f849a080c3fb40339e6200ca082c5c9001903f667e8ccf08a221ca06dd26d0bc60c7a06bc681225901e6a33930328820c72027c3c515f500de85093fd0952470a00ec25514c5003601b80d7001a007438585830b1a1c5c807401d81ae00742c18c89006f035c2c7803714a2035c006801d009e00dc2c181751446163c33e80790b4a1634525816b14aa52ec42c883b0e16298c52b85430df639742e5846d203500de06b800d003a00dc2c78c810e161c5c2c7858d21ae337201bc0d70b1e003400e804f0cfa01e42d2858302ea041401b947f10b220ec06d8afd061e1c2c58440db801a1c5c06b800d003a013c082803728fe216441d858f0cfa01e42d2858302ea16343858d9d01b60c3c63940798d5201e4a6d40dba8fe217c8db81ad185e22fc06d8f2a806f163457d87170b4a16348b88c6524f6217c7f691b7049200dc07e41058e2e2b9409785a502ce513c42c8847190e316ca358104825f1634642404f8e2e16342c1804f19121c2c807404f809e163452a8a4b0e2e1c2c19e8a62809f16342c7804f025e333c60b87090e2e2bdc640881518c104be2c6858f0e2e013c2d29171025e2b145728afb0e120e3417c8bc0825f45c40b3944b10b2217c41d91b701fa04bc3858e871b3a1c243f8881518e504be62d8c87105a04163858c9281fb306c63292c71909013e38b8c53009e2dfc667850119022bdc5d18c60809f1c5c629804f154203f4583886f15c903f66298aa115d22cb456c816912b2035635f8054809f314c02780d502ce513c42f91b710b6207c22780db0cf2026445f8477192213142d38c8281b7314c5bc81ad0e162e4206ac1a518e1013e2d28037190a33d41aa8cfe806f314c5c1401d81ae00342c785830b1a1c5c079801d006e296457f91bb0cfa1aa4a6d811d221a31a45ee870b012e0f041af912f0ea201ea01bc0371446035c00680f3006e28d42d285830e2e16342c791bb023a1cf45288a551476290452b91710e120bdc1e08125226621643fc8def066a237c52f403781ae00342c1858f2376007433e86a929b6169407987170b1a047401b867d15f62bdc0ad870b012e0d7c06a40378b4a059c8dd811d01b6013c01b8c6119a220b43858cdc806f45c40b3844f0132513c42d885910be207c41d87b3006e46840d081b5029a31b44168d0a81b745c40b3873d17b233d45c18ccf17de306c632911d048a113c33c910310b245e425f896101fa1f5467d861b19f900762c1801d01b503ce2c7858325b24d443a291750b4e2364a6540db94c21c2c2d2871314c6169c52f86110439)) (q (ReplayFast.packedGroup 6 0x296c0008041003a0e0406d80dd02ca32cc62e81251f9606140c1817f1c923c7c0718fa681bb296c0209007023207a472b818b031a3f7406e8f2e8233296c0208001003a036c58081c3099d007652d87150386007208ac1c3160214f42674085810a05fc0c48f2e803b381c6958067003a3752086cf09033a068c76c41059a5e0f1c1df83c517be322c9a18c6a81fb282453040eb81fa03ac53140fd801e1caa079c00f14b503ae38580e9801e3a12070c2872552221ca3086ad1fcd02c60588a52819b0e948d240c589ba1aac33f82f11ea9025e170824f29cd022625f90a0809f013c39a808919fd013e0448cff012e1c340668cf7018a03fc388804f14a9031606280d983ce164a066cd05018b1c2c04b409ba8ce50ca04bca550117003c0004089a376047452a80cd01121c2c38b91608113022c67d80cd0d7a1a0c06c809b19f2163c04480970e2e0d7c07982ed018a3fcc7ad89b102f64d2c81940d98e160336682800f0ebe33e2027cc6515f6013c0b380fc81931d7c682408b8116003c67c40c5a2b62e0a045c08b1a0a1c2c04dc7671a01022e3af808b19f1023e0f08b828117199c67b858f199e113c08e808b1706295460d809915f6470442d91f3103e1fcc36484768117333c5c18a55183602641cb81e115f609ac3eb91c0811302249b2800c80eb19f408a80750dc102262c68abc810b3f740c18f4480ff48cc4b8407d877647bc5864079a81a0d0c18f407581c238f2024c25100924b8202fc25304dd01763ac8b0080b70bf41b64059a7a2137401f808508bd003e00781b2800b003c002400d801e0032025c00f0209012600780ea808f003c7b84045801e3f0a021c00f0a91002e007800a8063003c2774019801e01d200bc017137204ea00bce771f4d005600c801509d2009c38a870b0e2e27c400b8a56802b00641cf86a90e2e19fc37086db047e005407482eb17ea0f349a8870b27a21c4c9e081c7258a3dfc1684015806214bc01885c90d5219fc3708019073e1cd400a40318e2a003c39a8019000a19fc35486e1073e005638b870b0cfe27c4081866329824f2400a40278e16010200cc0270e2a0062013c715001e1aa48528f550cfe1b7437084450e161d44389838106fe026c925802727160fec0b68e96804f003c222867f063e0c7411d812b09ce18ec95d866b022207c40138a2d27b2097c04740198ea20dfc1c087130e164b6438b808b28ae1f0c3de867f111a003c03c946707fa510420d831f07f61a1a00bc6a90cfe198c08180d70e6a14841bb94c10112005404487130d5214848528f550b6601040e1858514f228d42b08197099e3764091854501b100561bb825f28ce0284a198133099e00542748196802b003ca19845f087e00140cb400f9212016c02c800f0382010c022801505ba133a00ac751001e091c00b89ba802700742da400f85ba00640238031037a238c02d8059002a004c0218045009217246bb91bb023222140074019837a011c4718015002605c42e480590032010c022805f0b1e163405184010296387c03f8e21149a14344bf4047808e005c12b400f949a38840078523246100c60238031002e012c02e8031808606f402280310b92172c47180590026006402f85830b1e163405184010296388452685d3001e27ac08689d280bb011c5ed404b84da286a018cfb50b3a266a00bc05911da005c7da857b002f012c471805b00b2004c021804500ba017c06280cd002e245c50b84cf00fa028c4f28161127a02640a98a0d02ce00c203ec04b002e033450b80c512ea03fc03e8a1e802f03340628017027225b406480ff0eaa25ca064c0c5019a04e44b68043008a2424267804b002e238c4b38161123e1d541ce815312e625ac064816723be1bfc4b74139802e1d0412580c5121204e40a9c0450086167447180590026006402f857f0b9216040a584010146293470f8e21001e14344b492308273010c0228909099e0ecc00b8139106e03fc2c589910eaa282c60189f68273005c06289090086011426783b300260164051816102a61d54025813913c21c3c11585ba82a7005c3aa815282c3012c12a83d882a7238c49c892f0e1a1c3c0b3893508fe24aa09cc0170096238c0228099046a268c09281671c8503360258223002d0316388804b0462005a025c0c500b6238c02c81c1008a1c2c02540c58e26005c47185a10b4a169c0668047122624344858903121e05a40a988fd2166095448a87110189011e2d085a70b4a1c4c02340cd8b42169c2d287130e2e090402380c59202244c486890b11fe14a4487404780b2016c0df8013002a05cc02489b51336103c4c84017938e0054009801702e2011c2c6858f12f6006402f840100260164051814b00b606fc484807f8b7a238c02180450092293470f81650b9617240078ca7064e3f94a468ed3019a3e1a023c9ab11c6005400b801302e2016402d81bf0086011448484cf0766011c03f89a312f6027c38589ce808f238c02c805b037e011a03fc05900b606fc2c180c50e1e01fa062c8e30b0e052c00980590b12028c2c18015002e05c402d81bf138a388406282211c0d031600980590b12005400b817100b606fc2c3801900be10042c18043008a47dc0628b0113b2387a062c8e30296004c02c80a300b606fc4e28e210032017c2008043008a170c91889090092) (q (ReplayFast.packedGroup 6 0x44436683c2808701bc44186d30d9a189c0fc87bd10f2078a018c04320ea00c2063c0c7148100c63878031030600642708172830713940b9c70b0b71010e021831f0e66110c021831f02be0c8c11c80310a5e15a2021c159008605cc1a8417f846608bc18e404382fa010a0b9c7110e660c742f5872f0e1605cc97088e107b206bc1a382ca82e7515c1bf92670e661cbc18e817325c105f611e84ac82e703b42ab415394ce054c520414980161b8a09dc5b50e1e000202cc059192e05d43da8fda819b30b46918d2f003a059c1c480cd0322341409d8ce1214e35341d1813f82ea004a09dcd2f003a30b41c481911a0a03340b385910756094c09d88af10aa226467993d1150104ee6a688d30aaa2a0423e8d38819b30b41c481911a0a2e541d881df00bb4704996929c80b330b487e94011a724cdc5ca81fd072e04fa00ec01d012a016458481490eba017202cc1870052148400e80950e920164585858d0b69016604a875900b102560078b0d03062c3404a8b07234a009c5114095801e2a2c0668b0d0e160252066c01d0ebe017204ac01d0d7a086c02ec58d160100a600e8587161615fc580901d0e162c3400e8587161615fc02e401d812a1c2c02c80290039025602c902b005300a402cc00f160100a62de81c314460254014817d0e1e019a014c095161a00a42de81c300b22bdc57d8a2315fa16e42da85410ebe2c1c35580670cfa033455094db100e02642bd871115aa081c0d083d51d4a15dc4b840958b7a01642c9805915ee16b40b940298b7a288c000870b14462bec586813b0052025457e40298e7616f40008ac50e1213fc32a870d160a175c014871115a904ee2de80590b25025602c8af70b5205ca02cc0590b120254586800f1f362c0204ac05908ba04ec0078b0115f6025458585ab15fa1d9458386a9002a035c5628aa125ce22d441d8655144502562c4805980b21c3c04a417d92222c1a04ac00f02762c2404a882f161902565848b010ece2c1c00a809480b3003c580805904362c1c385891080b3003c0be8af91ed2014430d805882fb126c2d9413b801e06140bf8b0702fa04ec2c485b309ba14dc02c413b8b1204ea0bec17d001e060e0c18b00830b1c540be41838e1640aa0bec183161a003c580875d02f9060e586817f160e003c5808afb15fa15043ac875d16162c243868589160a014457f8f1d15f105fe007891115f6003c38a8b0115fa2a2c0bf8d5714462b948988859107619546298ac482ff2a2c5808afd0a8201345728aa114460e442c4809d02ea009c80641738b062be457d8b0102fe2c342d58afd098e2c0c385817321f905fe58087490eba16e40bec70f161105ee27f9243081e150441441738082288a0b8c657210505b6007806682c3068456a41538772292a063ca67018e28d20a6c73b06d643ea0a5c559000904f61d68015076104ce09e858b14b604e43858132827f0784812413d8b22299209dc0510b6504e63b18a628267299c2c88a650b1604aa028c67f00a104be8d28919182a079c1d3412b8eb2296a093d05d1f4e148c82c411980de01c431c888281bb092406e83a921c904563af8b9481cf15ac00340e38b96073206fc3c1025d02fe34b80be810b02147b740c18976030204ec09d136d03761c5814c81a7193c2ba40d1801e2722067c23f00160bd2060c0df1fa102b66af831e814315742af8018812b0004511407b8c5a1cda035c0ad27ad019636b899e807b0af42b1402b81ce0062014c2f7291500767cd8b0c80130c1417a40078386001c00e87211602296c7ee81b9036e00244ca8f2f12e2021401581e91ede3b7401d811509ea015c2f18133026a37644f8849500de01a4010801b20223bc4050850d0856451c7fb89992399002652d8b011fba06dc0dc8721099e3e440f48e5712e200a40c59007001201ec032803d083e07542bb8b4b085e2afa032c229044a087c7448feb061a3fba01ec03d22863c84092830323322e9c55f40099f2200f439093c3256a0c5c284851d157e1cc480881db202e10ac8f18feb00ca214a003c01d0e422c0452d80dd038625c493684cf023208540958fa71cd600f4014800701a2002482193c3256a0c5c284851d157e49a439881db0e1a04fc8e6802120be1f1c80f40099602070c52d80dd12e249b4267812b1cd60344003801d0e42046410a80291f4e00f40358165027a0254813822500121e144298831019e453c13380c105420b62060cfa71602133c06080bb0972006c82c9355040a2afa067cb01099e033c5a580d322ae0fe424d84b910d60a24269838701322dea069d1ff0572038a068c0d101a640dc82d80cf8da20b6c9eb84b3091a033a04acfa7027a39ac01484cf14b625c418d8ba7157e04e409d80d1012a40dc1868281024e2dda09dc007007a47348cc85090a42148c090811f20b201c40118414827308a410f9037061a40b2095c19902fa3922004cfa70012409a08cc18502fe39aa035c1c314b603744b8926d003a01ac635812b070e096408c412b9602296c0b28f5f0e1e3e9c0928cb2823325c48df8381041e4a7c093807a81c7049c62e40dd9602296c0b281c3160207a406e8a5b099e021408a85e3026604d47b7805700de01a4010801b0142445c4f884970d1a07bc190865f228e0e1c1638bd118220a8c4a240dda4da038c267401d9602) (ReplayFast.packedGroup 6 0xfc00e81331a5e349c34d807f19f2146c2c88d1719aa47048bc88c70e2243ec635407f801e349403a91bb171204cc02c803f21fe079c66a40758e1a003c01f801d026601d46978d2719161a6c177407582660c0c01f8059234a0e9c04f83890e1a01d464b8c8f10e6230c41d807f190a19543878c8680ff003c2c3813e80eb0c0c00e81bb0266027c17c816525824d8c40781010f62064c048807f07ae1ab404b82e100ea069203fc00f038601fa04fc3b3006e01f203bc2f9003a06ec1df809f258200948db88c910e6346c2c38cfc80b3003c01f801d026601646a38d2925ca34cc03b8389019246ec99d8c91013e009468e858719fd032601f830300b234cc00e8077102e0e9a03bc01d266e48ec5c78cdb072e026406e860e80b3003c181803f026601dc99b923b00b234945c48cd521fe146c09d4059801e0c0c01f81c3003a04cc0dd80c90b0e1d7c00e83df00b1032603b9337001e0c0c01f81c30266145408a81070191045600e81bb1e860e5c08a40778e1e04bc007803f003a04cc09b858900ee34bc69c8ce11a0a345492784cd0a8220ec43285c680ef003c00e86950ebe349466a8cf91a12175487f8077171246ec6454137801e04cc2da412f801e0c0c01f801d026616440978d2f19aa1a542c38d17238245e446390fb028631aa097c00f0b0e1d7c066403f807e161c007803f0b12294452d8a55025e294c3868a5f02f6052a097c00f007e162452a8a510266299c39d8a5b0606118c0978a5709fe1d7c2a08a610cfa46943558663026e297416f82e905f2078452591bb145d04de008891b17da074c9cc412f801e04bc113403f8e1e003c01f8a5114b604cc5338a59135e45e401a8711028100fe007813714a604cc18186890b22060c386803f025e22320c1c00f0266089a09bca590266299c09b814b8e1e295a09bc6a10936003c52d83750e1a02c2099c00f00c60c0c385810d8002298a04ac70b00050236007820080c7003c031813714b5018e3908003026e04cc39083030e2e3d4c181813300c6052c38a8587012a1c8438b867d001e16cc12d81c306be1d440869187011a3e8c77581ab2085052e09b8a6080c7018c09b8133029629640998095026e1c8400785ab0ac2295452b871709fe0c0c1af8f531482383c706834d108a4b7a0a5c721001e225483f85ab19ed018e09b800f00c6225452a4063826e298433e856d001e018c12d8e9680c7003c2b681330b2604dc52a850103861cf403181831dee3a8c26e8a53239e216438b814a8307003c52a85010e7a1c8418192730ac216bc52991cf10b21c5c7a98a411bf61bf2031c00f026e295428080950e7a04cc390830300c64c2c42c871702961c542b0414b8e420c0c1af8f531482383437e4063801e070c0b1819b0e2e0d7c7a9904909ea018a04ac1330e92025209bc00f026d04ce0078133026f1c84181800082671c840fd4059801e033402c41318e224b4a055d28b0155047600e81bb1a2d01de27f870924fd000e03b86bd00061d9c07ac00f069e035452d400380ee000c0998b908007098c00e8131093601dc35e8a63026e34ac0e184c90376000c2c3858919ba13cc04c8e71008203d2001ca63026e098c34b8d1f08a6059c0a5889919ba000c2c88c93023a000209bca630b06347c09b814ba38245448b641378b1e3372098cb090d7a04c409b834f1a3e167c3738d9a826f04c467785ad1a3d04c60988cef192601dc35e813317220924007834f0b5e34442828fed0e2e31ca099cc530116298a098c07719de04c42d385af1a2214148dd8d2b1722298c020897724763372098c6bd025b003c1a740778d7a29ec50880770ec204b42d38cee825b1af45088a7b0b4a007403b86bd14f6284409680770ec234440988c73024a1af453d81330e2634f2099c4530a0a19a439c840f06c2212429541318d7a1c5c53d412d8b42449a03bc6bd14f601dc2d28a1080ef1af45088a7b0b4e1af453d87130d7a284453d85a1026201dc6a440c383f2030c0ff40779a7e184403b410d9e120434800819b1e19023669d819f011904a62cb81330b2900be1e3802e8223109c5f540f5a696504c9d384d116d5010e451848f16d500c687e933703f100960b28128802b00a40dd8d24801b13cc8314005800a00940068014800b00c4002825102bd00960188005004a09449c88384802b0054088402580620014128837f041a00c400286e3107e0c7c9d080158062001400a86e10cfe09441c2873501a10056018800504a204b41bf4005802a001401280310e1e1cd40a580f4804b00c40124005802a00c40028025870a197c0128467068a1cc418e400580860054387873500620d4c00280f58e16265a00ac04302fa00549c88519070a2fd4297822c802b1cd407a801501a204da07ac00d0221010e021871702fa0c7c07a815f8ea20dfa07acbf50e16514a021c3230e6a00c402183850cbe09641a281ad08ce228c07a404386460c7c0be87350062057ca2b837f24ce519c32f8025068a119c1b2871d273e010a0afc73506fa057c006857b0b6e4f44068415f8a5e003c18f818302be47241be8031034e16e432b8659097a1ccc21c4183801a265a018c735030600c40078554830704dc00a91a501a105ce0fc940482231cd42aa4043801a1552018c03106b60c7c088831d0086220c018835b063e)))) (q (q (ReplayFast.packedGroup 6 0x70c511871109ea133c12d8226802f16b4011806f0b520084231874500c201e42c38589005206ec388800f03b2070c27a8057099e25c425980870176142c160825b27862d2c00b8eb918e101e60078076804301bc0118745001e16b42318061004201de580810500eb1c44003402180ea0084014407588c616b4011874500de018400781c3006600a2030d0790e2205da019cabf099e16fc2598b4a804316a403780230e8a003c0e185ad0b120044231940d02a21cdc38882a9026a01a4010801b00c2028c03a83a101260e8c4d98a3b07b2519c05d8be5193225c4019833680eb01bc38885ad031e16b40378023001e41e438882a900d216242d481350036028c38681510e6e50340e1801112e2250c51d84b30db2038c1d282610641008e011806f801e161c70381c30b5a07ec007807280c7004400780628047161c0119375001e070c2d6801100ea26cc9af8121023e3a8403780210e221c34958821307aa005c60640758af64cdc8d2858700464dd400781c30b5a1624268807902ae0d641ab870d0236081c3a3802120f2195c32d821300ea133c1688a23038a0bb40784075801e01e41ab85ad040e008c2c391a520f2039c2c484d100ea16a40e182db12fa01da03cd1a50046161c03c811b21fa046203cc07500420c7487e88e480eb008c2c3800f02b21ccc18e8c5321fa16a449380c28047008c2c38589001e01d42d490ef1e9d01d603a85ad234a01c2011c5ad234a008c038c00f044d008e011800f03864cdca058928804716a400781c3004628fc49480710046003c0e185ad002228ec52d8ca900ef036c511857b097222c41ea815314ae2afc5a585c1024d01c60118a3f001e16b42c38e0700ea07ea011c00f038616b4011807100e705b41a7407180e2003c0e18011147601e4106807e80e3161c00780231c0e070c2d6807107b201cc03e894280e716b41ec919680e3003c0e185ad0b12004423185030af601c41ea820700c5008e00781c30b5a162400884630046140c2bd8711041201c605a89291476288c06d84ce80471c4400781c30b5a16241ec802300e601b403882a900ee01f4510816f014601d203bc07700fd008e2d6800f07b246940e1858908c60bb405282a9004601ec03fca230af6133a03dc08510861e9a011c5ad004601f2039c5ad07b21624008807300fa288403a855b28ae253c6164075801e070c4944073801e070c2c4807300ea01de04293710f4d01d60088a3b008e0c7a039c00f03861624077857b010a015c5114063800228ea02fc3b505fa09343be87fd0562458c1998339019608a43f1405980b2252c1b482a107b61d643a0805f003a16f470481c31b2a413202fd17b07121c3c63b801d1a2a037c3868d4080bb1d943ac8d470e1613aa02cc7170b7a1d043888554807f0be41df836e804b175c34d87ae8023018c181800f00220432011c57b00bd0046099800f007e007402c90fd0712004402e80231a5e322c28d873b05f205941df836f10161c343878d27043a3422011c05900ba161c2c48303001e004401f81c3003a04cc0dd8023192e34140b28107246601ca011c05900ba161c00890fd071200fc0118c850e1a01da011c03f060600740dd805900ba161c00890fd071204cc0838023077e0092011d0fd001e0e9c0e180230ebe3244388809f07aa3d12011d0fd001e070c00e932b27862e9c08f870f0e1a1c4403d90790046321c20c8833024d01ce7928ba700e604840ee91f711150046008805d8266003c0ae4011807e01648dd80750d06003c18181c3003a16242c381b1014e017467c918917de1d7c40b870d0c4e00448fb8cfd0f8a4e5c2fa405d860601648dd85890b0e017401f80750e76003c0e1801d020e023c03f8b89037637f43888b750e1e0bdc20b8b84811f041c2c4873b001e007466a81bb1bfa1c44630870f05ee105c668407f807e041c1818059237616242c3805d0d0606c4053807521fa003c00e8133013201fc04783e9017e15ec2bc8d290e2204140da8006817f003c0e18e2d003a15ec3888e2b020a001c0cd837707b202fca408ce8811f37d400791f71a521a543878d0909fe05343888c6a80ff46ec2c486830b0e06c4053800f038606ec716875f174e060440b4075a1fa1a0c00783030386007409980cd1a5e36545ca85890b0e338468281b10132041c0538e2d00bb01cc08f80211c750166181803f0266003c02c91a5071201d48dd805d019a34e45ca85890b0e078467087791a09017603f807500b246941c4803f003a0174047856d0322013a047c05d001e00fc03f807500b246941c4870d0cfa04cc04780d900ba00fc03a91bb0b120404089871118c243fc636408f803a1cec8dd82f7078a03242c481150bae21cc06e812f011e33ea097c4170e1e2e140f08d0a822b2e3467e8d3121fe336206ec8c51186207c3e987ed0f12333c67d8b8321d209946718bd908c6024a064c01d078a0bdc67b94031a361e240e4887280bb00fc00e807f00ea46ec02c91a507121c3433e81330b0e164402e8d19170e500c68d8cd30d3602640648c6921f623148f9881f0fa61fcc874826b0c16339c169921a80bb00740dd91bb234a0e2438680dd00ba47045c691790d36231c87d81018e222dd206ec01d02ce16443868cd90d36032463083ed0e1e3342064c587001e050a03fc70d001e) (ReplayFast.packedGroup 6 0x7c016801902a2005a00cc70f0e2215e412c85b929021614458801d005a0964a2c8018805b1c3c2dc84b3095600bc016800a805f0c0c2848317062a054439887330a3e05145268f9d24623e1c75f8fab1f62019408780cb1f75007e0ae801104b21c3c2dc94810e221614a2c801f0966002c36b84e509c200b402988f702e100b625986d70da605c439b85eb0a320c8200fc12302ba004412c870f0b7252042bc94590b0a1c340e188b1003a004c1c380170033002c029801905c60b9419580a10e6d006605b8148802f1c3438783170e621ccc28f8bf70bee0aec3718325102d004e15f940b014e02a42bc85b927d2007c036841880231c442c2870f28b2002c0e183d9070e16e432d805304b60aa4267801c801b19fc355801880172a04004c045001235dc004801306fa004402283a1005e003400785b70b6a500438e83d90d721c3c8aa800b02e603ec0be817f0595004e02283f700110046022800907424bf400480450742057a005c04500120e8418f8323047200c2004d3b3001a05d400b800900b6003c01a801301aa00bc00582ed0d6e0044027923b26ee05e4085897c8027002c0964011808a002c01a802f114608dc0e74009801201343858711001e0f540734009801e00d4020870b005a00bc005800f002e013c31b800d00121c3c009856280130044022800b006a00bc75980ed001100b6016870b001e010401a402d8016005c007834f008a0c5c18d800b009e00bc007863705da003438785770e8a1cdc38680cf245652d42d8851d0d720cc42c94017805a000c385802d008e1d7c00b8035005e00346918c9702d23f5c2e285c31ff23feca05803b0bb9011e0168003002e00d4017800d001e2e246458d17021233542c88cf90a02003c0178b890492003468b801d0e223fb4635403b801e110c2bb402d802e002c01a802f001a003c8348d291fae17142e18ff91ff6502c22185770bb9005e0238051005e00d4022940b0016003c01d802d17122de400b8169172a3d240ee402d805e011c01a940b00a200ec36186cb0d7e0afc500800d001e0b5c016809d1ebe3f8a01dc6cb006a0034007809d023a3f8a016c035072209240018721005e502c15f809102d2034c4a98ee3005a203440787d306c61ec4138845708a60654059879b10060a7c3989002805b00ec01a839102d2034c124809106e61bcc18082ff1136115c2298455016615c43cd885b0ee61f4c016827080a300bc01a800b001a003c6489069171e3474694824907223cb466d8591247633fc020930b10be46dc43a9330808f003c0178035008e00740dd8b89001634a47af8391001a047402686bf00aa33542c88cf90a0202ac3858d2e809b002c07a4047801e00d4023805b0081011e023802f001e00d4006809d1fb63934134801d1146265472288d70e222dd409281ed1709011e005802f001a02747268fdb04d2000c5c7404580c61c3c031800f001a1c2c2da4011801600bc31b944301ca033c2c8923b01c21cdc387804c8017002c390806e801700d4007800b0cfa0182005c70b001a004400785b7001601a4036800d006a46941d08175001e070c33e86ab117a139402291b107ae01f4388897101ce15dc4a1400b8e1a00bc006800f00e6002c387805100f100667aa83310189002e33e88070d56003c023801900161cdc36e8577060901e62c9805386b6157c08b873700a6147a037c67d006a003c030c0410e8d00460088c2900b70034007816a806b016c01a8a570e2a299a02dc0f3006a295c38781ca806b004451d803507660fdc525805b0e2e01bc511405b801e004451d803507660fdc52d8a6702a61c440e5404f805e50ba01ac00d006a2962026c02f001e018201ac04d002228ec027803500b6292c1d0917f0701016e026804f006a0da4006809d223900d603c800f002228ec52d885f22f246dc01a8a67234a0e241d087171496016c5204079805e28bc0088a3b049209145258a350742499a027c00f14c20254742404d801e01343a48521001a16d2026c00d14b201340b18011147635dc03f404d809a299c282857110be46dc42d802f149628bc124895b06e229041c483cf234a288c51a8a610d3219b407b923b14a101360278a35009a004451d873514c1013e1e68a66809b1414007857110b60034026804f1d0a00bc35e82a105da03f434c85210796288c0088a3b148228bc1d080db024a19b412285911c021ebc528404d801e0a842828a5b0ae2216442385210a8201e401786bd001e0bb407e8ffb009a3a1203cc00f14b60df41bc80e927f2288c96f8a40805f0034017800f00f616d2017c70b00f200ba03fc00d013901ee017870f00f100be629802e80f3314c0454073801a003c2db4061a1de090a00bc75f18a62e3a006c00f001a0184385800d8b0e003c0f581c30b12007400b80730ac241fc03c81bb00ce130c0064079801e03ac5298a5514ae294453084c714ba05ec6c68a5e80e7003c0f585ab03f616ac00781c300e501be1db8a4080c3005c02bc70f0b7100be0088a3a805300bc08840239b52296a010c1a11e0e058200bc57b0b5201bc01187450b5a161c2c484630042018403c8057002e04c4014800f03b2070c03d84fd099e2d2c04380bb012606841058711099a31c203dc00f100e096c701856280af118c2d680230e8a01bc0308021001e)) (q (ReplayFast.packedGroup 6 0xc7a014c00300920c7a00fc0030cc2197c04e800104f609dc0248320802f007c007801700c2197c001825d04b24b34865805d0092227a00fc65f0cb6000c00082590136016c0e140178006003c00f831e800f28b400b4005801e000c0e1809f002a49b400e870b000a133c00380290a324d540ac872f006200f400d807100da02f2014c01d0066015a003c0050006070c04f870b00ed001600181c3013e1c2c0e18003013e007400a83d507b2001400388b08007003c0148002805f005405480690551008e011804280531c2c0324027801e009a00ac711001e0052013c003014d001e01a800700c1008e00481c3004e00a40e18023097e0194388857b08ba00dc027801d09ea00bc04784ce806f1cbc01d4029838600a42bd800900ce007422e8023006e12fc011804f0012019c01f8eb3002e01163878088807f0024033801d0046041403a80230012019c22e803e806f265401b84cf007f1c440474037809e0024033809700ad00a60118064804f000c04f40238e1602aa00cc57b02b900260048052800b00141e480368013003c52d875901d6299c006800f0011004600e800700f615ec02f85b6800f0044003400580b2093c0498045013200dc035802907aa17ac002400d8b42003400c401fa2220122006c70b014d0016002808b00a900160fa839f000a50dc9db81c3003e1744001800c803f5024a198155063d003602c80a4800b0e7c0018004800348cc00f93b3010a003400e80271fb6059400780230002228c9958ba7004a42c40ea81d72761000600e800d276602140138fdb02ca003c011800103d200fc012904d00f21c4489284f5012a42c2013c00f004d00fe00e8fdb035207a4776402380460132013c00d003a06ec0318023801a00043858c8b001a008c6108d2f003a059438183bf007e46dc45d88c912750036013808d0e1e0032055c5a1002900a69128028805700ac0144093812600a2053c1f30051023e0478028802f005c01440a596e200a2051d305005101260248028810f021c0144039807200a2002c0050051027e0b68028813b035c0144037806e00a204cd0a10051025e12d8028812b051c0144089834e00a2033c06700510206823802880ff4b8401440719ed200a2037d3fd0051017e9e8802880bb246c014405ba27200a202cc6810051013e33f8028808f18cc014404585c200a2020c4ed005100ee3718028802b005403f4029807601740078d288017002c385801d0e2200a2005c0410e16002a020c70b0e22008412c838700de1824149402f818209ca012c9cb1cea39ca00ac1f3013a296a006c01514ad001e01780251c0e011c388800d020a16e4003837700624f44005402f808a0094017804728b20e240208711001a2e546828d1518ee15949284045805e0034022402f804a011c3ac802e808f1c3c020402f805e1d24023854109fe004c388805b12661a6c386804e804b02540298a5b0ec6299c3858a62802b009c2908a4b00a6299c00a8a35049a017c5178677011a020402c8a5b0e221c34012859f018d017e131802714ce005451a86a31496014c32488c1119220246b78755011a1d5c386871114be2904101805e802b009c03880270112014c5258015145e025c1248677011a00960138a5914ce03fc528870d246a297c012885a802b009c0448a590d020b8404c8a5b011a428417d80152426213425f860b14a6297c05892d5017102660138a670eb2014a04bca67012b04ac0294089804e299c029812b004e01c40138a671496015407f8a510e221c340a98a5f0bae1a6c2cf8a530162112c70288c51056432424f8089145d0156013808c803300642d08a5a804f003c52d801980a61c2c09c401589c64282006c00f0e2e00343858c6b00fe1d443548713002a006410b89a5221246fc0d7807a80331c2c00c4015801a0054389870b1a4e080c0134015801a2c0438587511a56025438b871518d6049400a83c1004f2f7c00cc09725b100567dc84f50bc6423c3949086801b1d44385807f0132025438b871300aa31cc69e8015001a16b467780f9004e2f9a006c70b1722006433b87131a7a175c04a87150b66347c04f8be7001a091466e92352276216a04fc70b004f4b640138a6280ab025438b87130e2a1d8c02d804f013e4b641bf8381230e015492a820302b6007204fc02700a5026638580990ea24aac020809d8272014a04cc7510e16025c95540958e2a02540078d08812f010452d40958e161c542488715008d024e3568681049e42843d6809680574f6c14a87cb1bf2518c222802a812301443c6802c811f0f5408183d8801300240944087801204f2042c0090421020600481d080ff0024508407d8012269a03dc009139101e6004842280e700247c5406f80120342032c009150d018e0048fb280c300241d6405b801231d202ac00917d1014e0048a6480a300242ca404f801234fa026c0091981011e0048d12808b00246a6403b8012351201ac009076100c6004859a805f0024681402d8012165a00fc009075500660048d48802f09440408e78802b00240cb401380121552008c00902ba004412c8387076622c41c4870d0e1e00740098fb30b72520400b81bb1a5e349c3ab8873102e230433d877711a6005200bc12b14cd004ea2c870f02ba16143868011038622c400e801304b20e1c38885b92902) (q (ReplayFast.packedGroup 3 0x1e001801513e2021c0474005800a001c000800300164d2c027939b010600e400a801b029e0afc00e838500fa023c01087de80170afc00e8001070a00140018015013e012c03e802509ea0244011802e800f4ecc4514001800a000c32f80170002002c00388a28017000432f8003000e005c0138005009600040308377001625c2000c017004e198432f865b000a000c04e806f000209fc13b80a3003e0034040802d00a201fc02084870a3e011c050401f800a00541e980af12e1000600186610cbe02740008017004e0014451827904fa02b41ad802a802f009c00286610cbe000c00b809d0002003c00f80292222) (ReplayFast.packedGroup 1 0x480270e16003c0098019001e070c0018067000a0164000804500061c2c0334005804e00140008003006a0184039800f0e1e0044003800d0059)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34112 : (runProg 6 (evenMask 217) (s34112,get4 s34112 0) p34112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h110 h111 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u46 := (R u110 Z2348 110)
  have u47 := (R u111 Z2401 111)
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
  have good : Claims4 f s34112 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3582,Z7344,(R u1 Z12 1)⟩,⟨Z917,Z4626,Z917,Z917⟩,⟨Z1760,Z5276,Z1760,Z1760⟩,⟨(R u123 Z2647 123),Z6185,(R u123 Z2647 123),(R u123 Z2647 123)⟩⟩,⟨⟨(R u65 Z207 65),Z3800,Z7570,(R u65 Z207 65)⟩,⟨Z1113,(R Z4872 u78 78),Z1113,Z1113⟩,⟨Z1954,(R (R Z5509 u32 32) u96 96),Z1954,Z1954⟩,⟨(R u117 Z2783 117),Z6810,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z440,(R Z4064 u79 79),Z440,Z440⟩,⟨(R u57 Z1254 57),(R (R (R Z4984 u32 32) u79 79) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2089 57),(R (R Z5614 u32 32) u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2952 57),Z6966,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z657,Z4397,Z657,Z657⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z5116 u32 32) u96 96),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u110 Z2376 110),Z5707,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨Z3351,Z7158,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3677,Z7399,(R u65 Z31 65)⟩,⟨(R u4 Z980 4),(R (R Z4736 u78 78) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1822 4),(R (R Z5345 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2697,Z6720,Z2697,Z2697⟩⟩,⟨⟨(R Z275 u78 78),Z3860,Z7688,(R Z275 u78 78)⟩,⟨Z1129,(R (R (R Z4908 u32 32) u79 79) u96 96),Z1129,Z1129⟩,⟨(R Z2001 u47 47),Z5529,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2820 53),Z6848,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4137 u32 32) u96 96),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R Z1338 u89 89) u122 122),(R Z5008 u79 79),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨Z2189,(R (R Z5630 u32 32) u96 96),Z2189,Z2189⟩,⟨Z3052,Z7047,Z3052,Z3052⟩⟩,⟨⟨Z711,(R (R Z4439 u32 32) u96 96),Z711,Z711⟩,⟨Z1533,Z5147,Z1533,Z1533⟩,⟨(R u111 Z2430 111),Z5759,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3417,Z7190,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3715,Z7434,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z4800 u32 32) u78 78) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1860 68),Z5374,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2721 53),Z6746,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z332 u79 79),Z3882,Z7835,(R Z332 u79 79)⟩,⟨Z1167,(R Z4935 u79 79),Z1167,Z1167⟩,⟨Z2031,Z5570,Z2031,Z2031⟩,⟨Z2869,Z6904,Z2869,Z2869⟩⟩,⟨⟨(R u4 Z557 4),Z4206,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u123 Z1376 123),(R Z5029 u79 79),(R u123 Z1376 123),(R u123 Z1376 123)⟩,⟨Z2243,(R (R Z5646 u32 32) u96 96),Z2243,Z2243⟩,⟨Z3158,Z7071,Z3158,Z3158⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4460 u32 32) u96 96),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1570,(R (R Z5195 u32 32) u96 96),Z1570,Z1570⟩,⟨Z2472,Z5816,Z2472,Z2472⟩,⟨Z3491,Z7232,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3756,Z7469,(R u68 Z164 68)⟩,⟨Z1070,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1070,Z1070⟩,⟨(R u117 Z1909 117),(R (R Z5431 u32 32) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2751 117),Z6779,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1212,(R Z4964 u79 79),Z1212,Z1212⟩,⟨Z2062,(R (R Z5597 u32 32) u96 96),Z2062,Z2062⟩,⟨(R Z2909 u128 128),Z6925,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z595,Z4298,Z595,Z595⟩,⟨(R Z1443 u96 96),(R Z5055 u79 79),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2289,Z5678,Z2289,Z2289⟩,⟨(R u64 Z3275 64),Z7112,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z882,Z4504,Z882,Z882⟩,⟨(R u65 Z1689 65),(R (R Z5241 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,Z5856,Z2585,Z2585⟩,⟨Z3546,Z7300,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,Z7354,(R u1 Z18 1)⟩,⟨Z941,Z4638,Z941,Z941⟩,⟨Z1764,Z5310,Z1764,Z1764⟩,⟨(R Z2662 u113 113),Z6493,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u65 Z214 65),Z3806,Z7580,(R u65 Z214 65)⟩,⟨Z1117,(R Z4878 u78 78),Z1117,Z1117⟩,⟨Z1962,(R (R Z5513 u32 32) u96 96),Z1962,Z1962⟩,⟨(R u117 Z2787 117),Z6821,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z461,(R (R (R Z4072 u32 32) u79 79) u96 96),Z461,Z461⟩,⟨Z1305,(R (R (R Z4988 u32 32) u79 79) u96 96),Z1305,Z1305⟩,⟨Z2136,(R (R Z5618 u32 32) u96 96),Z2136,Z2136⟩,⟨(R u57 Z2956 57),Z6977,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z664,(R (R Z4422 u32 32) u96 96),Z664,Z664⟩,⟨Z1500,(R (R Z5120 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u110 Z2382 110),Z5715,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨Z3357,Z7175,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3683,Z7411,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4748 u78 78) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1831 4),(R (R Z5349 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2704,Z6726,Z2704,Z2704⟩⟩,⟨⟨(R Z280 u78 78),Z3864,Z7721,(R Z280 u78 78)⟩,⟨Z1141,(R Z4919 u79 79),Z1141,Z1141⟩,⟨Z2007,Z5538,Z2007,Z2007⟩,⟨(R u117 Z2834 117),Z6872,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z515,Z4154,Z515,Z515⟩,⟨Z1346,(R Z5014 u79 79),Z1346,Z1346⟩,⟨(R Z2213 u59 59),(R (R Z5634 u32 32) u96 96),(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨(R u64 Z3071 64),Z7056,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z719,(R (R Z4443 u32 32) u96 96),Z719,Z719⟩,⟨(R Z1548 u96 96),Z5162,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u111 Z2438 111),Z5770,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3425,Z7194,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3721,Z7439,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4812 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1871,Z5384,Z1871,Z1871⟩,⟨(R u53 Z2726 53),Z6755,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3886,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1177,(R Z4946 u79 79),Z1177,Z1177⟩,⟨Z2038,Z5583,Z2038,Z2038⟩,⟨Z2878,Z6908,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z564 4),Z4238,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1394,(R Z5035 u79 79),Z1394,Z1394⟩,⟨Z2264,(R (R Z5650 u32 32) u96 96),Z2264,Z2264⟩,⟨Z3211,Z7075,Z3211,Z3211⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4465 u32 32) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1590,Z5210,Z1590,Z1590⟩,⟨(R u111 (R u110 Z2481 110) 111),Z5827,(R u111 (R u110 Z2481 110) 111),(R u111 (R u110 Z2481 110) 111)⟩,⟨Z3500,Z7243,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3763,Z7492,(R u68 Z168 68)⟩,⟨Z1090,(R Z4841 u78 78),Z1090,Z1090⟩,⟨Z1919,(R (R Z5435 u32 32) u96 96),Z1919,Z1919⟩,⟨(R u53 Z2755 53),Z6783,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4010 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1224,(R Z4969 u79 79),Z1224,Z1224⟩,⟨Z2070,(R (R Z5601 u32 32) u96 96),Z2070,Z2070⟩,⟨(R u57 Z2917 57),Z6934,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z609,Z4332,Z609,Z609⟩,⟨Z1447,Z5069,Z1447,Z1447⟩,⟨Z2293,Z5685,Z2293,Z2293⟩,⟨(R u64 Z3285 64),Z7119,(R u64 Z3285 64),(R u64 Z3285 64)⟩⟩,⟨⟨Z890,Z4558,Z890,Z890⟩,⟨Z1712,(R (R Z5245 u32 32) u96 96),Z1712,Z1712⟩,⟨(R (R Z2607 u113 113) u122 122),Z5863,(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,⟨Z3551,Z7309,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,Z7362,(R u65 Z23 65)⟩,⟨Z966,Z4652,Z966,Z966⟩,⟨Z1802,Z5333,Z1802,Z1802⟩,⟨Z2671,Z6581,Z2671,Z2671⟩⟩,⟨⟨Z228,Z3830,Z7636,Z228⟩,⟨Z1121,(R Z4882 u78 78),Z1121,Z1121⟩,⟨Z1966,(R (R Z5517 u32 32) u96 96),Z1966,Z1966⟩,⟨Z2806,Z6829,Z2806,Z2806⟩⟩,⟨⟨Z469,(R Z4103 u79 79),Z469,Z469⟩,⟨Z1313,(R Z4993 u79 79),Z1313,Z1313⟩,⟨(R Z2159 u46 46),(R (R Z5622 u32 32) u96 96),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u123 (R u121 Z3029 121) 123),Z6992,(R u123 (R u121 Z3029 121) 123),(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4428 u32 32) u96 96),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1508,(R (R Z5124 u32 32) u96 96),Z1508,Z1508⟩,⟨(R u110 Z2391 110),Z5736,(R u110 Z2391 110),(R u110 Z2391 110)⟩,⟨Z3375,Z7179,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3691,Z7418,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4763 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1837 4),Z5353,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2709,Z6735,Z2709,Z2709⟩⟩,⟨⟨Z303,Z3874,Z7754,Z303⟩,⟨Z1155,(R Z4923 u79 79),Z1155,Z1155⟩,⟨(R u111 Z2011 111),Z5551,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2844 117),Z6888,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z543,Z4162,Z543,Z543⟩,⟨Z1358,(R Z5019 u79 79),Z1358,Z1358⟩,⟨(R u111 Z2222 111),(R (R Z5638 u32 32) u96 96),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u123 Z3087 123),Z7060,(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨(R Z730 u47 47),(R (R Z4449 u32 32) u96 96),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5170,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u111 Z2448 111),Z5786,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3456,Z7200,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3727,Z7447,(R u4 Z156 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1881 53),Z5396,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2732 53),Z6767,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3978 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1181,(R Z4951 u79 79),Z1181,Z1181⟩,⟨Z2051,(R (R Z5589 u32 32) u96 96),Z2051,Z2051⟩,⟨Z2895,Z6912,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4261 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1415 u32 32),(R Z5044 u79 79),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2269,Z5659,Z2269,Z2269⟩,⟨(R u123 (R u111 Z3256 111) 123),Z7083,(R u123 (R u111 Z3256 111) 123),(R u123 (R u111 Z3256 111) 123)⟩⟩,⟨⟨(R u65 Z840 65),Z4474,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z5222 u32 32) u96 96),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u111 Z2489 111),Z5836,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3530,Z7263,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3780,Z7506,(R u68 Z172 68)⟩,⟨Z1101,(R Z4851 u78 78),Z1101,Z1101⟩,⟨Z1943,(R (R Z5439 u32 32) u96 96),Z1943,Z1943⟩,⟨(R u53 Z2759 53),Z6787,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z387,(R Z4020 u78 78),Z387,Z387⟩,⟨(R Z1232 u96 96),(R Z4976 u79 79),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2076,(R (R Z5606 u32 32) u96 96),Z2076,Z2076⟩,⟨(R u57 Z2927 57),Z6938,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4354,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1471,Z5086,Z1471,Z1471⟩,⟨(R (R Z2318 u46 46) u47 47),Z5694,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3319,Z7131,Z3319,Z3319⟩⟩,⟨⟨Z899,Z4566,Z899,Z899⟩,⟨Z1720,Z5255,Z1720,Z1720⟩,⟨(R (R Z2611 u113 113) u122 122),Z5871,(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,⟨Z3569,Z7327,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,Z7372,(R u65 Z27 65)⟩,⟨Z970,Z4694,Z970,Z970⟩,⟨Z1815,(R (R Z5341 u32 32) u96 96),Z1815,Z1815⟩,⟨Z2692,Z6715,Z2692,Z2692⟩⟩,⟨⟨Z248,Z3839,Z7655,Z248⟩,⟨Z1125,(R Z4896 u78 78),Z1125,Z1125⟩,⟨Z1973,Z5521,Z1973,Z1973⟩,⟨(R u53 Z2810 53),Z6837,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4119 u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1328,(R Z4999 u79 79),Z1328,Z1328⟩,⟨(R u110 Z2175 110),(R (R Z5626 u32 32) u96 96),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u123 (R u121 Z3039 121) 123),Z7037,(R u123 (R u121 Z3039 121) 123),(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨Z706,(R (R Z4434 u32 32) u96 96),Z706,Z706⟩,⟨Z1518,Z5134,Z1518,Z1518⟩,⟨(R u110 (R Z2399 u78 78) 110),Z5750,(R u110 (R Z2399 u78 78) 110),(R u110 (R Z2399 u78 78) 110)⟩,⟨Z3382,Z7183,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3708,Z7427,Z88⟩,⟨(R u68 Z1010 68),(R Z4782 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1853 68),Z5362,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2715,Z6739,Z2715,Z2715⟩⟩,⟨⟨Z323,Z3878,Z7789,Z323⟩,⟨Z1161,(R Z4928 u79 79),Z1161,Z1161⟩,⟨(R u111 Z2021 111),Z5559,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2848 117),Z6895,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4180,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1367 u59 59),(R Z5025 u79 79),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨(R u123 (R u111 Z2232 111) 123),(R (R Z5642 u32 32) u96 96),(R u123 (R u111 Z2232 111) 123),(R u123 (R u111 Z2232 111) 123)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7066,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z760,(R (R Z4454 u32 32) u96 96),Z760,Z760⟩,⟨Z1566,Z5190,Z1566,Z1566⟩,⟨(R u111 (R Z2452 u79 79) 111),Z5811,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨Z3471,Z7218,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3737,Z7454,(R u68 Z160 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1900 117),Z5417,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2740 117),Z6772,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3986 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1203 u32 32),(R Z4956 u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2056,(R (R Z5593 u32 32) u96 96),Z2056,Z2056⟩,⟨Z2904,Z6921,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z587 68),Z4278,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1435,(R Z5050 u79 79),Z1435,Z1435⟩,⟨Z2280,Z5669,Z2280,Z2280⟩,⟨(R u64 Z3267 64),Z7098,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z864,Z4488,Z864,Z864⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5237 u32 32) u96 96),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2560,Z5849,Z2560,Z2560⟩,⟨Z3539,Z7296,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3787,Z7544,(R u1 Z180 1)⟩,⟨Z1105,(R Z4861 u78 78),Z1105,Z1105⟩,⟨(R Z1949 u46 46),Z5453,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2763 53),Z6796,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4038 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z4980 u32 32) u79 79) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2080,(R (R Z5610 u32 32) u96 96),Z2080,Z2080⟩,⟨(R u57 Z2948 57),Z6953,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4370 u32 32) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1476,(R (R Z5102 u32 32) u96 96),Z1476,Z1476⟩,⟨(R u111 (R u110 Z2323 110) 111),Z5703,(R u111 (R u110 Z2323 110) 111),(R u111 (R u110 Z2323 110) 111)⟩,⟨Z3333,Z7139,Z3333,Z3333⟩⟩,⟨⟨Z913,Z4586,Z913,Z913⟩,⟨Z1736,Z5266,Z1736,Z1736⟩,⟨(R Z2635 u59 59),Z6009,(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3575,Z7337,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3583,Z7347,(R u1 Z13 1)⟩,⟨Z935,Z4633,Z935,Z935⟩,⟨Z1761,Z5281,Z1761,Z1761⟩,⟨(R u123 Z2648 123),Z6213,(R u123 Z2648 123),(R u123 Z2648 123)⟩⟩,⟨⟨(R u65 Z208 65),Z3801,Z7576,(R u65 Z208 65)⟩,⟨Z1114,(R Z4873 u78 78),Z1114,Z1114⟩,⟨(R u110 Z1955 110),(R (R Z5510 u32 32) u96 96),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u117 Z2784 117),Z6813,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z446,(R Z4068 u79 79),Z446,Z446⟩,⟨Z1288,(R (R (R Z4985 u32 32) u79 79) u96 96),Z1288,Z1288⟩,⟨(R u57 Z2093 57),(R (R Z5615 u32 32) u96 96),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2953 57),Z6971,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z658,Z4405,Z658,Z658⟩,⟨(R Z1497 u125 125),(R (R Z5117 u32 32) u96 96),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u110 Z2377 110),Z5711,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3352,Z7161,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3679,Z7400,(R u65 Z32 65)⟩,⟨(R u4 Z982 4),(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1825 4),(R (R Z5346 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2699,Z6722,Z2699,Z2699⟩⟩,⟨⟨(R Z276 u78 78),Z3861,Z7699,(R Z276 u78 78)⟩,⟨Z1134,(R Z4909 u79 79),Z1134,Z1134⟩,⟨(R Z2003 u47 47),Z5530,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2821 53),Z6850,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z493,(R (R Z4138 u32 32) u96 96),Z493,Z493⟩,⟨(R (R Z1339 u89 89) u122 122),(R Z5010 u79 79),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z2198,(R (R Z5631 u32 32) u96 96),Z2198,Z2198⟩,⟨(R u64 Z3065 64),Z7048,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z713,(R (R Z4440 u32 32) u96 96),Z713,Z713⟩,⟨Z1535,Z5148,Z1535,Z1535⟩,⟨(R u111 Z2432 111),Z5760,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3418,Z7191,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3716,Z7435,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R Z4805 u78 78),Z1023,Z1023⟩,⟨(R u68 Z1862 68),Z5375,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2722 53),Z6748,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z333 u79 79),Z3883,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1169,(R Z4937 u79 79),Z1169,Z1169⟩,⟨Z2032,Z5575,Z2032,Z2032⟩,⟨(R u64 Z2874 64),Z6905,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4214,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u123 Z1377 123),(R Z5032 u79 79),(R u123 Z1377 123),(R u123 Z1377 123)⟩,⟨Z2245,(R (R Z5647 u32 32) u96 96),Z2245,Z2245⟩,⟨(R Z3183 u46 46),Z7072,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z4461 u32 32) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1571,Z5202,Z1571,Z1571⟩,⟨(R u64 Z2473 64),Z5823,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3493,Z7236,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3758,Z7474,(R u68 Z165 68)⟩,⟨Z1076,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1076,Z1076⟩,⟨(R u117 Z1911 117),(R (R Z5432 u32 32) u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z6780,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1215,(R Z4965 u79 79),Z1215,Z1215⟩,⟨Z2064,(R (R Z5598 u32 32) u96 96),Z2064,Z2064⟩,⟨(R Z2910 u128 128),Z6926,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z599,Z4302,Z599,Z599⟩,⟨Z1444,(R Z5056 u79 79),Z1444,Z1444⟩,⟨Z2290,Z5679,Z2290,Z2290⟩,⟨(R u64 Z3276 64),Z7113,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z885,Z4510,Z885,Z885⟩,⟨(R u65 Z1692 65),(R (R Z5242 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2598,Z5860,Z2598,Z2598⟩,⟨Z3547,Z7301,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,Z7356,(R u65 Z20 65)⟩,⟨Z954,Z4640,Z954,Z954⟩,⟨Z1765,Z5311,Z1765,Z1765⟩,⟨Z2666,Z6497,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z218 65),Z3808,Z7586,(R u65 Z218 65)⟩,⟨Z1118,(R Z4879 u78 78),Z1118,Z1118⟩,⟨Z1963,(R (R Z5514 u32 32) u96 96),Z1963,Z1963⟩,⟨(R u117 Z2788 117),Z6823,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z462,(R Z4080 u79 79),Z462,Z462⟩,⟨Z1308,(R (R (R Z4989 u32 32) u79 79) u96 96),Z1308,Z1308⟩,⟨Z2140,(R (R Z5619 u32 32) u96 96),Z2140,Z2140⟩,⟨(R u123 (R u121 Z3026 121) 123),Z6982,(R u123 (R u121 Z3026 121) 123),(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨Z666,(R (R Z4424 u32 32) u96 96),Z666,Z666⟩,⟨Z1505,(R (R Z5121 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u110 Z2385 110),Z5716,(R u110 Z2385 110),(R u110 Z2385 110)⟩,⟨Z3359,Z7176,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3684,Z7412,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z4749 u78 78) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1833 4),(R (R Z5350 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2705,Z6732,Z2705,Z2705⟩⟩,⟨⟨Z281,Z3866,Z7733,Z281⟩,⟨Z1146,(R Z4920 u79 79),Z1146,Z1146⟩,⟨(R u111 Z2008 111),Z5544,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2835 117),Z6884,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z517,Z4156,Z517,Z517⟩,⟨Z1347,(R Z5015 u79 79),Z1347,Z1347⟩,⟨(R (R Z2215 u47 47) u59 59),(R (R Z5635 u32 32) u96 96),(R (R Z2215 u47 47) u59 59),(R (R Z2215 u47 47) u59 59)⟩,⟨Z3072,Z7057,Z3072,Z3072⟩⟩,⟨⟨Z722,(R (R Z4444 u32 32) u96 96),Z722,Z722⟩,⟨(R (R Z1549 u78 78) u96 96),Z5163,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u111 Z2439 111),Z5773,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3427,Z7195,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3722,Z7442,(R u4 Z147 4)⟩,⟨(R u53 Z1033 53),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u53 Z1874 53),Z5388,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2728 53),Z6759,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3889,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1178,(R Z4948 u79 79),Z1178,Z1178⟩,⟨Z2042,Z5584,Z2042,Z2042⟩,⟨(R u64 Z2879 64),Z6909,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4242,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1398,(R Z5040 u79 79),Z1398,Z1398⟩,⟨Z2266,(R (R Z5651 u32 32) u96 96),Z2266,Z2266⟩,⟨(R u64 Z3220 64),Z7076,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z811,(R (R Z4466 u32 32) u96 96),Z811,Z811⟩,⟨Z1592,Z5213,Z1592,Z1592⟩,⟨(R u111 (R u110 Z2482 110) 111),Z5829,(R u111 (R u110 Z2482 110) 111),(R u111 (R u110 Z2482 110) 111)⟩,⟨Z3501,Z7248,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3775,Z7493,(R u68 Z169 68)⟩,⟨Z1097,(R Z4844 u78 78),Z1097,Z1097⟩,⟨Z1924,(R (R Z5436 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u53 Z2756 53),Z6784,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4012 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1229 u96 96),(R Z4970 u79 79),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2071,(R (R Z5603 u32 32) u96 96),Z2071,Z2071⟩,⟨(R u57 Z2918 57),Z6935,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z615,Z4340,Z615,Z615⟩,⟨Z1458,Z5074,Z1458,Z1458⟩,⟨Z2294,Z5686,Z2294,Z2294⟩,⟨(R u64 (R Z3286 u32 32) 64),Z7123,(R u64 (R Z3286 u32 32) 64),(R u64 (R Z3286 u32 32) 64)⟩⟩,⟨⟨Z894,Z4560,Z894,Z894⟩,⟨Z1713,(R (R Z5246 u32 32) u96 96),Z1713,Z1713⟩,⟨(R (R Z2608 u113 113) u122 122),Z5866,(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,⟨Z3563,Z7311,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,Z7364,(R u65 Z24 65)⟩,⟨Z967,Z4657,Z967,Z967⟩,⟨Z1803,Z5336,Z1803,Z1803⟩,⟨Z2677,Z6623,Z2677,Z2677⟩⟩,⟨⟨Z237,Z3833,Z7637,Z237⟩,⟨Z1122,(R Z4890 u78 78),Z1122,Z1122⟩,⟨(R u110 Z1967 110),(R (R Z5518 u32 32) u96 96),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u53 Z2807 53),Z6830,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z470,(R Z4104 u79 79),Z470,Z470⟩,⟨Z1314,(R Z4995 u79 79),Z1314,Z1314⟩,⟨(R Z2161 u46 46),(R (R Z5623 u32 32) u96 96),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u123 (R u121 Z3036 121) 123),Z7004,(R u123 (R u121 Z3036 121) 123),(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4429 u32 32) u96 96),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1509,(R (R Z5125 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u110 (R Z2396 u78 78) 110),Z5742,(R u110 (R Z2396 u78 78) 110),(R u110 (R Z2396 u78 78) 110)⟩,⟨Z3376,Z7180,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3692,Z7423,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4766 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1838 4),Z5356,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2710,Z6736,Z2710,Z2710⟩⟩,⟨⟨Z304,Z3875,Z7770,Z304⟩,⟨Z1157,(R (R (R Z4924 u32 32) u79 79) u96 96),Z1157,Z1157⟩,⟨(R u111 Z2012 111),Z5552,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2845 117),Z6890,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z544 u79 79),Z4166,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1363 u59 59),(R Z5020 u79 79),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R u123 Z2223 123),(R (R Z5639 u32 32) u96 96),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u123 Z3088 123),Z7061,(R u123 Z3088 123),(R u123 Z3088 123)⟩⟩,⟨⟨(R Z731 u47 47),(R (R Z4450 u32 32) u96 96),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1553,Z5171,Z1553,Z1553⟩,⟨(R u111 (R Z2449 u79 79) 111),Z5787,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,⟨Z3458,Z7202,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3729,Z7448,(R u4 Z157 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1885 53),Z5399,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2735 53),Z6768,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3982 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1182,(R Z4952 u79 79),Z1182,Z1182⟩,⟨Z2052,(R (R Z5590 u32 32) u96 96),Z2052,Z2052⟩,⟨Z2897,Z6917,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4262 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1419 u32 32),(R Z5045 u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2271,Z5662,Z2271,Z2271⟩,⟨(R u111 Z3257 111),Z7084,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u65 Z843 65),Z4476,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1601 u96 96),Z5233,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u110 Z2491 110),Z5837,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3531,Z7281,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3782,Z7510,(R u68 Z173 68)⟩,⟨Z1102,(R Z4855 u78 78),Z1102,Z1102⟩,⟨(R Z1945 u46 46),(R (R Z5440 u32 32) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2760 53),Z6788,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4022 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1233 u96 96),(R Z4977 u79 79),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2077,(R (R Z5607 u32 32) u96 96),Z2077,Z2077⟩,⟨(R u57 Z2928 57),Z6939,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4360,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1472,Z5087,Z1472,Z1472⟩,⟨(R (R Z2319 u46 46) u47 47),Z5697,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3321,Z7132,Z3321,Z3321⟩⟩,⟨⟨Z903,Z4574,Z903,Z903⟩,⟨Z1724,Z5257,Z1724,Z1724⟩,⟨Z2613,Z5872,Z2613,Z2613⟩,⟨Z3570,Z7332,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3671,Z7383,(R u65 Z28 65)⟩,⟨(R u4 Z973 4),Z4720,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1816,(R (R Z5342 u32 32) u96 96),Z1816,Z1816⟩,⟨Z2693,Z6716,Z2693,Z2693⟩⟩,⟨⟨Z249,Z3840,Z7660,Z249⟩,⟨Z1126,(R Z4898 u78 78),Z1126,Z1126⟩,⟨Z1977,Z5522,Z1977,Z1977⟩,⟨(R u53 Z2817 53),Z6839,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4120 u79 79),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1331,(R Z5000 u79 79),Z1331,Z1331⟩,⟨Z2177,(R (R Z5627 u32 32) u96 96),Z2177,Z2177⟩,⟨(R u123 (R u121 Z3040 121) 123),Z7038,(R u123 (R u121 Z3040 121) 123),(R u123 (R u121 Z3040 121) 123)⟩⟩,⟨⟨Z707,(R (R Z4436 u32 32) u96 96),Z707,Z707⟩,⟨Z1519,Z5135,Z1519,Z1519⟩,⟨(R u110 (R Z2400 u78 78) 110),Z5751,(R u110 (R Z2400 u78 78) 110),(R u110 (R Z2400 u78 78) 110)⟩,⟨Z3385,Z7186,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3710,Z7428,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1854 68),Z5366,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2716,Z6740,Z2716,Z2716⟩⟩,⟨⟨(R Z328 u79 79),Z3879,Z7803,(R Z328 u79 79)⟩,⟨Z1163,(R Z4932 u79 79),Z1163,Z1163⟩,⟨(R u111 Z2023 111),Z5562,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z2857,Z6896,Z2857,Z2857⟩⟩,⟨⟨(R u4 Z551 4),Z4182,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1372,(R Z5026 u79 79),Z1372,Z1372⟩,⟨(R u111 Z2233 111),(R (R Z5643 u32 32) u96 96),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7068,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z762,(R (R Z4456 u32 32) u96 96),Z762,Z762⟩,⟨Z1567,Z5191,Z1567,Z1567⟩,⟨(R u111 (R Z2453 u79 79) 111),Z5812,(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,⟨Z3472,Z7220,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3738,Z7455,(R u68 Z161 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1903 117),(R (R Z5418 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2741 117),Z6773,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3992 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1207 u32 32),(R Z4957 u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2058,(R (R Z5594 u32 32) u96 96),Z2058,Z2058⟩,⟨(R Z2906 u128 128),Z6922,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z589 68),Z4282,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1436,(R Z5052 u79 79),Z1436,Z1436⟩,⟨Z2281,Z5671,Z2281,Z2281⟩,⟨(R u64 Z3269 64),Z7107,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z871,Z4490,Z871,Z871⟩,⟨(R Z1605 u79 79),(R (R Z5238 u32 32) u96 96),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2576,Z5851,Z2576,Z2576⟩,⟨Z3540,Z7297,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3789,Z7552,(R u1 Z186 1)⟩,⟨Z1107,(R Z4864 u78 78),Z1107,Z1107⟩,⟨(R Z1950 u46 46),Z5473,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2780 117),Z6797,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4048 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1245 57),(R (R (R Z4981 u32 32) u79 79) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2081,(R (R Z5611 u32 32) u96 96),Z2081,Z2081⟩,⟨(R u57 Z2949 57),Z6961,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z653,(R (R Z4372 u32 32) u96 96),Z653,Z653⟩,⟨Z1481,Z5108,Z1481,Z1481⟩,⟨(R u111 (R u110 Z2325 110) 111),Z5704,(R u111 (R u110 Z2325 110) 111),(R u111 (R u110 Z2325 110) 111)⟩,⟨Z3337,Z7140,Z3337,Z3337⟩⟩,⟨⟨Z914,Z4590,Z914,Z914⟩,⟨Z1744,Z5268,Z1744,Z1744⟩,⟨(R Z2639 u59 59),Z6057,(R Z2639 u59 59),(R Z2639 u59 59)⟩,⟨Z3577,Z7338,Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3585,Z7348,(R u1 Z15 1)⟩,⟨Z938,Z4634,Z938,Z938⟩,⟨Z1762,Z5282,Z1762,Z1762⟩,⟨Z2649,Z6273,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z212 65),Z3803,Z7578,(R u65 Z212 65)⟩,⟨Z1115,(R Z4874 u78 78),Z1115,Z1115⟩,⟨(R u110 Z1959 110),(R (R Z5511 u32 32) u96 96),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u117 Z2785 117),Z6818,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z452,(R (R (R Z4069 u32 32) u79 79) u96 96),Z452,Z452⟩,⟨Z1296,(R (R (R Z4986 u32 32) u79 79) u96 96),Z1296,Z1296⟩,⟨(R u57 Z2095 57),(R (R Z5616 u32 32) u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2954 57),Z6973,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z660,Z4406,Z660,Z660⟩,⟨(R (R Z1498 u89 89) u125 125),(R (R Z5118 u32 32) u96 96),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R u110 Z2379 110),Z5712,(R u110 Z2379 110),(R u110 Z2379 110)⟩,⟨Z3353,Z7165,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3680,Z7401,(R u65 Z33 65)⟩,⟨(R u4 Z984 4),(R (R Z4744 u78 78) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1827 4),(R (R Z5347 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2701,Z6724,Z2701,Z2701⟩⟩,⟨⟨Z277,Z3862,Z7700,Z277⟩,⟨Z1135,(R Z4914 u79 79),Z1135,Z1135⟩,⟨Z2004,Z5531,Z2004,Z2004⟩,⟨(R u53 Z2822 53),Z6851,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z512,Z4142,Z512,Z512⟩,⟨(R Z1340 u122 122),(R Z5011 u79 79),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2210 u47 47) u59 59),(R (R Z5632 u32 32) u96 96),(R (R Z2210 u47 47) u59 59),(R (R Z2210 u47 47) u59 59)⟩,⟨(R u64 Z3069 64),Z7053,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z716,(R (R Z4441 u32 32) u96 96),Z716,Z716⟩,⟨Z1544,Z5150,Z1544,Z1544⟩,⟨(R u111 Z2433 111),Z5764,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3422,Z7192,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3718,Z7437,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4810 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1863 68),Z5376,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2724 53),Z6749,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z334,Z3884,Z334,Z334⟩,⟨Z1175,(R (R (R Z4939 u32 32) u79 79) u96 96),Z1175,Z1175⟩,⟨Z2033,Z5576,Z2033,Z2033⟩,⟨(R u64 Z2876 64),Z6906,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4222,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u123 Z1387 123),(R Z5033 u79 79),(R u123 Z1387 123),(R u123 Z1387 123)⟩,⟨Z2248,(R (R Z5648 u32 32) u96 96),Z2248,Z2248⟩,⟨(R u110 Z3204 110),Z7073,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z4462 u32 32) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1572,Z5205,Z1572,Z1572⟩,⟨(R u64 Z2474 64),Z5824,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3495,Z7238,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3760,Z7477,(R u68 Z166 68)⟩,⟨Z1082,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1082,Z1082⟩,⟨(R u117 Z1913 117),(R (R Z5433 u32 32) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2753,Z6781,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z372 68),(R Z4002 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1218,(R (R (R Z4966 u32 32) u79 79) u96 96),Z1218,Z1218⟩,⟨Z2066,(R (R Z5599 u32 32) u96 96),Z2066,Z2066⟩,⟨(R Z2911 u128 128),Z6927,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z602,(R (R Z4318 u32 32) u96 96),Z602,Z602⟩,⟨(R Z1445 u96 96),Z5057,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2291,Z5683,Z2291,Z2291⟩,⟨(R u64 Z3278 64),Z7116,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z887,Z4512,Z887,Z887⟩,⟨(R u65 Z1698 65),(R (R Z5243 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2599,Z5861,Z2599,Z2599⟩,⟨Z3548,Z7302,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,Z7357,(R u65 Z21 65)⟩,⟨Z956,Z4648,Z956,Z956⟩,⟨Z1777,(R (R Z5314 u32 32) u96 96),Z1777,Z1777⟩,⟨Z2667,Z6513,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z219 65),Z3809,Z7588,(R u65 Z219 65)⟩,⟨Z1119,(R Z4880 u78 78),Z1119,Z1119⟩,⟨(R u110 Z1964 110),(R (R Z5515 u32 32) u96 96),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u117 Z2789 117),Z6824,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z464,(R Z4088 u79 79),Z464,Z464⟩,⟨Z1310,(R (R (R Z4990 u32 32) u79 79) u96 96),Z1310,Z1310⟩,⟨Z2151,(R (R Z5620 u32 32) u96 96),Z2151,Z2151⟩,⟨(R u123 (R u121 Z3027 121) 123),Z6983,(R u123 (R u121 Z3027 121) 123),(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨Z669,(R (R Z4425 u32 32) u96 96),Z669,Z669⟩,⟨Z1506,(R (R Z5122 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u110 Z2386 110),Z5721,(R u110 Z2386 110),(R u110 Z2386 110)⟩,⟨Z3372,Z7177,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3686,Z7414,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z4750 u78 78) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1834 4),(R (R Z5351 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2706,Z6733,Z2706,Z2706⟩⟩,⟨⟨Z301,Z3868,Z7735,Z301⟩,⟨Z1151,(R Z4921 u79 79),Z1151,Z1151⟩,⟨Z2009,Z5545,Z2009,Z2009⟩,⟨(R u117 Z2836 117),Z6885,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z540 u79 79),Z4158,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1349,(R Z5017 u79 79),Z1349,Z1349⟩,⟨(R u111 Z2220 111),(R (R Z5636 u32 32) u96 96),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R Z3076 u59 59),Z7058,(R Z3076 u59 59),(R Z3076 u59 59)⟩⟩,⟨⟨(R Z728 u47 47),(R (R Z4445 u32 32) u96 96),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5164,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 Z2441 111),Z5782,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3451,Z7196,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3724,Z7444,(R u4 Z151 4)⟩,⟨(R u53 Z1038 53),(R Z4819 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1877 53),Z5392,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2729 53),Z6764,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3892,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1179,(R Z4949 u79 79),Z1179,Z1179⟩,⟨Z2044,(R (R Z5587 u32 32) u96 96),Z2044,Z2044⟩,⟨Z2891,Z6910,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z574 68),Z4250,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1404,(R Z5042 u79 79),Z1404,Z1404⟩,⟨Z2267,(R (R Z5652 u32 32) u96 96),Z2267,Z2267⟩,⟨(R (R Z3237 u47 47) u59 59),Z7077,(R (R Z3237 u47 47) u59 59),(R (R Z3237 u47 47) u59 59)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4467 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1594,Z5215,Z1594,Z1594⟩,⟨(R u111 (R u110 Z2484 110) 111),Z5833,(R u111 (R u110 Z2484 110) 111),(R u111 (R u110 Z2484 110) 111)⟩,⟨Z3503,Z7259,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3776,Z7501,(R u68 Z170 68)⟩,⟨Z1098,(R Z4846 u78 78),Z1098,Z1098⟩,⟨Z1937,(R (R Z5437 u32 32) u96 96),Z1937,Z1937⟩,⟨(R u53 Z2757 53),Z6785,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4014 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1230 u96 96),(R Z4972 u79 79),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2072,(R (R Z5604 u32 32) u96 96),Z2072,Z2072⟩,⟨(R u57 Z2925 57),Z6936,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z644,Z4344,Z644,Z644⟩,⟨Z1469,(R (R Z5075 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2295,Z5689,Z2295,Z2295⟩,⟨(R u64 (R Z3287 u32 32) 64),Z7126,(R u64 (R Z3287 u32 32) 64),(R u64 (R Z3287 u32 32) 64)⟩⟩,⟨⟨Z895,Z4562,Z895,Z895⟩,⟨Z1715,Z5248,Z1715,Z1715⟩,⟨(R Z2609 u113 113),Z5867,(R Z2609 u113 113),(R Z2609 u113 113)⟩,⟨Z3566,Z7321,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,Z7365,(R u65 Z25 65)⟩,⟨Z968,Z4658,Z968,Z968⟩,⟨Z1813,Z5338,Z1813,Z1813⟩,⟨Z2680,Z6713,Z2680,Z2680⟩⟩,⟨⟨Z242,Z3835,Z7638,Z242⟩,⟨Z1123,(R Z4892 u78 78),Z1123,Z1123⟩,⟨(R u110 Z1968 110),(R (R Z5519 u32 32) u96 96),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u53 Z2808 53),Z6833,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z476,(R Z4112 u79 79),Z476,Z476⟩,⟨Z1325,(R Z4996 u79 79),Z1325,Z1325⟩,⟨(R Z2162 u46 46),(R (R Z5624 u32 32) u96 96),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u123 (R u121 Z3037 121) 123),Z7010,(R u123 (R u121 Z3037 121) 123),(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4430 u32 32) u96 96),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1510,(R (R Z5126 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u110 (R Z2397 u78 78) 110),Z5746,(R u110 (R Z2397 u78 78) 110),(R u110 (R Z2397 u78 78) 110)⟩,⟨Z3378,Z7181,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3696,Z7424,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1848 68),Z5359,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2713,Z6737,Z2713,Z2713⟩⟩,⟨⟨Z310,Z3876,Z7782,Z310⟩,⟨Z1158,(R Z4925 u79 79),Z1158,Z1158⟩,⟨(R u111 Z2014 111),Z5555,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2846 117),Z6891,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z545 u79 79),Z4172,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1364 u59 59),(R Z5023 u79 79),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨Z2224,(R (R Z5640 u32 32) u96 96),Z2224,Z2224⟩,⟨Z3098,Z7062,Z3098,Z3098⟩⟩,⟨⟨Z758,(R (R Z4452 u32 32) u96 96),Z758,Z758⟩,⟨Z1564,Z5183,Z1564,Z1564⟩,⟨(R u111 (R Z2450 u79 79) 111),Z5793,(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩,⟨Z3465,Z7208,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3733,Z7451,(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z4828 u32 32) u78 78) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1888 53),Z5407,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2736 53),Z6769,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z3984 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1185,(R (R (R Z4953 u32 32) u79 79) u96 96),Z1185,Z1185⟩,⟨Z2054,(R (R Z5591 u32 32) u96 96),Z2054,Z2054⟩,⟨Z2898,Z6919,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z583 68),Z4266,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1420 u32 32),(R Z5046 u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2272,Z5663,Z2272,Z2272⟩,⟨(R u64 Z3265 64),Z7085,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4478,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5235 u32 32) u96 96),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5847,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3533,Z7294,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3784,Z7520,(R u68 Z174 68)⟩,⟨Z1103,(R Z4856 u78 78),Z1103,Z1103⟩,⟨(R Z1946 u46 46),(R (R Z5441 u32 32) u96 96),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2761 53),Z6791,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4026 u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1234 u96 96),(R Z4978 u79 79),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2078,(R (R Z5608 u32 32) u96 96),Z2078,Z2078⟩,⟨(R (R u57 Z2929 57) u59 59),Z6940,(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4368,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1473,(R (R Z5089 u32 32) u96 96),Z1473,Z1473⟩,⟨(R Z2320 u46 46),Z5701,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3325,Z7135,Z3325,Z3325⟩⟩,⟨⟨Z908,Z4578,Z908,Z908⟩,⟨Z1729,Z5261,Z1729,Z1729⟩,⟨Z2623,Z5957,Z2623,Z2623⟩,⟨Z3572,Z7333,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3674,Z7386,(R u65 Z29 65)⟩,⟨(R u4 Z976 4),Z4726,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1817,(R (R Z5343 u32 32) u96 96),Z1817,Z1817⟩,⟨Z2694,Z6718,Z2694,Z2694⟩⟩,⟨⟨Z251,Z3841,Z7665,Z251⟩,⟨Z1127,(R Z4903 u78 78),Z1127,Z1127⟩,⟨Z1984,Z5525,Z1984,Z1984⟩,⟨(R u53 Z2818 53),Z6842,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z490,Z4126,Z490,Z490⟩,⟨(R (R Z1336 u89 89) u122 122),(R Z5001 u79 79),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨(R u110 Z2180 110),(R (R Z5628 u32 32) u96 96),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u123 (R u121 Z3041 121) 123),Z7042,(R u123 (R u121 Z3041 121) 123),(R u123 (R u121 Z3041 121) 123)⟩⟩,⟨⟨Z708,(R (R Z4437 u32 32) u96 96),Z708,Z708⟩,⟨Z1520,Z5137,Z1520,Z1520⟩,⟨(R u111 Z2428 111),Z5753,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3413,Z7188,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3712,Z7429,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4794 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1857 68),Z5369,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2717,Z6742,Z2717,Z2717⟩⟩,⟨⟨(R Z329 u79 79),Z3880,Z7806,(R Z329 u79 79)⟩,⟨Z1164,(R Z4933 u79 79),Z1164,Z1164⟩,⟨Z2026,Z5564,Z2026,Z2026⟩,⟨Z2859,Z6901,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z554 4),Z4188,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1373,(R Z5027 u79 79),Z1373,Z1373⟩,⟨(R u123 (R u111 Z2234 111) 123),(R (R Z5644 u32 32) u96 96),(R u123 (R u111 Z2234 111) 123),(R u123 (R u111 Z2234 111) 123)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7069,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4457 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1568,Z5192,Z1568,Z1568⟩,⟨Z2454,Z5814,Z2454,Z2454⟩,⟨Z3488,Z7227,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3739,Z7456,(R u68 Z162 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1905 117),Z5424,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2744 117),Z6774,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3993 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1208 u32 32),(R Z4959 u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2059,(R (R Z5595 u32 32) u96 96),Z2059,Z2059⟩,⟨(R Z2907 u128 128),Z6923,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4286,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1441 u96 96),(R Z5053 u79 79),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2282,Z5676,Z2282,Z2282⟩,⟨(R u64 Z3270 64),Z7108,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z875,Z4498,Z875,Z875⟩,⟨Z1659,(R (R Z5239 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2581,Z5852,Z2581,Z2581⟩,⟨Z3543,Z7298,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3791,Z7555,(R u65 Z202 65)⟩,⟨Z1108,(R Z4865 u78 78),Z1108,Z1108⟩,⟨Z1951,Z5479,Z1951,Z1951⟩,⟨(R u117 Z2781 117),Z6798,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4052 u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z4982 u32 32) u79 79) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2082,(R (R Z5612 u32 32) u96 96),Z2082,Z2082⟩,⟨(R u57 Z2950 57),Z6962,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z654,Z4373,Z654,Z654⟩,⟨Z1487,Z5113,Z1487,Z1487⟩,⟨(R u111 Z2336 111),Z5705,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3339,Z7147,Z3339,Z3339⟩⟩,⟨⟨Z915,Z4606,Z915,Z915⟩,⟨Z1750,Z5273,Z1750,Z1750⟩,⟨Z2645,Z6109,Z2645,Z2645⟩,⟨Z3579,Z7341,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3589,Z7353,(R u1 Z17 1)⟩,⟨Z940,Z4635,Z940,Z940⟩,⟨Z1763,Z5289,Z1763,Z1763⟩,⟨(R u123 Z2659 123),Z6329,(R u123 Z2659 123),(R u123 Z2659 123)⟩⟩,⟨⟨(R u65 Z213 65),Z3805,Z7579,(R u65 Z213 65)⟩,⟨Z1116,(R Z4876 u78 78),Z1116,Z1116⟩,⟨(R u110 Z1961 110),(R (R Z5512 u32 32) u96 96),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u117 Z2786 117),Z6819,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z459,(R (R (R Z4070 u32 32) u79 79) u96 96),Z459,Z459⟩,⟨Z1302,(R (R (R Z4987 u32 32) u79 79) u96 96),Z1302,Z1302⟩,⟨(R u57 Z2100 57),(R (R Z5617 u32 32) u96 96),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2955 57),Z6976,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z663,(R (R Z4421 u32 32) u96 96),Z663,Z663⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R Z5119 u32 32) u96 96),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u110 Z2380 110),Z5713,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3355,Z7173,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,Z7402,(R u65 Z34 65)⟩,⟨(R u4 Z986 4),(R (R Z4747 u78 78) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1828 4),(R (R Z5348 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2703,Z6725,Z2703,Z2703⟩⟩,⟨⟨(R Z279 u78 78),Z3863,Z7718,(R Z279 u78 78)⟩,⟨Z1137,(R Z4918 u79 79),Z1137,Z1137⟩,⟨(R u111 Z2005 111),Z5535,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2833 117),Z6869,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z514,Z4150,Z514,Z514⟩,⟨Z1341,(R Z5012 u79 79),Z1341,Z1341⟩,⟨(R (R Z2212 u47 47) u59 59),(R (R Z5633 u32 32) u96 96),(R (R Z2212 u47 47) u59 59),(R (R Z2212 u47 47) u59 59)⟩,⟨(R u64 Z3070 64),Z7055,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z717,(R (R Z4442 u32 32) u96 96),Z717,Z717⟩,⟨(R (R Z1547 u78 78) u96 96),Z5154,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u111 Z2435 111),Z5768,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3424,Z7193,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3719,Z7438,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1030 53),(R Z4811 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1864 68),Z5378,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2725 53),Z6751,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3885,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1176,(R Z4940 u79 79),Z1176,Z1176⟩,⟨Z2034,Z5582,Z2034,Z2034⟩,⟨(R u64 Z2877 64),Z6907,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4226,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1388 u89 89),(R Z5034 u79 79),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2254,(R (R Z5649 u32 32) u96 96),Z2254,Z2254⟩,⟨(R (R (R Z3206 u122 122) u125 125) u128 128),Z7074,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4464 u32 32) u96 96),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1573,(R (R Z5209 u32 32) u96 96),Z1573,Z1573⟩,⟨(R (R Z2476 u46 46) u47 47),Z5826,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3498,Z7239,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3762,Z7490,(R u68 Z167 68)⟩,⟨Z1088,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1088,Z1088⟩,⟨(R u117 Z1914 117),(R (R Z5434 u32 32) u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2754 53),Z6782,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4008 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1221,(R Z4967 u79 79),Z1221,Z1221⟩,⟨Z2068,(R (R Z5600 u32 32) u96 96),Z2068,Z2068⟩,⟨(R u57 Z2916 57),Z6933,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z603,Z4324,Z603,Z603⟩,⟨(R Z1446 u96 96),(R (R Z5060 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2292,Z5684,Z2292,Z2292⟩,⟨(R u64 Z3281 64),Z7118,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z888,Z4556,Z888,Z888⟩,⟨(R (R Z1706 u105 105) u113 113),(R (R Z5244 u32 32) u96 96),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2602,Z5862,Z2602,Z2602⟩,⟨Z3550,Z7305,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,Z7360,(R u65 Z22 65)⟩,⟨Z964,Z4650,Z964,Z964⟩,⟨Z1782,(R (R Z5327 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2668,Z6515,Z2668,Z2668⟩⟩,⟨⟨Z225,Z3823,Z7600,Z225⟩,⟨Z1120,(R Z4881 u78 78),Z1120,Z1120⟩,⟨(R u110 Z1965 110),(R (R Z5516 u32 32) u96 96),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2805,Z6827,Z2805,Z2805⟩⟩,⟨⟨Z466,(R Z4092 u79 79),Z466,Z466⟩,⟨Z1311,(R Z4992 u79 79),Z1311,Z1311⟩,⟨(R Z2157 u46 46),(R (R Z5621 u32 32) u96 96),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u123 (R u121 Z3028 121) 123),Z6987,(R u123 (R u121 Z3028 121) 123),(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4426 u32 32) u96 96),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1507,(R (R Z5123 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u110 Z2388 110),Z5724,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨Z3373,Z7178,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3689,Z7417,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1836 4),Z5352,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2707,Z6734,Z2707,Z2707⟩⟩,⟨⟨Z302,Z3873,Z7742,Z302⟩,⟨Z1154,(R Z4922 u79 79),Z1154,Z1154⟩,⟨Z2010,Z5550,Z2010,Z2010⟩,⟨(R u117 Z2843 117),Z6886,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z541 u79 79),Z4160,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1355,(R Z5018 u79 79),Z1355,Z1355⟩,⟨(R u123 (R u111 Z2221 111) 123),(R (R Z5637 u32 32) u96 96),(R u123 (R u111 Z2221 111) 123),(R u123 (R u111 Z2221 111) 123)⟩,⟨(R u123 Z3086 123),Z7059,(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨(R Z729 u47 47),(R (R Z4446 u32 32) u96 96),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R Z1551 u78 78),Z5167,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u111 Z2444 111),Z5783,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3454,Z7197,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3725,Z7445,(R u4 Z154 4)⟩,⟨(R u117 Z1053 117),(R Z4824 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1879 53),Z5395,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2731 53),Z6766,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z3922 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1180,(R Z4950 u79 79),Z1180,Z1180⟩,⟨Z2047,(R (R Z5588 u32 32) u96 96),Z2047,Z2047⟩,⟨Z2892,Z6911,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z577 68),Z4257,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1410,(R Z5043 u79 79),Z1410,Z1410⟩,⟨Z2268,Z5654,Z2268,Z2268⟩,⟨(R u123 (R u111 Z3254 111) 123),Z7080,(R u123 (R u111 Z3254 111) 123),(R u123 (R u111 Z3254 111) 123)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4468 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1597,Z5219,Z1597,Z1597⟩,⟨(R u111 Z2485 111),Z5834,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3527,Z7260,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3778,Z7504,(R u68 Z171 68)⟩,⟨Z1100,(R Z4847 u78 78),Z1100,Z1100⟩,⟨Z1940,(R (R Z5438 u32 32) u96 96),Z1940,Z1940⟩,⟨(R u53 Z2758 53),Z6786,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z384,(R Z4018 u78 78),Z384,Z384⟩,⟨Z1231,(R Z4975 u79 79),Z1231,Z1231⟩,⟨Z2073,(R (R Z5605 u32 32) u96 96),Z2073,Z2073⟩,⟨(R u57 Z2926 57),Z6937,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z645,Z4348,Z645,Z645⟩,⟨Z1470,Z5079,Z1470,Z1470⟩,⟨(R (R Z2316 u46 46) u47 47),Z5691,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3317,Z7128,Z3317,Z3317⟩⟩,⟨⟨Z897,Z4564,Z897,Z897⟩,⟨Z1718,Z5254,Z1718,Z1718⟩,⟨(R (R Z2610 u113 113) u122 122),Z5870,(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,⟨Z3568,Z7323,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3637,Z7368,(R u65 Z26 65)⟩,⟨Z969,Z4672,Z969,Z969⟩,⟨Z1814,(R (R Z5340 u32 32) u96 96),Z1814,Z1814⟩,⟨Z2691,Z6714,Z2691,Z2691⟩⟩,⟨⟨Z243,Z3837,Z7641,Z243⟩,⟨Z1124,(R Z4895 u78 78),Z1124,Z1124⟩,⟨(R u110 Z1970 110),(R (R Z5520 u32 32) u96 96),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u53 Z2809 53),Z6834,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z482,(R Z4118 u79 79),Z482,Z482⟩,⟨Z1326,(R Z4998 u79 79),Z1326,Z1326⟩,⟨(R u110 Z2173 110),(R (R Z5625 u32 32) u96 96),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u123 (R u121 Z3038 121) 123),Z7022,(R u123 (R u121 Z3038 121) 123),(R u123 (R u121 Z3038 121) 123)⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4432 u32 32) u96 96),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1517,Z5128,Z1517,Z1517⟩,⟨(R u110 (R Z2398 u78 78) 110),Z5747,(R u110 (R Z2398 u78 78) 110),(R u110 (R Z2398 u78 78) 110)⟩,⟨Z3380,Z7182,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3707,Z7425,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4780 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1851 68),Z5360,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2714,Z6738,Z2714,Z2714⟩⟩,⟨⟨Z317,Z3877,Z7785,Z317⟩,⟨Z1160,(R Z4927 u79 79),Z1160,Z1160⟩,⟨(R u111 Z2018 111),Z5557,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u117 Z2847 117),Z6892,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z546,Z4178,Z546,Z546⟩,⟨(R Z1365 u59 59),(R Z5024 u79 79),(R Z1365 u59 59),(R Z1365 u59 59)⟩,⟨(R u123 Z2225 123),(R (R Z5641 u32 32) u96 96),(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R (R Z3104 u122 122) u128 128),Z7063,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨Z759,(R (R Z4453 u32 32) u96 96),Z759,Z759⟩,⟨Z1565,Z5187,Z1565,Z1565⟩,⟨(R u111 (R Z2451 u79 79) 111),Z5806,(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩,⟨Z3467,Z7217,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3735,Z7453,(R u68 Z159 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1891 53),Z5416,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2737 117),Z6770,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z3985 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1186,(R Z4954 u79 79),Z1186,Z1186⟩,⟨Z2055,(R (R Z5592 u32 32) u96 96),Z2055,Z2055⟩,⟨Z2901,Z6920,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z586 68),Z4274,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1424,(R Z5048 u79 79),Z1424,Z1424⟩,⟨Z2275,Z5668,Z2275,Z2275⟩,⟨(R u64 Z3266 64),Z7096,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z4486,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5236 u32 32) u96 96),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5848,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3534,Z7295,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3786,Z7533,(R u1 Z176 1)⟩,⟨Z1104,(R Z4857 u78 78),Z1104,Z1104⟩,⟨(R Z1948 u46 46),(R (R Z5442 u32 32) u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2762 53),Z6794,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4034 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R (R (R Z4979 u32 32) u79 79) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2079,(R (R Z5609 u32 32) u96 96),Z2079,Z2079⟩,⟨(R u57 Z2947 57),Z6941,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4369 u32 32) u96 96),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1475,Z5095,Z1475,Z1475⟩,⟨(R Z2321 u47 47),Z5702,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3331,Z7137,Z3331,Z3331⟩⟩,⟨⟨Z911,Z4580,Z911,Z911⟩,⟨Z1735,Z5264,Z1735,Z1735⟩,⟨(R Z2634 u59 59),Z5981,(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3574,Z7334,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3675,Z7398,(R u65 Z30 65)⟩,⟨(R u4 Z978 4),Z4728,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1818,(R (R Z5344 u32 32) u96 96),Z1818,Z1818⟩,⟨Z2695,Z6719,Z2695,Z2695⟩⟩,⟨⟨Z254,Z3854,Z7671,Z254⟩,⟨Z1128,(R Z4905 u79 79),Z1128,Z1128⟩,⟨(R Z1998 u47 47),Z5528,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2819 53),Z6843,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z491 u78 78),Z4132,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R Z1337 u89 89) u122 122),(R Z5006 u79 79),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R (R Z2186 u105 105) u122 122),(R (R Z5629 u32 32) u96 96),(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,⟨(R u123 Z3050 123),Z7044,(R u123 Z3050 123),(R u123 Z3050 123)⟩⟩,⟨⟨Z710,(R (R Z4438 u32 32) u96 96),Z710,Z710⟩,⟨Z1531,Z5144,Z1531,Z1531⟩,⟨(R u111 Z2429 111),Z5757,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3415,Z7189,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3713,Z7432,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4798 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1859 68),Z5372,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2718,Z6743,Z2718,Z2718⟩⟩,⟨⟨Z330,Z3881,Z7810,Z330⟩,⟨Z1165,(R Z4934 u79 79),Z1165,Z1165⟩,⟨Z2030,Z5568,Z2030,Z2030⟩,⟨(R u64 Z2868 64),Z6902,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4202 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u123 Z1374 123),(R Z5028 u79 79),(R u123 Z1374 123),(R u123 Z1374 123)⟩,⟨Z2242,(R (R Z5645 u32 32) u96 96),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7070,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4458 u32 32) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1569,Z5193,Z1569,Z1569⟩,⟨(R u64 Z2471 64),Z5815,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3489,Z7229,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3741,Z7459,(R u68 Z163 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1907 117),Z5429,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2745 117),Z6777,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1211,(R Z4963 u79 79),Z1211,Z1211⟩,⟨Z2060,(R (R Z5596 u32 32) u96 96),Z2060,Z2060⟩,⟨Z2908,Z6924,Z2908,Z2908⟩⟩,⟨⟨(R u68 Z592 68),Z4290,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1442 u96 96),(R Z5054 u79 79),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2284,Z5677,Z2284,Z2284⟩,⟨(R u64 Z3272 64),Z7110,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z877,Z4502,Z877,Z877⟩,⟨(R u1 Z1663 1),(R (R Z5240 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,Z5855,Z2582,Z2582⟩,⟨Z3545,Z7299,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3799,Z7567,(R u65 Z206 65)⟩,⟨Z1110,(R Z4868 u78 78),Z1110,Z1110⟩,⟨(R u110 Z1952 110),Z5508,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u117 Z2782 117),Z6809,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4056 u79 79),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R u57 Z1253 57),(R (R (R Z4983 u32 32) u79 79) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2086 57),(R (R Z5613 u32 32) u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2951 57),Z6964,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z655,Z4384,Z655,Z655⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R Z5115 u32 32) u96 96),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R u110 Z2375 110),Z5706,(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨Z3341,Z7150,Z3341,Z3341⟩⟩,⟨⟨Z916,Z4612,Z916,Z916⟩,⟨Z1755,Z5274,Z1755,Z1755⟩,⟨Z2646,Z6121,Z2646,Z2646⟩,⟨Z3581,Z7343,Z3581,Z3581⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34112 ok34112)
