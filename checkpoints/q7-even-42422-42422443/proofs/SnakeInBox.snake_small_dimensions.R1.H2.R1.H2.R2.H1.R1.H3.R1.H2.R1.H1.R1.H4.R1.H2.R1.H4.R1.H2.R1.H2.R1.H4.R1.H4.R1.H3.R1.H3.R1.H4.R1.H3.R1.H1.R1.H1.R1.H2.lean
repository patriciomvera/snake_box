import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s27019 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3457359) (lf 155655) (lf 155655)) (node (lf 8707709976289488437388) (lf 102262903357486) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388872717) (lf 1035953266674679908) (lf 44535388872717) (lf 44535388872717)) (node (lf 1663147) (lf 8560280120191559106574) (lf 1663147) (lf 1663147))) (node (node (lf 3288473615) (lf 3539315) (lf 3288473615) (lf 3288473615)) (node (lf 34638441930791) (lf 98964368916532) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762089264516544363790356) (lf 1022425976996937748) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121131109) (lf 7305757426680649449520) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671579275) (lf 139648580960302) (lf 10671579275) (lf 10671579275)) (node (lf 68723570810925) (lf 1144016568390123578) (lf 68723570810925) (lf 68723570810925)) (node (lf 9224371956933029675210) (lf 1022420480512458788) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8523849849)) (node (node (lf 125906229502117) (lf 119857371611226) (lf 125906229502117) (lf 125906229502117)) (node (lf 4765294659) (lf 1144026463994773580) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 1022431477373730878) (lf 1859779) (lf 1859779)) (lf 3227941))) (node (node (node (lf 303109) (lf 3178841) (lf 303109) (lf 303109)) (node (lf 62126769446957) (lf 119855089664046) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535523106831) (lf 139646433427568) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211047) (lf 8560226080294565445652) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161191059) (lf 3473791) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 9371864823832450269238) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 1022425977131155478) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 8560280143281303289912) (lf 8121147479) (lf 8121147479))) (node (node (lf 14832328845) (lf 1026920781202620470) (lf 14832328845) (lf 14832328845)) (node (lf 69823350956091) (lf 8486457142587358347328) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853197) (lf 1022425978204897318) (lf 14832853197) (lf 14832853197)) (lf 3326211)) (node (node (lf 126456052375714) (lf 819749693805674540) (lf 126456052375714) (lf 126456052375714)) (node (lf 125908377182403) (lf 113258020143182) (lf 125908377182403) (lf 125908377182403)) (node (lf 65428391796839) (lf 1022439174492110918) (lf 65428391796839) (lf 65428391796839)) (lf 3211569))) (node (node (node (lf 1812062219) (lf 3342687) (lf 1812062219) (lf 1812062219)) (node (lf 12550840499) (lf 7084387492795500675124) (lf 12550840499) (lf 12550840499)) (node (lf 8781650092016033906830) (lf 882782499422896140) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584161841) (lf 8560226083593100328986) (lf 7584161841) (lf 7584161841))) (node (node (lf 14295670933) (lf 1144030862041055237) (lf 14295670933) (lf 14295670933)) (node (lf 94300641436780481642561560) (lf 100063880544310) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 119311441649815) (lf 1022431474957811738) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440295481) (lf 8560280160873489334360) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 122608365592731) (lf 954868684722700352) (lf 122608365592731) (lf 122608365592731)) (node (lf 140200551833759) (lf 9371972915721065496640) (lf 140200551833759) (lf 140200551833759)) (node (lf 14967038159) (lf 990888681689284656) (lf 14967038159) (lf 14967038159)) (lf 3326221)) (node (node (lf 3959791659) (lf 7822284272944942678060) (lf 3959791659) (lf 3959791659)) (node (lf 1035945575865442498) (lf 1035944470581657684) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66528037642343) (lf 639588115048153100) (lf 66528037642343) (lf 66528037642343)) (lf 3326265))) (node (node (node (lf 13758472331) (lf 3309929) (lf 13758472331) (lf 13758472331)) (node (lf 93091568007182266614972436) (lf 8412670159695316156468) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430150867) (lf 1022424877082640398) (lf 14430150867) (lf 14430150867)) (node (lf 111830139851395718072385586) (lf 8560081973902582349860) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825410071) (lf 94568604106796) (lf 3825410071) (lf 3825410071)) (node (lf 105016045559963) (lf 954865383100809274) (lf 105016045559963) (lf 105016045559963)) (node (lf 1549304248486494232) (lf 108858295500832) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 8389501021)) (node (node (lf 2617548835) (lf 113260301779022) (lf 2617548835) (lf 2617548835)) (node (lf 4362575921) (lf 9371900864724097204300) (lf 4362575921) (lf 4362575921)) (node (lf 14967087321) (lf 1022421581634715708) (lf 14967087321) (lf 14967087321)) (lf 3326231)) (node (node (lf 90673421184014633310388236) (lf 94566322405420) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5302214667) (lf 117655798153302) (lf 5302214667) (lf 5302214667)) (node (lf 909387) (lf 792711602964267022) (lf 909387) (lf 909387)) (lf 3260741)))) (node (node (node (node (lf 286739) (lf 3244369) (lf 286739) (lf 286739)) (node (lf 61027123601455) (lf 105561438289966) (lf 61027123601455) (lf 61027123601455)) (node (lf 100344827939109294114947084) (lf 125352647983204) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194637) (lf 936830091722489876) (lf 7584194637) (lf 7584194637))) (node (node (lf 5435957261) (lf 3449251) (lf 5435957261) (lf 5435957261)) (node (lf 65425170161703) (lf 1144013269855338548) (lf 65425170161703) (lf 65425170161703)) (node (lf 102762974726248130400518164) (lf 1022438071625023508) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389566549) (lf 8560172052492199690288) (lf 8389566549) (lf 8389566549))) (node (node (lf 14698111123) (lf 954862087652933684) (lf 14698111123) (lf 14698111123)) (node (lf 12953559227) (lf 7822338327135587500096) (lf 12953559227) (lf 12953559227)) (node (lf 9224371956382669815962) (lf 1022425978070679588) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8523817025)) (node (node (lf 1026919682631049378) (lf 125354929750116) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14161633475) (lf 8043735292514105196622) (lf 14161633475) (lf 14161633475)) (node (lf 59930430971941) (lf 891820485003231300) (lf 59930430971941) (lf 59930430971941)) (lf 3211559))) (node (node (node (lf 319495) (lf 3342681) (lf 319495) (lf 319495)) (node (lf 91882494649641645491159056) (lf 126451354222638) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 52232104501263) (lf 138001863434308) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735143) (lf 8560036930209727168534) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013756563) (lf 10604216325) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 954863184077553718) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65427317923927) (lf 1022439171270885398) (lf 65427317923927) (lf 65427317923927)) (node (lf 8523800631) (lf 8560181066288524214332) (lf 8523800631) (lf 8523800631))) (node (node (lf 14832607381) (lf 1144014371514466358) (lf 14832607381) (lf 14832607381)) (node (lf 69823216705591) (lf 9371900858127027437632) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832804045) (lf 1044959919260631078) (lf 14832804045) (lf 14832804045)) (lf 3547567)) (node (node (lf 3288670247) (lf 1144008871808188460) (lf 3288670247) (lf 3288670247)) (node (lf 1026937276964839618) (lf 963886876812034132) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 57731273252903) (lf 990906273875329104) (lf 57731273252903) (lf 57731273252903)) (lf 3375413))) (node (node (node (lf 11476787339) (lf 3424613) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 7822284277342989189172) (lf 12282388627) (lf 12282388627)) (node (lf 1513271052884099088) (lf 972854491970469900) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 974965) (lf 1044931877552914464) (lf 974965) (lf 974965))) (node (node (lf 10256632912558071889926) (lf 8322416647) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12416630964) (lf 1144014369366966326) (lf 12416630964) (lf 12416630964)) (node (lf 135804116066455) (lf 124805575901216) (lf 135804116066455) (lf 135804116066455)) (lf 8120901689)) (node (node (lf 122608365592719) (lf 105563720384576) (lf 122608365592719) (lf 122608365592719)) (node (lf 1144019871287656606) (lf 9371981922920320254016) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 14966972575) (lf 1044959919931719728) (lf 14966972575) (lf 14966972575)) (lf 3260687)) (node (node (lf 11611234467) (lf 9371810775139363586092) (lf 11611234467) (lf 11611234467)) (node (lf 1908935) (lf 116556554960980) (lf 1908935) (lf 1908935)) (node (lf 66527500738601) (lf 792710503452639244) (lf 66527500738601) (lf 66527500738601)) (lf 3473723))) (node (node (node (lf 43433863553039) (lf 3441003) (lf 43433863553039) (lf 43433863553039)) (node (lf 103916265447589) (lf 963869284357554228) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698602707) (lf 1044959917650018318) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 8560226089090658467876) (lf 2007251) (lf 2007251))) (node (node (lf 5972893717) (lf 98966650126382) (lf 5972893717) (lf 5972893717)) (node (lf 9224218816401005428890) (lf 963872583160873018) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1794139) (lf 118753900298272) (lf 1794139) (lf 1794139)) (lf 2089087)) (node (node (lf 11208532131) (lf 963886879093735508) (lf 11208532131) (lf 11208532131)) (node (lf 4362543137) (lf 981896876469731404) (lf 4362543137) (lf 4362543137)) (node (lf 122060556402896) (lf 1022425979681292348) (lf 122060556402896) (lf 122060556402896)) (lf 3277083)) (node (node (lf 97318390292621) (lf 1144008871808827436) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698520779) (lf 1144031961552978006) (lf 14698520779) (lf 14698520779)) (node (lf 614443) (lf 6936768483318561112078) (lf 614443) (lf 614443)) (lf 3211591)))) (node (node (node (node (lf 1335435) (lf 3391829) (lf 1335435) (lf 1335435)) (node (lf 91277957943849737030778894) (lf 1144026463994478638) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854109071898132676) (lf 1144039658134405220) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693613) (lf 7674584206371291693076) (lf 7315693613) (lf 7315693613))) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 9371783759039157452854) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307415701) (lf 124804636344342) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852433461) (lf 8191291214212866113584) (lf 7852433461) (lf 7852433461))) (node (node (lf 102815008776339) (lf 98966650683444) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115557138605) (lf 918839885421969472) (lf 106115557138605) (lf 106115557138605)) (node (lf 68725718605901) (lf 1044959919126413348) (lf 68725718605901) (lf 68725718605901)) (lf 8389533761)) (node (node (lf 88858040197222780681601030) (lf 126454441377894) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55530505150531) (lf 963883578277150798) (lf 55530505150531) (lf 55530505150531)) (node (lf 107598678076771388835266596) (lf 1022435875822960708) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375405))) (node (node (node (lf 204817) (lf 3473755) (lf 204817) (lf 204817)) (node (lf 12886352044) (lf 8322416686) (lf 12886352044) (lf 12886352044)) (node (lf 114912858267791) (lf 1022401787203895308) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735087) (lf 8560081966206000955414) (lf 8523735087) (lf 8523735087))) (node (node (lf 46732801122323) (lf 1144008871808172039) (lf 46732801122323) (lf 46732801122323)) (node (lf 66524279136309) (lf 981884781841825846) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232641372183) (lf 1022408385213284378) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783975) (lf 8560280145480326545468) (lf 17114783975) (lf 17114783975))) (node (node (lf 120958896783508) (lf 963872585442574394) (lf 120958896783508) (lf 120958896783508)) (node (lf 106115691405471) (lf 981890279399964736) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825364451407) (lf 1022420481317765168) (lf 69825364451407) (lf 69825364451407)) (lf 3227913)) (node (node (lf 3825541157) (lf 810742499248603180) (lf 3825541157) (lf 3825541157)) (node (lf 12027736546106338197510) (lf 981901275053113428) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407277777063) (lf 1044959922079203408) (lf 131407277777063) (lf 131407277777063)) (lf 3408183))) (node (node (node (lf 7453250302387237781643) (lf 3408231) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538661834773) (lf 864790092823658548) (lf 33538661834773) (lf 33538661834773)) (node (lf 1712333) (lf 1022398488803180558) (lf 1712333) (lf 1712333)) (node (lf 958515) (lf 936852081955274784) (lf 958515) (lf 958515))) (node (node (lf 118209782210711) (lf 139646433427463) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638710399003) (lf 864793391358541882) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076770979996205891734) (lf 101161713991712) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1040507)) (node (node (lf 999903581552459918) (lf 927853684028194892) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35738356228129) (lf 105561438748736) (lf 35738356228129) (lf 35738356228129)) (node (lf 140202699612367) (lf 1022421581366280248) (lf 140202699612367) (lf 140202699612367)) (lf 3277077)) (node (node (lf 12550758539) (lf 954857687324721196) (lf 12550758539) (lf 12550758539)) (node (lf 1777873) (lf 1144030862041382996) (lf 1777873) (lf 1777873)) (node (lf 13282196226605860044840) (lf 7674638245168773726220) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3350935))) (node (node (node (lf 9961593105863934074886) (lf 3285391) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 103915996881045) (lf 1026919678603984948) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698569875) (lf 1022408384810631188) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 8560118003799113007142) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 113260301500462) (lf 1269787) (lf 1269787)) (node (lf 35738222026797) (lf 1026922977138868282) (lf 35738222026797) (lf 35738222026797)) (node (lf 52232909905947) (lf 122052435230752) (lf 52232909905947) (lf 52232909905947)) (lf 140204310388959)) (node (node (lf 55528894308389) (lf 116558836727892) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691389105) (lf 1026932872743518284) (lf 106115691389105) (lf 106115691389105)) (node (lf 14765719760) (lf 1022435875286089788) (lf 14765719760) (lf 14765719760)) (lf 3277089)) (node (node (lf 103915728511117) (lf 864791188308672558) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893197963) (lf 1035947769116541018) (lf 13893197963) (lf 13893197963)) (node (lf 1941707) (lf 8560117990604973473806) (lf 1941707) (lf 1941707)) (lf 3342663)))) (node (node (node (node (lf 1597603) (lf 3408215) (lf 1597603) (lf 1597603)) (node (lf 62126769446959) (lf 116556554731566) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854107422429315212) (lf 126452159676518) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 8560081965106489327636) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812127763) (lf 3539325) (lf 1812127763) (lf 1812127763)) (node (lf 100617327796375) (lf 864791192066850870) (lf 100617327796375) (lf 100617327796375)) (node (lf 8117540287063797563540) (lf 1022413882503069718) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134705476960436) (lf 7969840217733447778360) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 10403094669) (lf 864791194616987702) (lf 10403094669) (lf 10403094669)) (node (lf 864795044787683500) (lf 927847084676726848) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 14832853197) (lf 1022420480646676518) (lf 14832853197) (lf 14832853197)) (lf 3195139)) (node (node (lf 88859811120685952352403462) (lf 139648580960368) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940561512599404548) (lf 1035941172315209806) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9003074085041039229092) (lf 1044959921273897028) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3408175))) (node (node (node (lf 1138699) (lf 3244381) (lf 1138699) (lf 1138699)) (node (lf 3691421747) (lf 139646433460270) (lf 3691421747) (lf 3691421747)) (node (lf 8191291231262545068174) (lf 1022413881831981068) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718415) (lf 8560136009401529499670) (lf 17114718415) (lf 17114718415))) (node (node (lf 83418980840614172431630340) (lf 1144016568389681157) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524816023605) (lf 1026920778920919094) (lf 66524816023605) (lf 66524816023605)) (node (lf 103367511432038389123694614) (lf 1022421579353014298) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781943) (lf 8191246189211708604484) (lf 16577781943) (lf 16577781943))) (node (node (lf 105014032031895) (lf 102265185566778) (lf 105014032031895) (lf 105014032031895)) (node (lf 140200686117023) (lf 8486529200181396406336) (lf 140200686117023) (lf 140200686117023)) (node (lf 14967070935) (lf 1022424879364341808) (lf 14967070935) (lf 14967070935)) (lf 3178765)) (node (node (lf 7046897705) (lf 7084387488397454164012) (lf 7046897705) (lf 7046897705)) (node (lf 15503843527) (lf 1026937271326900308) (lf 15503843527) (lf 15503843527)) (node (lf 9076870067985174806694) (lf 1044959922616074328) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211577))) (node (node (node (lf 9887797105876965343236) (lf 3539303) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339638464533) (lf 918833288352202804) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107619411) (lf 1022413881966198798) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 1044949469739221024) (lf 974899) (lf 974899))) (node (node (lf 117659959279767) (lf 810742501530304556) (lf 117659959279767) (lf 117659959279767)) (node (lf 94905178124558541550665754) (lf 9371864826031473524794) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426882133) (lf 104460248924192) (lf 66526426882133) (lf 66526426882133)) (lf 2056411)) (node (node (lf 158333969637400) (lf 112160790216780) (lf 158333969637400) (lf 158333969637400)) (node (lf 35738222010417) (lf 927853681478058060) (lf 35738222010417) (lf 35738222010417)) (node (lf 122609976598687) (lf 1022435875017654328) (lf 122609976598687) (lf 122609976598687)) (lf 3211543)) (node (node (lf 26941055082509) (lf 1026915281094344748) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 8486529212276024311894) (lf 1663051) (lf 1663051)) (node (lf 1007725) (lf 8560172032700990390284) (lf 1007725) (lf 1007725)) (lf 3490115))) (node (node (node (lf 13825597578) (lf 3391859) (lf 13825597578) (lf 13825597578)) (node (lf 9002839869819446395028) (lf 1035926877858742324) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51133264076821) (lf 1022420479438716948) (lf 51133264076821) (lf 51133264076821)) (node (lf 1728691) (lf 6936804530807277813808) (lf 1728691) (lf 1728691))) (node (node (lf 1270064574753816586) (lf 126454441230382) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 68723570860077) (lf 1035930176930496570) (lf 68723570860077) (lf 68723570860077)) (node (lf 104576584825608357357895706) (lf 1022408385884373028) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1148555360443678910)) (node (node (lf 88255274414891845003001860) (lf 117658348355670) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115624304824) (lf 1035940072535146572) (lf 106115624304824) (lf 106115624304824)) (node (lf 811075) (lf 1044938474623098940) (lf 811075) (lf 811075)) (lf 3424547)) (node (node (lf 8707709976289488486564) (lf 100063880069166) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 1144034160576168026) (lf 1679437) (lf 1679437)) (node (lf 1958059) (lf 7674728318260832927758) (lf 1958059) (lf 1958059)) (lf 3490125))))) (node (node (node (node (node (lf 155659) (lf 3490127) (lf 155659) (lf 155659)) (node (lf 34637904994343) (lf 1144016568389681198) (lf 34637904994343) (lf 34637904994343)) (node (lf 51132727140365) (lf 1035953266943115364) (lf 51132727140365) (lf 51132727140365)) (node (lf 9224444023323630321834) (lf 675621310113693716) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957263) (lf 3252619) (lf 5435957263) (lf 5435957263)) (node (lf 65425170178103) (lf 1144013269855240244) (lf 65425170178103) (lf 65425170178103)) (node (lf 102762974726248130400632852) (lf 1022431474555158548) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121131093) (lf 7674692308155511570480) (lf 8121131093) (lf 8121131093))) (node (node (lf 12550660251) (lf 819754098831573044) (lf 12550660251) (lf 12550660251)) (node (lf 11658900736126696767540) (lf 102262903865402) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 9224371956933029675162) (lf 1022421580024102948) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8523849841)) (node (node (lf 98967590576290) (lf 119857371643994) (lf 98967590576290) (lf 98967590576290)) (node (lf 97322144410151951708749891) (lf 112158508515404) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1859747) (lf 1022435875420307518) (lf 1859747) (lf 1859747)) (lf 3260709))) (node (node (node (lf 565253) (lf 3211609) (lf 565253) (lf 565253)) (node (lf 62125695672337) (lf 1035953265466703918) (lf 62125695672337) (lf 62125695672337)) (node (lf 61029271347279) (lf 139646433460336) (lf 61029271347279) (lf 61029271347279)) (node (lf 8523751535) (lf 828744798566613014) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403111059) (lf 3506559) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 927841587118587958) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232775721043) (lf 1022431474689376278) (lf 52232775721043) (lf 52232775721043)) (node (lf 8121147447) (lf 8560172059089269456956) (lf 8121147447) (lf 8121147447))) (node (node (lf 14832607387) (lf 100066162245686) (lf 14832607387) (lf 14832607387)) (node (lf 35738356211759) (lf 954868681635692608) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832804045) (lf 1022431475763118118) (lf 14832804045) (lf 14832804045)) (lf 3416479)) (node (node (lf 15436529831) (lf 837764092583591980) (lf 15436529831) (lf 15436529831)) (node (lf 14295867589) (lf 1144027563506466894) (lf 14295867589) (lf 14295867589)) (node (lf 61029942616103) (lf 1044959921408114758) (lf 61029942616103) (lf 61029942616103)) (lf 3244337))) (node (node (node (lf 9597722763) (lf 3514795) (lf 9597722763) (lf 9597722763)) (node (lf 12148170915) (lf 837768495059386420) (lf 12148170915) (lf 12148170915)) (node (lf 1712209) (lf 1022424876948422668) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 828759092217905184) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 116560313360530) (lf 1144030862041055239) (lf 116560313360530) (lf 116560313360530)) (node (lf 106115288719541) (lf 1144014369366868022) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415255) (lf 972862188551864346) (lf 135804250415255) (lf 135804250415255)) (lf 8121131097)) (node (node (lf 105014031999119) (lf 963875883977457728) (lf 105014031999119) (lf 105014031999119)) (node (lf 864796144299327646) (lf 1035933474928508992) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 17114587351) (lf 1022438073504071728) (lf 17114587351) (lf 17114587351)) (lf 3162383)) (node (node (lf 3959808043) (lf 864785693971841068) (lf 3959808043) (lf 3959808043)) (node (lf 1630405) (lf 1035944470850093140) (lf 1630405) (lf 1630405)) (node (lf 62129454243881) (lf 6493893502061884063756) (lf 62129454243881) (lf 62129454243881)) (lf 3359035))) (node (node (node (lf 13758734477) (lf 3342697) (lf 13758734477) (lf 13758734477)) (node (lf 93091568025196665124454420) (lf 954862085102796852) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698586323) (lf 1022425976594284558) (lf 14698586323) (lf 14698586323)) (node (lf 2023669) (lf 7674674287159932289060) (lf 2023669) (lf 2023669))) (node (node (lf 5972893719) (lf 94568604172332) (lf 5972893719) (lf 5972893719)) (node (lf 9224227824150620029098) (lf 954865383906115642) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564384981) (lf 124807857881120) (lf 14564384981) (lf 14564384981)) (lf 8389500989)) (node (node (lf 2885984291) (lf 113260301844558) (lf 2885984291) (lf 2885984291)) (node (lf 4362575905) (lf 8486466156383682871372) (lf 4362575905) (lf 4362575905)) (node (lf 14967087313) (lf 882808887701962812) (lf 14967087313) (lf 14967087313)) (lf 3162395)) (node (node (lf 90673421238059478307651596) (lf 1144008871808729132) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107521035) (lf 117656066588758) (lf 6107521035) (lf 6107521035)) (node (lf 909355) (lf 936826793187606542) (lf 909355) (lf 909355)) (lf 3293509)))) (node (node (node (node (lf 548883) (lf 3260753) (lf 548883) (lf 548883)) (node (lf 34637770711055) (lf 1144019866924613678) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939107644646129676) (lf 1144039658134306916) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194605) (lf 1044916484389994516) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288604689) (lf 3187075) (lf 3288604689) (lf 3288604689)) (node (lf 93696104730989123407855654) (lf 7084387493895012302902) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307530389) (lf 1022439171136667668) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389566517) (lf 7674737344151785357360) (lf 8389566517) (lf 8389566517))) (node (node (lf 12550627467) (lf 963869286907691060) (lf 12550627467) (lf 12550627467)) (node (lf 103916399665325) (lf 8043699256020504772672) (lf 103916399665325) (lf 103916399665325)) (node (lf 1810525) (lf 1022431475628900388) (lf 1810525) (lf 1810525)) (lf 8523751489)) (node (node (lf 1368103) (lf 125354929782884) (lf 1368103) (lf 1368103)) (node (lf 8338874188302428700867) (lf 9371900865823608832078) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 1022425980218163268) (lf 57731139018789) (lf 57731139018789)) (lf 3227943))) (node (node (node (lf 581639) (lf 3359067) (lf 581639) (lf 581639)) (node (lf 91882494649641645356941328) (lf 126452159529006) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 100949364644900102929465414) (lf 1022395190134030348) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449927759) (lf 6789194535126662774806) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161240211) (lf 10604216327) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 954863184882860086) (lf 1515577) (lf 1515577)) (node (lf 52232775720983) (lf 1044959918186889238) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 8191291220809935880252) (lf 7986798679) (lf 7986798679))) (node (node (lf 14832607373) (lf 864793393640243258) (lf 14832607373) (lf 14832607373)) (node (lf 69823216705583) (lf 963875880890449984) (lf 69823216705583) (lf 69823216705583)) (node (lf 1826911) (lf 828759095103651888) (lf 1826911) (lf 1826911)) (lf 3383707)) (node (node (lf 3825541159) (lf 6862999537914772619308) (lf 3825541159) (lf 3825541159)) (node (lf 1630279) (lf 8412697198885266473044) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 1022438075651555408) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424565))) (node (node (node (lf 13624270987) (lf 3457381) (lf 13624270987) (lf 13624270987)) (node (lf 12550824099) (lf 8412580087702768582708) (lf 12550824099) (lf 12550824099)) (node (lf 1513271052884082704) (lf 1022435872064864268) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 1007733) (lf 846777889042399264) (lf 1007733) (lf 1007733))) (node (node (lf 10256777027746147745798) (lf 139646433361925) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12886417590) (lf 7896071256936496496698) (lf 12886417590) (lf 12886417590)) (node (lf 9076798002144061571270) (lf 124805710135328) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 66527500640313)) (node (node (lf 855771350710796430) (lf 105563720450112) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1581121) (lf 105561170247744) (lf 1581121) (lf 1581121)) (node (lf 17114587295) (lf 846777891659677752) (lf 17114587295) (lf 17114587295)) (lf 3326223)) (node (node (lf 12550774955) (lf 918828890037256236) (lf 12550774955) (lf 12550774955)) (node (lf 1712325) (lf 1144030862041284692) (lf 1712325) (lf 1712325)) (node (lf 66528037642281) (lf 936825693675978764) (lf 66528037642281) (lf 66528037642281)) (lf 3506491))) (node (node (node (lf 43433863536651) (lf 3457387) (lf 43433863536651) (lf 43433863536651)) (node (lf 103916265447573) (lf 981883682867068980) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134467) (lf 1022399588717477908) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 6789194543922755797030) (lf 2007219) (lf 2007219))) (node (node (lf 3825475609) (lf 100066161770542) (lf 3825475609) (lf 3825475609)) (node (lf 9224227823600260169882) (lf 981886980865081402) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52233044189267) (lf 124809065988128) (lf 52233044189267) (lf 52233044189267)) (lf 8523800671)) (node (node (lf 12013838499) (lf 981901277603250260) (lf 12013838499) (lf 12013838499)) (node (lf 4362477601) (lf 981896877006602316) (lf 4362477601) (lf 4362477601)) (node (lf 14899970264) (lf 936852083230507068) (lf 14899970264) (lf 14899970264)) (lf 3178785)) (node (node (lf 103915728511141) (lf 1026919677798285358) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980235) (lf 1144031961553010774) (lf 13758980235) (lf 13758980235)) (node (lf 109412288176133264657432618) (lf 7674638246268285353998) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3227975)))) (node (node (node (node (lf 1597579) (lf 3424597) (lf 1597579) (lf 1597579)) (node (lf 1450033) (lf 113257214492718) (lf 1450033) (lf 1450033)) (node (lf 8117504253868195217548) (lf 126451891175526) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501005) (lf 6789194534027151147028) (lf 8389501005) (lf 8389501005))) (node (node (lf 1543675923) (lf 3441021) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 7896071254737473241142) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704738771093) (lf 1022407285433204758) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443547861) (lf 8560226095687728234544) (lf 16443547861) (lf 16443547861))) (node (node (lf 102815008776331) (lf 98966650716212) (lf 102815008776331) (lf 102815008776331)) (node (lf 12953559221) (lf 9371864829330008408128) (lf 12953559221) (lf 12953559221)) (node (lf 68725718556749) (lf 1022413883576811558) (lf 68725718556749) (lf 68725718556749)) (lf 8121098305)) (node (node (lf 88859811084653856798556166) (lf 126454441410662) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55531042021443) (lf 981897975981359182) (lf 55531042021443) (lf 55531042021443)) (node (lf 134705812644005) (lf 1022438074846249028) (lf 134705812644005) (lf 134705812644005)) (lf 3440941))) (node (node (node (lf 335889) (lf 3490139) (lf 335889) (lf 335889)) (node (lf 1573041) (lf 139646433361966) (lf 1573041) (lf 1573041)) (node (lf 122609573945487) (lf 124803965255692) (lf 122609573945487) (lf 122609573945487)) (node (lf 7449731119) (lf 7674674279463350894614) (lf 7449731119) (lf 7449731119))) (node (node (lf 46732801155093) (lf 139646432821255) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524816023607) (lf 981884782647132214) (lf 66524816023607) (lf 66524816023607)) (node (lf 103367511432038939215151174) (lf 1022413882771505178) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783959) (lf 8191327250706466537534) (lf 17114783959) (lf 17114783959))) (node (node (lf 120958896783500) (lf 981886983952089146) (lf 120958896783500) (lf 120958896783500)) (node (lf 140200686117051) (lf 981890279936835648) (lf 140200686117051) (lf 140200686117051)) (node (lf 69825364418639) (lf 855780692867924016) (lf 69825364418639) (lf 69825364418639)) (lf 3260681)) (node (node (lf 7046766629) (lf 9371756731943835041836) (lf 7046766629) (lf 7046766629)) (node (lf 12027736550504384708614) (lf 981901275321548884) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266394310) (lf 990910671921840216) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424567))) (node (node (node (lf 1155085) (lf 3424615) (lf 1155085) (lf 1155085)) (node (lf 29140480991253) (lf 9371810779537410097204) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 124804099473422) (lf 1728595) (lf 1728595)) (node (lf 1007735) (lf 1044938474622779424) (lf 1007735) (lf 1007735))) (node (node (lf 100066162565266) (lf 139646433460229) (lf 100066162565266) (lf 100066162565266)) (node (lf 33539064487963) (lf 9371810782835944980538) (lf 33539064487963) (lf 33539064487963)) (node (lf 9076798002144061472918) (lf 124806918242336) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1007707)) (node (node (lf 999903581552427150) (lf 954875281792467020) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362592313) (lf 1144019866925072448) (lf 4362592313) (lf 4362592313)) (node (lf 122610245034143) (lf 882806688678707256) (lf 122610245034143) (lf 122610245034143)) (lf 3293461)) (node (node (lf 1417261) (lf 9371900847131911159852) (lf 1417261) (lf 1417261)) (node (lf 1908945) (lf 981902374027870294) (lf 1908945) (lf 1908945)) (node (lf 15638257893) (lf 8560081960708442816524) (lf 15638257893) (lf 15638257893)) (lf 3547567))) (node (node (node (lf 113810124955787) (lf 3441009) (lf 113810124955787) (lf 113810124955787)) (node (lf 6936804533563976614036) (lf 1026919679140855860) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8043744303020015894674) (lf 1022413882368851988) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056419) (lf 8117414160427787976742) (lf 2056419) (lf 2056419))) (node (node (lf 50031738707987) (lf 116558836432942) (lf 50031738707987) (lf 50031738707987)) (node (lf 68723839311931) (lf 1026922977944174650) (lf 68723839311931) (lf 68723839311931)) (node (lf 52232909840411) (lf 124809468690464) (lf 52232909840411) (lf 52232909840411)) (lf 140204310257855)) (node (node (lf 55528894341157) (lf 116558836760660) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557171377) (lf 1026932873280389196) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859683) (lf 990895278759051324) (lf 1859683) (lf 1859683)) (lf 3293473)) (node (node (lf 130304007577741) (lf 1035927976698888238) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698504387) (lf 1035947769384976474) (lf 14698504387) (lf 14698504387)) (node (lf 1941675) (lf 7674692289463813898254) (lf 1941675) (lf 1941675)) (lf 3375437)))) (node (node (node (node (lf 106663500726410) (lf 3424599) (lf 106663500726410) (lf 106663500726410)) (node (lf 35737416605737) (lf 1144030862041055278) (lf 35737416605737) (lf 35737416605737)) (node (lf 8707854109071898083468) (lf 1144040757646000230) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676909) (lf 7674674278363839266836) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 864791192335286326) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406036) (lf 846759199962005526) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 8560136028093227171896) (lf 2023543) (lf 2023543))) (node (node (lf 12684845205) (lf 918834390145531958) (lf 12684845205) (lf 12684845205)) (node (lf 1564735) (lf 9371873836529263165504) (lf 1564735) (lf 1564735)) (node (lf 1810651) (lf 1022421580158320678) (lf 1810651) (lf 1810651)) (lf 3227907)) (node (node (lf 127005875298467) (lf 10604216440) (lf 127005875298467) (lf 127005875298467)) (node (lf 11953940565910645915652) (lf 113257751642190) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8707908163813707907236) (lf 1022435875957178438) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3440943))) (node (node (node (lf 1006739467) (lf 3162463) (lf 1006739467) (lf 1006739467)) (node (lf 3959857203) (lf 7084369478396991160372) (lf 3959857203) (lf 3959857203)) (node (lf 8781587041621250719886) (lf 846753702403866636) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 62129856913489) (lf 7674638252865355120666) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10182981059645284720644) (lf 1144016568389681159) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 94298575369917379513745432) (lf 9371972910223507357750) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 119311441748119) (lf 882790196004290586) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577650871) (lf 8191291225207982391364) (lf 16577650871) (lf 16577650871))) (node (node (lf 122606218076311) (lf 102265185599546) (lf 122606218076311) (lf 122606218076311)) (node (lf 105015911309471) (lf 1026926275673751616) (lf 105015911309471) (lf 105015911309471)) (node (lf 14967070927) (lf 1022425978875985968) (lf 14967070927) (lf 14967070927)) (lf 3195149)) (node (node (lf 1400875) (lf 837764097012875308) (lf 1400875) (lf 1400875)) (node (lf 118211393151171) (lf 1026937271595335764) (lf 118211393151171) (lf 118211393151171)) (node (lf 1908841) (lf 1022439175968505948) (lf 1908841) (lf 1908841)) (lf 3227961))) (node (node (node (lf 81000834017446539126980612) (lf 3178857) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538661720085) (lf 9371864822732938641460) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839151171) (lf 846754801915494414) (lf 5839151171) (lf 5839151171)) (node (lf 811091) (lf 7674593222366639472676) (lf 811091) (lf 811091))) (node (node (lf 963870386419851410) (lf 837764099294576684) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 94905178124558541550600218) (lf 927843785336537146) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426882073) (lf 124807320944672) (lf 66526426882073) (lf 66526426882073)) (lf 2056379)) (node (node (lf 158333969637392) (lf 112160790249548) (lf 158333969637392) (lf 158333969637392)) (node (lf 35738222010401) (lf 954875278705459276) (lf 35738222010401) (lf 35738222010401)) (node (lf 140202699579551) (lf 1022438074040942648) (lf 140202699579551) (lf 140202699579551)) (lf 3227927)) (node (node (lf 33538393350157) (lf 1026915281362780204) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302231115) (lf 1026938370838528086) (lf 5302231115) (lf 5302231115)) (node (lf 893003) (lf 8560226075896518934540) (lf 893003) (lf 893003)) (lf 3178821))) (node (node (node (lf 13825720463) (lf 3424627) (lf 13825720463) (lf 13825720463)) (node (lf 9002857884217955877012) (lf 1035926878395613236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972254741) (lf 1022421578950361108) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056518695862450) (lf 7674674293757002055728) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1270064576834265106) (lf 10604118062) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 35738221977645) (lf 1035930177198932026) (lf 35738221977645) (lf 35738221977645)) (node (lf 104576584816600607743361050) (lf 1022413883442593828) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1148555360443547838)) (node (node (lf 99517413499043) (lf 117658348388438) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115624304816) (lf 1035940072803582028) (lf 106115624304816) (lf 106115624304816)) (node (lf 811043) (lf 1044959920737026108) (lf 811043) (lf 811043)) (lf 3457315)) (node (node (lf 8707655931444491223180) (lf 1144014369366392878) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132458688581) (lf 119855089909850) (lf 51132458688581) (lf 51132458688581)) (node (lf 1859787) (lf 8191237152325639897102) (lf 1859787) (lf 1859787)) (lf 3359055))))) (node (node (node (node (node (lf 286731) (lf 3178833) (lf 286731) (lf 286731)) (node (lf 26941189316623) (lf 105560632983598) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132458639373) (lf 9371981942711529554020) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194661) (lf 6789077440436839301140) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214731789) (lf 3408249) (lf 2214731789) (lf 2214731789)) (node (lf 31339772698647) (lf 98964368982068) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974708232082422267924) (lf 972858890016981012) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121131061) (lf 8560136023695180660784) (lf 8121131061) (lf 8121131061))) (node (node (lf 14698143899) (lf 837768497341087796) (lf 14698143899) (lf 14698143899)) (node (lf 106115557187765) (lf 1144016568390189114) (lf 106115557187765) (lf 106115557187765)) (node (lf 9224371956933029609626) (lf 882795693562429476) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8523849793)) (node (node (lf 125355869642914) (lf 1035953269224816740) (lf 125355869642914) (lf 125355869642914)) (node (lf 13356277955) (lf 1144026463994839116) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 999903577525436478) (lf 1876069) (lf 1876069)) (lf 3309861))) (node (node (node (lf 122887) (lf 3227993) (lf 122887) (lf 122887)) (node (lf 62126769446929) (lf 125351842578478) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232238784527) (lf 139646433460344) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584211023) (lf 8560027923010472411158) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013723795) (lf 3539327) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 9371873831031705026614) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106587207) (lf 1022435872735952918) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800679) (lf 7674737350748855124028) (lf 8523800679) (lf 8523800679))) (node (node (lf 12684796045) (lf 100066162311222) (lf 12684796045) (lf 12684796045)) (node (lf 69823350956079) (lf 954868682172563520) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810645) (lf 1022435873809694758) (lf 1810645) (lf 1810645)) (lf 3482023)) (node (node (lf 126456052375714) (lf 94565516558380) (lf 126456052375714) (lf 126456052375714)) (node (lf 15369674949) (lf 1144027563506499662) (lf 15369674949) (lf 15369674949)) (node (lf 65427989127239) (lf 972891875365814352) (lf 65427989127239) (lf 65427989127239)) (lf 3260721))) (node (node (node (lf 10403029131) (lf 3375461) (lf 10403029131) (lf 10403029131)) (node (lf 12148170899) (lf 9371783757939645825076) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434573) (lf 1022425976460066828) (lf 62127843434573) (lf 62127843434573)) (node (lf 7583965233) (lf 846773490995822624) (lf 7583965233) (lf 7583965233))) (node (node (lf 1237015) (lf 125351842578439) (lf 1237015) (lf 1237015)) (node (lf 105565532897460) (lf 100063880609846) (lf 105565532897460) (lf 105565532897460)) (node (lf 118211661586583) (lf 1022439171539320858) (lf 118211661586583) (lf 118211661586583)) (lf 8121032793)) (node (node (lf 122606218043535) (lf 981890282486972480) (lf 122606218043535) (lf 122606218043535)) (node (lf 1144019871287689398) (lf 1035933475465379904) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 14967038111) (lf 999895880944042032) (lf 14967038111) (lf 14967038111)) (lf 3211535)) (node (node (lf 3959775267) (lf 864785694508711980) (lf 3959775267) (lf 3959775267)) (node (lf 1712327) (lf 9371981933915436531796) (lf 1712327) (lf 1712327)) (node (lf 66528037642341) (lf 7674485122781442850828) (lf 66528037642341) (lf 66528037642341)) (lf 3391803))) (node (node (node (lf 112161729912970) (lf 3359083) (lf 112161729912970) (lf 112161729912970)) (node (lf 101716973740181) (lf 954862085371232308) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295916739) (lf 1022431474152505358) (lf 14295916739) (lf 14295916739)) (node (lf 2056437) (lf 8560118002699601379364) (lf 2056437) (lf 2056437))) (node (node (lf 2214797333) (lf 94568604205100) (lf 2214797333) (lf 2214797333)) (node (lf 9224227824150620029082) (lf 9371900854828492554298) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777879) (lf 114355853721632) (lf 1777879) (lf 1777879)) (lf 8389369917)) (node (node (lf 3422855203) (lf 113260301877326) (lf 3422855203) (lf 3422855203)) (node (lf 35737953509409) (lf 963882477960216652) (lf 35737953509409) (lf 35737953509409)) (node (lf 14967054545) (lf 1022424880169648188) (lf 14967054545) (lf 14967054545)) (lf 3195163)) (node (node (lf 90673421238057828838834188) (lf 94566322470956) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893214411) (lf 1144031961552912470) (lf 13893214411) (lf 13893214411)) (node (lf 811083) (lf 7305658328797149446158) (lf 811083) (lf 811083)) (lf 3342661)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61027123585063) (lf 112158239719470) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912724033677) (lf 125352648048740) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501029) (lf 6493992585651732906004) (lf 8389501029) (lf 8389501029))) (node (node (lf 5436088337) (lf 3219847) (lf 5436088337) (lf 5436088337)) (node (lf 93696104730989123407855638) (lf 837769594302578742) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330785989) (lf 1044959918052671508) (lf 121510330785989) (lf 121510330785989)) (node (lf 7852564565) (lf 8560181059691454447664) (lf 7852564565) (lf 7852564565))) (node (node (lf 14698111115) (lf 1035926880945750068) (lf 14698111115) (lf 14698111115)) (node (lf 12685107381) (lf 918839884616663104) (lf 12685107381) (lf 12685107381)) (node (lf 51133398294605) (lf 1022438072698765348) (lf 51133398294605) (lf 51133398294605)) (lf 8389599345)) (node (node (lf 30239724216359) (lf 1144039660281905252) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 963883577471844430) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280644) (lf 1022431477776384068) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309863))) (node (node (node (lf 139271) (lf 3391835) (lf 139271) (lf 139271)) (node (lf 12886352044) (lf 1144040757645852718) (lf 12886352044) (lf 12886352044)) (node (lf 100949364644900102929465358) (lf 1022398488668962828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449927727) (lf 6936768487716607623190) (lf 7449927727) (lf 7449927727))) (node (node (lf 7748434236364146507923) (lf 837764092583575559) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558581) (lf 9371900852629469298742) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106488855) (lf 124804904779802) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 8560226102284798001212) (lf 7986798647) (lf 7986798647))) (node (node (lf 103364428988556) (lf 918836589168787514) (lf 103364428988556) (lf 103364428988556)) (node (lf 69823216672815) (lf 963875881427320896) (lf 69823216672815) (lf 69823216672815)) (node (lf 52232909938767) (lf 1022418282294476848) (lf 52232909938767) (lf 52232909938767)) (lf 3178761)) (node (node (lf 7046766631) (lf 7084360466799689891884) (lf 7046766631) (lf 7046766631)) (node (lf 56630687948871) (lf 8486484175180238897236) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798886) (lf 999913473130086480) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473717))) (node (node (node (lf 11476885643) (lf 3506533) (lf 11476885643) (lf 11476885643)) (node (lf 12550824083) (lf 864790092018352180) (lf 12550824083) (lf 12550824083)) (node (lf 14027448525) (lf 1022439170599796748) (lf 14027448525) (lf 14027448525)) (node (lf 958563) (lf 936849882931986464) (lf 958563) (lf 958563))) (node (node (lf 84023517546404981246148614) (lf 139646433361927) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12886417588) (lf 864793390553235514) (lf 12886417588) (lf 12886417588)) (node (lf 8191327264458147414166) (lf 96763667415072) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 113643491687329514818043960)) (node (node (lf 999886538786652302) (lf 105563720482880) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738356260897) (lf 105561438683200) (lf 35738356260897) (lf 35738356260897)) (node (lf 140202699612375) (lf 1022420481854636088) (lf 140202699612375) (lf 140202699612375)) (lf 3178773)) (node (node (lf 11611234443) (lf 9371864818334892130348) (lf 11611234443) (lf 11611234443)) (node (lf 1777861) (lf 116556555026516) (lf 1777861) (lf 1777861)) (node (lf 13282160193960349040680) (lf 7674584201973245181964) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3522875))) (node (node (node (lf 9961448974183116652550) (lf 3506539) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973625493) (lf 9371927873127721943092) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 124804502126612) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 8117360117232259432486) (lf 2023651) (lf 2023651))) (node (node (lf 5972959257) (lf 102265185058862) (lf 5972959257) (lf 5972959257)) (node (lf 1548349) (lf 981886981670387770) (lf 1548349) (lf 1548349)) (node (lf 52233044189211) (lf 120952923586592) (lf 52233044189211) (lf 52233044189211)) (lf 8523604031)) (node (node (lf 1351717) (lf 1035944473131794516) (lf 1351717) (lf 1351717)) (node (lf 106115691421881) (lf 9371927886321861476428) (lf 106115691421881) (lf 106115691421881)) (node (lf 14899970256) (lf 1022431477239513148) (lf 14899970256) (lf 14899970256)) (lf 3211553)) (node (node (lf 97318390243469) (lf 98963563118638) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198019) (lf 8486529214475047567450) (lf 13893198019) (lf 13893198019)) (node (lf 1958125) (lf 8117360104038119899150) (lf 1958125) (lf 1958125)) (lf 3260743)))) (node (node (node (node (lf 1335443) (lf 3473749) (lf 1335443) (lf 1335443)) (node (lf 35737416622125) (lf 113258019799086) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707800064226900869260) (lf 126452159610982) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389500973) (lf 6936768486617095995412) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812111379) (lf 3473789) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 8486367065097252634678) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470204565) (lf 1022408384944848918) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443547829) (lf 8560280138883256778800) (lf 16443547829) (lf 16443547829))) (node (node (lf 120409073901723) (lf 1144013272002838580) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953559213) (lf 927847083871420480) (lf 12953559213) (lf 12953559213)) (node (lf 1567320846287667276) (lf 1022418281623388198) (lf 1567320846287667276) (lf 1567320846287667276)) (lf 1729451534465302592)) (node (node (lf 88859811120682653817520134) (lf 10604183664) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55531042086981) (lf 981897976518230094) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474179749) (lf 1022439174357893188) (lf 128108474179749) (lf 128108474179749)) (lf 3457325))) (node (node (node (lf 335897) (lf 3539291) (lf 335897) (lf 335897)) (node (lf 12886352044) (lf 8322482222) (lf 12886352044) (lf 12886352044)) (node (lf 122609439662223) (lf 1022407284762116108) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114718439) (lf 8560117995003019984918) (lf 17114718439) (lf 17114718439))) (node (node (lf 10182836929063844724740) (lf 1144013269854748677) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35737953542185) (lf 8486529194683838267446) (lf 35737953542185) (lf 35737953542185)) (node (lf 103367511432038939215151126) (lf 846761398985261082) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783927) (lf 8560289153779092930622) (lf 17114783927) (lf 17114783927))) (node (node (lf 120958896734348) (lf 1026922980225876026) (lf 120958896734348) (lf 120958896734348)) (node (lf 106115691372703) (lf 981890280205271104) (lf 106115691372703) (lf 106115691372703)) (node (lf 1576312102422495310) (lf 1022421580829409328) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3293449)) (node (node (lf 3825606697) (lf 6863008545114027376684) (lf 3825606697) (lf 3825606697)) (node (lf 12027736550504854511622) (lf 8486529211176512684116) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9076870068535266394278) (lf 1022438076188426328) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473719))) (node (node (node (lf 42334217707533) (lf 3457383) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538930286629) (lf 7822338320538517733428) (lf 33538930286629) (lf 33538930286629)) (node (lf 5839167571) (lf 1022407284896333838) (lf 5839167571) (lf 5839167571)) (node (lf 974947) (lf 936857579513495584) (lf 974947) (lf 974947))) (node (node (lf 117658348609682) (lf 139646433460231) (lf 117658348609682) (lf 117658348609682)) (node (lf 33539064422427) (lf 918836586618650682) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076798001593970114710) (lf 103360737280032) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1007675)) (node (node (lf 1297071879269580816) (lf 981896879556739148) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 35738356162593) (lf 1144019866925105216) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202699612319) (lf 1022424879901212728) (lf 140202699612319) (lf 140202699612319)) (lf 3326229)) (node (node (lf 24741897609229) (lf 9371909854331165917228) (lf 24741897609229) (lf 24741897609229)) (node (lf 1908953) (lf 981902374564741206) (lf 1908953) (lf 1908953)) (node (lf 15638249700) (lf 7674692288364302270476) (lf 15638249700) (lf 15638249700)) (lf 3359043))) (node (node (node (lf 10604372106) (lf 3482023) (lf 10604372106) (lf 10604372106)) (node (lf 9002857885867424759972) (lf 1026919679409291316) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 1022418280415428628) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 8117423167627042734118) (lf 1859795) (lf 1859795))) (node (node (lf 50031738707979) (lf 117658348077102) (lf 50031738707979) (lf 50031738707979)) (node (lf 33539064504365) (lf 9371972912422530613306) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584825608357357961290) (lf 127550328954912) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 140203773386943)) (node (node (lf 88253503491431971867082756) (lf 1144030864188883028) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 869299194305118384) (lf 1026932873548824652) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 827491) (lf 1022438074309378108) (lf 827491) (lf 827491)) (lf 3326241)) (node (node (lf 103915460010125) (lf 100063074762798) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698504331) (lf 119854821408858) (lf 14698504331) (lf 14698504331)) (node (lf 1958115) (lf 8117423154432903200782) (lf 1958115) (lf 1958115)) (lf 3440973)))) (node (node (node (node (lf 106501) (lf 3473751) (lf 106501) (lf 106501)) (node (lf 62125695672361) (lf 117655261069358) (lf 62125695672361) (lf 62125695672361)) (node (lf 1695823) (lf 1144040757646032998) (lf 1695823) (lf 1695823)) (node (lf 15906480301) (lf 7674692292762348781588) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403094675) (lf 3408255) (lf 10403094675) (lf 10403094675)) (node (lf 135801968320663) (lf 9371810780636921724982) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 882787996981035030) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523817079) (lf 8560226100085774745656) (lf 8523817079) (lf 8523817079))) (node (node (lf 14832328853) (lf 963870386419318838) (lf 14832328853) (lf 14832328853)) (node (lf 35738356244535) (lf 7896161332227578953792) (lf 35738356244535) (lf 35738356244535)) (node (lf 121510733455565) (lf 882796793074057254) (lf 121510733455565) (lf 121510733455565)) (lf 3260675)) (node (node (lf 12215181474) (lf 139648580960376) (lf 12215181474) (lf 12215181474)) (node (lf 11953940565911115702276) (lf 113258020077646) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 9003056068993060733092) (lf 990900776317190214) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457327))) (node (node (node (lf 1812045835) (lf 3244383) (lf 1812045835) (lf 1812045835)) (node (lf 3959873587) (lf 819754096549871668) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092566125297806) (lf 1022420478901846028) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584210993) (lf 8560081968405024210970) (lf 7584210993) (lf 7584210993))) (node (node (lf 12147925139) (lf 1144026463994478597) (lf 12147925139) (lf 12147925139)) (node (lf 94300641405253634983526424) (lf 9371981917422762115126) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 122610110881991) (lf 1022424877887946778) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147497) (lf 8560280150977884684358) (lf 8121147497) (lf 8121147497))) (node (node (lf 105014032031887) (lf 1144016570537721914) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200551866551) (lf 1026926276210622528) (lf 140200551866551) (lf 140200551866551)) (node (lf 17114587355) (lf 1022431476434206768) (lf 17114587355) (lf 17114587355)) (lf 3244301)) (node (node (lf 3154485291) (lf 9371783753541599313964) (lf 3154485291) (lf 3154485291)) (node (lf 127007486173379) (lf 9371972926716181774420) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454243941) (lf 1044959922884509788) (lf 62129454243941) (lf 62129454243941)) (lf 3277113))) (node (node (node (lf 9887797121270329483268) (lf 3211625) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 93091568025198314593337380) (lf 9371873829932193398836) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107586627) (lf 1022420479036063758) (lf 6107586627) (lf 6107586627)) (node (lf 811059) (lf 6789194542823244169252) (lf 811059) (lf 811059))) (node (node (lf 1677910037) (lf 864785697058848812) (lf 1677910037) (lf 1677910037)) (node (lf 94905178115550791936065562) (lf 927843786141843514) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1549287205854937112) (lf 107758783856672) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 8389566557)) (node (node (lf 1297071879269580816) (lf 1144026466142371916) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 4362575929) (lf 954875279242330188) (lf 4362575929) (lf 4362575929)) (node (lf 140202699514015) (lf 1044959920468590648) (lf 140202699514015) (lf 140202699514015)) (lf 3277079)) (node (node (lf 33538124849165) (lf 9371981911925203976236) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107537483) (lf 1035945570093285462) (lf 6107537483) (lf 6107537483)) (node (lf 892971) (lf 7305586271203111387150) (lf 892971) (lf 892971)) (lf 3195205))) (node (node (node (lf 1140973581) (lf 3473779) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424645268) (lf 9371981916323250487348) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 51132995510293) (lf 882786897469407252) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 8560118009296671146032) (lf 2007157) (lf 2007157))) (node (node (lf 1270064576834265098) (lf 10604183598) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 68723839311925) (lf 102262635364410) (lf 68723839311925) (lf 68723839311925)) (node (lf 104576584825607806998102042) (lf 1022418281489170468) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1148555359906676926)) (node (node (lf 125905692565667) (lf 1144031963700510806) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115624272048) (lf 112158240014412) (lf 106115624272048) (lf 106115624272048)) (node (lf 1876195) (lf 1022424880303865918) (lf 1876195) (lf 1876195)) (lf 3178789)) (node (node (lf 8707709976289488486540) (lf 864793387331960878) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132458688525) (lf 1144034160576233562) (lf 51132458688525) (lf 51132458688525)) (node (lf 1859755) (lf 8560226076996030562318) (lf 1859755) (lf 1859755)) (lf 3408207))))) (node (node (node (node (node (lf 548875) (lf 3211601) (lf 548875) (lf 548875)) (node (lf 34637904994319) (lf 105561169854510) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939109294114947140) (lf 125352379547748) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389533805) (lf 828743699054985236) (lf 8389533805) (lf 8389533805))) (node (node (lf 3288473613) (lf 3424633) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 1144013269855305780) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726246480931749908) (lf 1022435872601735188) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566565) (lf 8117423173124600873008) (lf 8389566565) (lf 8389566565))) (node (node (lf 12550627475) (lf 927840489888661556) (lf 12550627475) (lf 12550627475)) (node (lf 106115557187757) (lf 1144016568390221882) (lf 106115557187757) (lf 106115557187757)) (node (lf 9224362949183415074970) (lf 1022424878559035428) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 8523817073)) (node (node (lf 125356406513826) (lf 125354929684580) (lf 125356406513826) (lf 125356406513826)) (node (lf 14161600707) (lf 1144026463994871884) (lf 14161600707) (lf 14161600707)) (node (lf 59930430971973) (lf 1044959920871243838) (lf 59930430971973) (lf 59930430971973)) (lf 3162407))) (node (node (node (lf 188423) (lf 3277145) (lf 188423) (lf 188423)) (node (lf 91880723694654925561987088) (lf 1144039658134208558) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 43435743043599) (lf 138001326563388) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584210991) (lf 7305658333195195957270) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161207443) (lf 3309953) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 8043735279319965663286) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232775721031) (lf 1022438071759241238) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800663) (lf 8117459208518689669180) (lf 8523800663) (lf 8523800663))) (node (node (lf 14832279693) (lf 100066162343990) (lf 14832279693) (lf 14832279693)) (node (lf 34638576148527) (lf 954868682440998976) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810637) (lf 1022439172344627238) (lf 1810637) (lf 1810637)) (lf 3514795)) (node (node (lf 2751782949) (lf 94566321864748) (lf 2751782949) (lf 2751782949)) (node (lf 125908377247941) (lf 8043744303011894837332) (lf 125908377247941) (lf 125908377247941)) (node (lf 65427989127207) (lf 1022435876628267088) (lf 65427989127207) (lf 65427989127207)) (lf 3309873))) (node (node (node (lf 10403045515) (lf 3391845) (lf 10403045515) (lf 10403045515)) (node (lf 12550856883) (lf 7527136372163099492404) (lf 12550856883) (lf 12550856883)) (node (lf 1513254010252525584) (lf 1022431474018287628) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 111225344864161882050265136) (lf 936845484885409824) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 47832446984211) (lf 8322416645) (lf 47832446984211) (lf 47832446984211)) (node (lf 105565532897460) (lf 1144014369366933558) (lf 105565532897460) (lf 105565532897460)) (node (lf 122609976533143) (lf 1044959918455324698) (lf 122609976533143) (lf 122609976533143)) (lf 8121032761)) (node (node (lf 122608365592727) (lf 1035933478015516736) (lf 122608365592727) (lf 122608365592727)) (node (lf 1144019871287689374) (lf 1035933475733815360) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 17114587343) (lf 1022439173015715888) (lf 17114587343) (lf 17114587343)) (lf 3244303)) (node (node (lf 3959775243) (lf 864785694777147436) (lf 3959775243) (lf 3959775243)) (node (lf 1777863) (lf 116556286525524) (lf 1777863) (lf 1777863)) (node (lf 62129454227497) (lf 7231790286609372577804) (lf 62129454227497) (lf 62129454227497)) (lf 3440955))) (node (node (node (lf 1171471) (lf 3391851) (lf 1171471) (lf 1171471)) (node (lf 99517816152213) (lf 9371900851529957670964) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 1022435872199081998) (lf 14295916691) (lf 14295916691)) (node (lf 2007267) (lf 7674692301558441803812) (lf 2007267) (lf 2007267))) (node (node (lf 3825410069) (lf 1144008873956327468) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150619963546) (lf 963872582355566650) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777877) (lf 124808529051680) (lf 1777877) (lf 1777877)) (lf 114852565098911132447113276)) (node (node (lf 87650737709102135901454371) (lf 1144027565653999694) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4362543153) (lf 8412697194487219961932) (lf 4362543153) (lf 4362543153)) (node (lf 14832836817) (lf 891816086956720188) (lf 14832836817) (lf 14832836817)) (lf 3244315)) (node (node (lf 97318390292645) (lf 1144008871808794668) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980291) (lf 117656066654294) (lf 13758980291) (lf 13758980291)) (node (lf 811051) (lf 8117315068041846112270) (lf 811051) (lf 811051)) (lf 3162439)))) (node (node (node (node (lf 1204363) (lf 3375445) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122169894) (lf 112158508154926) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323533) (lf 1144039658134372452) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693645) (lf 7231862348601457147924) (lf 7315693645) (lf 7315693645))) (node (node (lf 5436219409) (lf 3375485) (lf 5436219409) (lf 5436219409)) (node (lf 93696104730988573316399126) (lf 837769594571014198) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 117112149942421) (lf 1022401787874983958) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852564533) (lf 8117504237917893689392) (lf 7852564533) (lf 7852564533))) (node (node (lf 14698373275) (lf 98966650617908) (lf 14698373275) (lf 14698373275)) (node (lf 12685107373) (lf 918839885153534016) (lf 12685107373) (lf 12685107373)) (node (lf 68725718605909) (lf 1022439172210409508) (lf 68725718605909) (lf 68725718605909)) (lf 8389599297)) (node (node (lf 56628540203047) (lf 126454441312358) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734412128323) (lf 963883578008715342) (lf 46734412128323) (lf 46734412128323)) (node (lf 107598678076773038304280612) (lf 972885278296047684) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326247))) (node (node (node (lf 335879) (lf 3440987) (lf 335879) (lf 335879)) (node (lf 1450156) (lf 8053981230) (lf 1450156) (lf 1450156)) (node (lf 100949364644899552838074382) (lf 1022399588180606988) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735119) (lf 7674638250666331865110) (lf 8523735119) (lf 8523735119))) (node (node (lf 1220629) (lf 1144008871808172037) (lf 1220629) (lf 1220629)) (node (lf 31339772813353) (lf 963870384137617462) (lf 31339772813353) (lf 31339772813353)) (node (lf 65427317907527) (lf 1022407285701640218) (lf 65427317907527) (lf 65427317907527)) (node (lf 7986667575) (lf 8560262131081817030716) (lf 7986667575) (lf 7986667575))) (node (node (lf 120956615032972) (lf 927843788423544890) (lf 120956615032972) (lf 120956615032972)) (node (lf 106115691405495) (lf 963875881695756352) (lf 106115691405495) (lf 106115691405495)) (node (lf 69825364451415) (lf 846773493613166640) (lf 69825364451415) (lf 69825364451415)) (lf 3211529)) (node (node (lf 3288670245) (lf 7527082324569524437036) (lf 3288670245) (lf 3288670245)) (node (lf 12027664488512300269574) (lf 981901274516242516) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 108203214782563297027211302) (lf 1022439175163199568) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3522869))) (node (node (node (lf 13624369291) (lf 3539301) (lf 13624369291) (lf 13624369291)) (node (lf 1482805) (lf 864790092555223092) (lf 1482805) (lf 1482805)) (node (lf 1712335) (lf 1044959917515800588) (lf 1712335) (lf 1712335)) (node (lf 958547) (lf 1044936275599491104) (lf 958547) (lf 958547))) (node (node (lf 100615985488019) (lf 139646433427461) (lf 100615985488019) (lf 100615985488019)) (node (lf 1531963) (lf 864793391090106426) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 124806381305888) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1024123)) (node (node (lf 999903581552459926) (lf 1144019869072605248) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738356228145) (lf 1144019866925006912) (lf 35738356228145) (lf 35738356228145)) (node (lf 122610245099679) (lf 855785090914435128) (lf 122610245099679) (lf 122610245099679)) (lf 3195157)) (node (node (lf 12550758563) (lf 9371873825534146887724) (lf 12550758563) (lf 12550758563)) (node (lf 1908933) (lf 1144030862041350228) (lf 1908933) (lf 1908933)) (node (lf 13282196222757368004648) (lf 7231916387398939181068) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3195197))) (node (node (node (lf 9961593089371192508422) (lf 3539307) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 134702591025301) (lf 8486529193584326639668) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698569923) (lf 1022407285298987028) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 8560081975002093977638) (lf 2023635) (lf 2023635))) (node (node (lf 5973155865) (lf 105563719991342) (lf 5973155865) (lf 5973155865)) (node (lf 35738222026805) (lf 8486529196882861523002) (lf 35738222026805) (lf 35738222026805)) (node (lf 51133398212635) (lf 124809334456352) (lf 51133398212635) (lf 51133398212635)) (lf 115457101795695841518534718)) (node (node (lf 55528894275619) (lf 116558836662356) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691421873) (lf 8486529206778466173004) (lf 106115691421873) (lf 106115691421873)) (node (lf 14899937488) (lf 972880880249536572) (lf 14899937488) (lf 14899937488)) (lf 3244321)) (node (node (lf 130304007577765) (lf 1144013269854748718) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698537163) (lf 1035947768579670106) (lf 14698537163) (lf 14698537163)) (node (lf 1941731) (lf 8560081961807954444302) (lf 1941731) (lf 1941731)) (lf 3293511)))) (node (node (node (node (lf 1597587) (lf 3490133) (lf 1597587) (lf 1597587)) (node (lf 62125695688749) (lf 1144027563506122798) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854109071898132620) (lf 1144040757645934694) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315497005) (lf 7674638249566820237332) (lf 7315497005) (lf 7315497005))) (node (node (lf 5570207763) (lf 3506557) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669463) (lf 864791191529979958) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002018649834406084) (lf 792716004433461270) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443416757) (lf 7674692312553558081592) (lf 16443416757) (lf 16443416757))) (node (node (lf 8043618172539877081226) (lf 837769596852715574) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685058221) (lf 927847084408291392) (lf 12685058221) (lf 12685058221)) (node (lf 14832853205) (lf 846767996055027750) (lf 14832853205) (lf 14832853205)) (lf 3162371)) (node (node (lf 88859811120685952419553286) (lf 10604216432) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 11953868503918561476612) (lf 981897976786665550) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9003074085041039229124) (lf 1044942872669610052) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3522861))) (node (node (node (lf 9740061028098951397380) (lf 3178845) (lf 9740061028098951397380) (lf 9740061028098951397380)) (node (lf 1466419) (lf 139646433427502) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297862) (lf 1022408384273760268) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911055) (lf 7674692293861860409366) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182981044251920580612) (lf 1144013269854748679) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35737953542169) (lf 1026920778115612726) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511405016791359471638) (lf 1022420479841370138) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577781975) (lf 7674737355146901635140) (lf 16577781975) (lf 16577781975))) (node (node (lf 87421577519247) (lf 102265185501242) (lf 87421577519247) (lf 87421577519247)) (node (lf 140200686117047) (lf 9371927879724791709760) (lf 140200686117047) (lf 140200686117047)) (node (lf 1576329145188270158) (lf 882802290632196144) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 3326217)) (node (node (lf 7046832169) (lf 9371765739143089799212) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821735768159698950) (lf 1026937270790029396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076843046387410583718) (lf 1022439175700070488) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3522871))) (node (node (node (lf 9887652990688889487364) (lf 3506535) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538930286613) (lf 918833288083767348) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107603027) (lf 1022408384407977998) (lf 6107603027) (lf 6107603027)) (node (lf 974931) (lf 999913472794427424) (lf 974931) (lf 974931))) (node (node (lf 117659959222418) (lf 94568603566124) (lf 117659959222418) (lf 117659959222418)) (node (lf 94905178124558541550665770) (lf 918836586887086138) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777753) (lf 124807186710560) (lf 1777753) (lf 1777753)) (lf 2089211)) (node (node (lf 158331889188880) (lf 112160790151244) (lf 158331889188880) (lf 158331889188880)) (node (lf 4362592305) (lf 927853680941187148) (lf 4362592305) (lf 4362592305)) (node (lf 140202699579599) (lf 1022431476971077688) (lf 140202699579599) (lf 140202699579599)) (lf 3162391)) (node (node (lf 33538393350181) (lf 1026915280557473836) (lf 33538393350181) (lf 33538393350181)) (node (lf 1044953874766020804) (lf 981902374833176662) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 893027) (lf 7674728317161321299980) (lf 893027) (lf 893027)) (lf 3424579))) (node (node (node (lf 113260302033034) (lf 3359091) (lf 113260302033034) (lf 113260302033034)) (node (lf 9002857885867424759956) (lf 9371972909123995729972) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51133264076869) (lf 846758100450377748) (lf 51133264076869) (lf 51133264076869)) (node (lf 1859763) (lf 8560226090190170095654) (lf 1859763) (lf 1859763))) (node (node (lf 1270046982567772170) (lf 119857371365422) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 68723570860085) (lf 1035930176393625658) (lf 68723570860085) (lf 68723570860085)) (node (lf 104576584825608357357961242) (lf 127558583386144) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1148555360443678942)) (node (node (lf 88255274378863047984037892) (lf 117658348290134) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 869299194305118384) (lf 1035940071998275660) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 843875) (lf 999902478013808700) (lf 843875) (lf 843875)) (lf 3359011)) (node (node (lf 6936768500368374268044) (lf 100063611633710) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8043708269824413548682) (lf 119855089844314) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958091) (lf 7305793436785970806798) (lf 1958091) (lf 1958091)) (lf 3457357)))) (node (node (node (node (lf 172037) (lf 3490135) (lf 172037) (lf 172037)) (node (lf 35737416605713) (lf 117656066375726) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232238784583) (lf 8322482288) (lf 52232238784583) (lf 52232238784583)) (node (lf 1957999) (lf 8560136008302017871892) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 3441023) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 918834387863830582) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834291348) (lf 1022424877619511318) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121147495) (lf 8117540271112959230008) (lf 8121147495) (lf 8121147495))) (node (node (lf 12684845197) (lf 981884784928833590) (lf 12684845197) (lf 12684845197)) (node (lf 35738356244527) (lf 8043735284817523802176) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832853205) (lf 1022424878693253158) (lf 14832853205) (lf 14832853205)) (lf 3293443)) (node (node (lf 15436406946) (lf 139648580960380) (lf 15436406946) (lf 15436406946)) (node (lf 125907840311491) (lf 1144027563506401358) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074083391570215076) (lf 1022438074980466758) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522863))) (node (node (node (lf 2885787659) (lf 3318163) (lf 2885787659) (lf 2885787659)) (node (lf 12282405043) (lf 9371765743541136310324) (lf 12282405043) (lf 12282405043)) (node (lf 8781650092566125265038) (lf 1022421578413490188) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584161873) (lf 8560181047596826542106) (lf 7584161873) (lf 7584161873))) (node (node (lf 14295408787) (lf 1144026463994478599) (lf 14295408787) (lf 14295408787)) (node (lf 94300641436780481776779288) (lf 100063612108854) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 122610110881943) (lf 1022425977399590938) (lf 122610110881943) (lf 122610110881943)) (node (lf 66528440295513) (lf 8560280156475442823248) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 122606218076303) (lf 927847086958428224) (lf 122606218076303) (lf 122606218076303)) (node (lf 140200551866527) (lf 1026926276479057984) (lf 140200551866527) (lf 140200551866527)) (node (lf 14967070879) (lf 1022435874480783408) (lf 14967070879) (lf 14967070879)) (lf 3260685)) (node (node (lf 3020251171) (lf 7527136367765052981292) (lf 3020251171) (lf 3020251171)) (node (lf 127008023109831) (lf 1035944470044786772) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500755045) (lf 1044959923018727518) (lf 66527500755045) (lf 66527500755045)) (lf 3309881))) (node (node (node (lf 11610988683) (lf 3228009) (lf 11610988683) (lf 11610988683)) (node (lf 93091568025198314593337364) (lf 8043735278220454035508) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107586579) (lf 882783598934523918) (lf 6107586579) (lf 6107586579)) (node (lf 679987) (lf 6936768495413189017636) (lf 679987) (lf 679987))) (node (node (lf 2214797335) (lf 981879287370694700) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124557991190806554) (lf 9371873833230728282170) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1549304248486510616) (lf 124807723647008) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 8389566525)) (node (node (lf 1297071879269580816) (lf 954876381304094798) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 35738221944865) (lf 954875279510765644) (lf 35738221944865) (lf 35738221944865)) (node (lf 9371950412022486253726) (lf 855787289937690684) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3293463)) (node (node (lf 90673421238059478307651620) (lf 94566053969964) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107553867) (lf 1035945570361720918) (lf 6107553867) (lf 6107553867)) (node (lf 909411) (lf 8559982882616152113166) (lf 909411) (lf 909411)) (lf 3227973))) (node (node (node (lf 2214731791) (lf 3506547) (lf 2214731791) (lf 2214731791)) (node (lf 1499191) (lf 98964100481076) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 1022424877485293588) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389599349) (lf 7231970450385677025328) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671579283) (lf 10604216366) (lf 10671579283) (lf 10671579283)) (node (lf 68723839311917) (lf 102262903799866) (lf 68723839311917) (lf 68723839311917)) (node (lf 122610245066907) (lf 846766896543399972) (lf 122610245066907) (lf 122610245066907)) (lf 9408965512754617893054)) (node (node (lf 125906229436579) (lf 119857371545690) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115490054320) (lf 112158508449868) (lf 106115490054320) (lf 106115490054320)) (node (lf 1892579) (lf 1022425979815510078) (lf 1892579) (lf 1892579)) (lf 3195173)) (node (node (lf 8707709974640019669132) (lf 102262634922030) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132727140421) (lf 1144034160576266330) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056363) (lf 8560262105793049591822) (lf 2056363) (lf 2056363)) (lf 3440975))))))
set_option maxRecDepth 524288 in
private def p27019 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b5c76145058db21412281c6d90a050bae36d82ea8a131b6428445018db21402283c6d90a0d0e2e2c0838a8b7315fc2dc45998afa16622cec57d0b3916de2bf85b68b6b15fc2da45b38afe16ca171c6db05c50b9636d82e485cf1b6c17342e98db60ba22cdc57d0b35167e2be859e9f7b1b3c7de4ec58db23b127a6c6d91e993f1e36b8fc68e2f1c5c0064fc78a8e1bda025c41d0891012603a80490096180a73bc6410c8a39da4d3cfc7134e282410b89c6934f086411089a69f8f2d34518821513c13f16235846d00353f0e2fe8fc29f1703a47c54fc38bf601447994e4b9f86392c1b38e449f870da41b58e789d8f04d40988ea7808a0192739cea70b5239ca401c6d10c5e10b43778ec710053f064b2853312f53efe308817303bd3ef636986d117fd133e2a284ce9f770054051819f05513c3e2bb862d0d5a063c2d647c381ce3c3a395c72b0f853ee6797820e9f6f1a1c30685750d9e21143d4888f0b22098c23e86e69f6b1eb43cac8750f293ece1ef8eca9f6315840974faf8ec603da76ac1c31da9200643a88009f5b08ec12e4fab8daa070c19382d69f530974425c84b10ea1eb27d3c1c105e23c827d2c84911121e4a7ccc2151f313e8e11c82ad05153e863ce87c89f3f149424c4ef59dea19827cec1a71a513e1e7c380369f3700dc7c3805c9f3306f4107485390a622243ff4f9790ea212a037c02500dd3e5631485aa8e63220c39880368eeb20340ab87d10ee920ce2248833006d3e4e18982769ecb00dc7b281749f23212444488928eaf222c3ab49b990aa20c243cc89110f219824d6cf8f13720bdc4d64f8f85f20c045204f7b82ae3dec3ad4f8d8116057a7c5c02308f6138405b8efd90461d3e446874e8e771cec77e822a936726cc17b89bc9f1300dc02b8f879eda1cba7c2c09301953c26784873a86433e14195832114113e1651c831f16a93e0e1968a009ed30c9c51c4a8f951e3da456447b391121eca7c0c68f10f7222443d8660904b220c4124f7f8ed61d0e44587429efb20947bdc8830edd2e467bd8b9117ad3dee2978533172d3de6295856e9eef21543e44f75806e1cc44418f738ede055a7b8c32715913c9e35584b31e4e16aa7b7c50d170d201e4038f6d911a1cea7b5c3291ed30cac4fc4f67864e289a7b2c77f0e5d20ce398888310111e06441878089ef1a9c297845909ee20cc42187cb11460b6c2f186ee972314c45c84f6383820be416d4f6185b63d6427e4f5f8552127e05180d489331264334849e9e9f1b6428285030bee3d3a7aec1031da30c3c7684f5b849a092c1f34f598f9a1f4c41a4f578dae1ac431a86f88f3f1e7c5274f439e861be240dc8891035219e31284450bd6219c2154f558fa61f327a9c7b510ab21d442a4ecd8a963b32791c5eb1e461f227a8ceef111d3d3e33786fe9e431b5418e8f208ff7226c3fd4f298aee3ca27a6c5fb0cea141a7a5c3ad0b553d261f284109d8b0fa4231851d0a0d11c636d847105d23b14125824d07e51d8e44587629e8f1dc4399c733006d11c636d8601039e074423847bb91061eea233c30908cd219e43388910ff91efe41f87be9e8b116425a472b8e561e427a1c67105c521ae43585ea87d71b6c33c824b049a0fac2844f418db6146c08785050a06180433c82ea88cf040c233482b913620aa79fc0a301b5119e36d824706760b92232c46508ce006a269c6db067e1bea266c4d30cde133279ec3f107da006a2d7c5770b5d3cee35986f69e7315fc2c1819e90cb1cac43285ea9e6f17ac107886711221e62393c72710653cd603181fe905b224441643f387ea0fae1f9801a87cf0fac1f3801a9ddb3bb44164f338b02160c00d47f790ea1fda3e2c1110e4b044c00d472388ae143427a42a38d76034415144278aee1f143e487230e4a1e64428886b042216bc21385ea8f3f1c4453f47298e521e7a798c35905153cbe3cd8f2d9112214a795c1c3041d3b3e76785ea9e530eb42d74f2790aa21d440e4f138dde3c4c1074f258bd620c4791c87510d53c8611e82d69e3f070c11e82de9e3b11542594f1b8b7a29fa78cc4f5081220ac44d87f29e2f20ac44d888e8f3b21d43ce4f158da2070c19582110dde3c4e3ce887511413c4604d80c29e1f0afc01b87bd0e6721c439945b18b62067a13ec169030d09ce139866b04f93c360728095016a0564785c74f1e1322343b640fd88d2140a07dc0fd000603ea050c08502a9027e050809f0cf53c1e12082e29e0b08fc1514f0382d206140c1869504ed3c060b481849dff1b6c0e586029dfb22343d04e598c82191472c423586e607c411a477f911a1dfa3f3c88b0fcd3bee2a5856a9df33bdc373888f0e561f0c43b82d70bce198277bc5d70bba198416b8ef590f622243e34eeb86623baa779c4630a2e3b7e36c853b1dbd3bc63fc85eb0e4e21b2777c89b0f853bb6391889c88df11bc2844eeb8db6072c18382e69da715d434786111da5133e06884ce9dd3090413d4ee79056115c1ca872b101e11fa2cbc57d0b2d3b9636c83e90a0d3b8e06081309dc30e7c00d4edf87de140276ec1811db715f41d3859e9db3227476bc8910f893b5611d82d69da705cc2c84ed183960b9a767c89110cd3b3636b83390df93b2e36984570a1e13d2764c0c104ed3b1e39388a29d8b141c33c82e888e3141c237c46f08e2006a761c6b50dfd) (q (ReplayFast.packedGroup 6 0x26b60f681849357323412d8d1090ef26b443b82f305fa26aa845c1cb05cd422631b819b0b71421e3828b30a10b1d3c3ac50838c621bba81dc68920754206123832f05c941fe199830920f541f6123833d20e241ca83dc2e505ce19c42fc86f8a0b3183c82c50798e7e1d4283bc3dd0815016e044844b100e016a146c239051941d60e5830f05c541ce35a833d0df141c62fc82ea911718c4445506f848e0cbc171506d8c6e1adc1df85b2a0d705cc347858ea0d308e443d50678bd20b7a832c30906f1196632c86eea0c70bdc43a5061865e0b0c1828378a0bf2c043808afca0230c1c808505d8d3e21ea764c2c3047e1a5c1898ec880bb021402e505b82e60972823c33d048e1ad482386f8a0b30e542c85057830209ea82ac30d2055406e060901a885f0f7c319842ea0a70c2480fc6fb0dfa19c480f5051838628ca804c44d07ca18dc804504f8c32413634a8596a097179427a502f8d161854817504986361bea823c5f905d6048c17150458d5a1a8c609504386660c1437e85f91e0d41063188a2ea07f1adc2dc503d8d521a8c610503b8c261b9a81cc4d9096940de3098f16a06b06042cc50338d5a40c60c78f0f1ea73d4c145502f86021b9a816c5770d5a21ea815c24105c93bde3198ef6a0530744173502787be0f745ab4edd8d263b72812c67f0d122f1a7a3cf4702a9408e30081fc8f5f1ebc33050218cc619ac37c901f8bf20b8a80ec6970182126a80dc69704ed40661de801aa02f090413b4fe9861e3fa27f7c4551fdd40560c0861b0b3d4036199900ca027115423f501183960b8a290c3e90a42141a807c2410cf540360e59006a017072c7834f8587d23e12804c3bf086d401e1828f06a00b1ac431a86f6a00718740318416a0031a4443d4fff8fa620227fecf970b193fee1d584b28a3b0fa430c83a70a3a15942084471821e11c27fcc10f061211c27fbc39508fe101c7fac7f710293fce31a86b11fe30f1c1ea85b29fdf13642594fed809210ea793c3951e4d3fae02380749fd3072c1744fe7861a0ba27f2c52509353f8e22c84d91d963f86259881b105d3f7e78b84f89e33183c78c4f278a1a3c9c3914fdd913a20b43914f179e2e1b9a7edc5270ae11476231851d074e125a7ecc6930b2d3f5e02380769fab11341f284369fa7147423185009fa308ec16f4fcf8b1a3f3623f8fc7902e21327ddc6190d260e9c2cb4f4b87be3d2c7654f9b8c723cea7cac4590a223e3e1ee84f49f0b14642804f638c723f1a7b0c5f70ded3d2e418880108593d0e22b8f3587be13d2793c47f102620ba78fc7271d951e9e05180d284571cbc3d3822a88db1334265846d01a53c661ca858c9e2b18343734f1383860b7a77cc6390ded1ffe3ff881b09653bde0de8862887317dc21c4ed59d9e2142453c5610ded226e38b87208e470f7439144278c66109a448c01d1f35223636a8f6090cf0f6c433488b8da23c4a444c6d31e31221e3678ef8849309247dd48838aee3c9a27bc6d509ed11be36c846e8bb3176477b48818d563d2a43fc6d71e8521f63188f14899f1aec267487785fe3e3a43ac6d51da921c60138f8490df15dc7ca486b8daa3d8a42fc61d1e69211e1938f1e8e471b4c39142db8daa0b6a2c6c5750b1902d600f80b48b5715dc2d54177804205da0bcc02102f105d601081748733008c1cc439780460e5a1cdc0230735016e00e805a80af007402b4059803a016202ec01d00b9033601380cc8197009c06540c9804e032205cc01f017101b6012806c80e3009403841938052064a0cac029032906460148190833300a40cc40bb803e02ea1cec0230739065e0148196816f007c05b43b180560ec21d9c02b07650ebe01583ae876f00ac1db43b580560ed22d6c5770b59204644888109087224442347d791361f5a3bbc89b0eed1cd644d87348e3b21c438e47e190e21f823c1c8710f051cfe438873e8f4b21c43d2474990e21d22405c87110151fb643887ec8e37220c38d47eb9106217a3efc8830fbd1e2e441878a8eb7220c3ad47d391061faa3dbc7d30f6d1ebe3e987ae8f2f1f4c3cb477990861de240fc843103d205e42188168ff3210c3fc486390ea21aa0b3c87502cd0e0e44483828e6f222439b48499112221a3d5c8890f55204e44488129083222442447d18fa221023f2c7d10fc921863e8886290531f44414480d8fa220323f8c7d10fe120fe41f88608f4f20fc3d3478d907e1e323c2c83f0f0921b641f88a68e33223438c47dd911a1f723e7c88d0f9d1d9644687648e2f222c38b483b911620ea3c3c88b0f0d1986440866090d321fc33047d990fa19823ebc8770cc117ae43785ea8fab21b42f5477b90d217aa1c1c7d707051de63ec83828eef1f541c141678ef6059a39bc77902cd1cd63bb8166806f1cdc01b472f8e6a00da396c72f006d1c863968036801b1c84006471d8e3a003238fc71f00191c6e38d800c8e331c640064fcb872a183c346840b00a607fc0b685908f9b1f343e98fc9914a1bba16bc6d505ad0b7e36a82de85b31b5416c42dd8daa0b72373c6cf0dcd1bbe36886ee89f31b4c27c44fd8da613f227ac6d309e913ee36984fa8b1f15d42c745918aea1642768c6db1da13d7636d8f5c9e771b5c79d40fd8db203f2783c6db1e0d1bee36b86fa8df31b5c37c46fd8dae1bf237bc6d70ded1bfe36b86fe9d87) (ReplayFast.packedGroup 6 0x13430151178486006a807c61307ba1444203439788ee0ffc88b83968db71b6c80745e38bd2178c4008855085618fc2d54eff9fd23bfc8ebc10b020e3cca809c513202547561ed8406a20308fc88046538cea19b41e284ca80e301fc3b7874702ba0c9403845eb8caa194c2f551d38aee188443251d1848e0cbc8084f0585863c128e7c1731cbd47361d685bf1105472e2aa86fa81571ccc41384de815302ac05451c98076472276dc6191db5472603e8058a30f01048c351c7803a023406f91c6a27b44f402c512b828a44aa8e3c0271ee947163b88156a38700f48dc42018ed6055a0fbc1f70be608028e0c7610765445e88b84dca37f0ecc8bf839aa227444c0ab51bd8ed6057a8ddc1832236061a8dcc089080201628dbc03d00b13dee06f8f7b019546d628f84630a0d46ce35a86f8a36300ec8d7c07d00dd46b605280d4a3570e0425883aea353026c0a180d4a34f118c28151a58c721bf28d1c70f129146865fa870f1661467e0158730a33b107c223518f8276463a85fcf6d217d466e0058003080a432402c5199804e3d1a8cbc87910a216ba8cac0c304ca09bc33d51938c6e16d28c8c0e5216d463e25f849ea31b007c0af876d0ede1d3c3988001016d462e212806ea313082c0365187884201ba868c01f21a146161c085a90761460e09e8feaa303103c851517f8fba1fa27cdc2ef063e21d22abc5571f353dbe7b78bfea2fb02548bdc47d21a945e609d849ea2ef12b40655175812a096405a4f7d82ae3df426e45938b2609f28b9c4bf01a91cbe01485a90e5e1e340ca517181be02647bd80c89dfb02dc77e84dca2df069c0b08178a16b037404990b4a2db022c7a3516b82ae3c2c05b516980461cca8b3c58f108621421aac355069a34c28b2c0471e6545562fe916498eb455467e8d4d04b631d2632c07f18c9459689781fea2c7190c673516198da03a4675515f8fce0ec25dac5c11769454e06e809301912ce62e08b38978315fc8a98bc1072a2df45bcc5bd16f1454e2e285bf16ee0e545df4a718afa15fc5378a730b8229c27ced1531f3a34428aec25b2119456e07680e5190d45663a880b6a2af010c03a4f1b810a2f7601e805697b715f42bf8be117ba2f6a53dcf1b14f545568aa8c7904aa31ba8aac25704b234028a9c1b3035a33e27b2c1611ec94546042808d188d42fe3a790bea29f09b4897514d8052009462b514b808601e28a4d1491a9206a46945149836e06b468951478eba032a8a2c0951f15450e43187c905b945062768ca6978315f42bf8bc717732ee42de8bc0949716f45a24a479492292c1ca8a46a27f021401e8057227b3c240ab513b9dde1ea289cc58b19bd44de06f80caa26b00ac0138ca0a26744cc36286c71ab144ce6ae86c91b7144c62f484faa25f15f42c181869f9f183c1ca8fcea25b337c23d8ceaa25710cc85551299eda015a893cd11191a09646ae51259b6219146a45123a246334c1b38ccea2470da41b58d2ca24336846db84ad1951447e04e810d808a3cca084c10d0212006a761c6390aba3b0a81ac6952069447613e91112237186c2cb51198982035a88bc7e1104d445626284c90cf5444e3b6874f016944460b48182a21f092c0e782e2a21b06742dc439f8c320e7c2cf50e18d024382884c11507d64422885c3e90a321412884c11508de0baa1f5c67907d511be30081cf03a211ba883c45909f943b61ca90eca06f3e5428890368f5f05cc3d748818aee2202882c63f08550fd619986f887d714241fa83ea8d6f0efc35b84caa15b07240e690ac9db71a4c76d51038d2a0604880c31104e943fe29c80fca1fb14e47c24227810e089c02b8f6d0f4143ee122809f04f543e611081de9f5b0ae47d650f7848e0b8a87ac543200943ce43187d8a1e3151c80247afa14e08e43d750ef9f2e20c2876c58d080e43ae3fc884ca1d314f437b504984721f5a325c6510c9a192c32787d510c61c9c3e484f505ae14ac82450e7900210aa872c23f0cf5438e0e082d69e9311347a44edd8c3a3b72870c5c50b19437e12280bd04ed40d630d9034a1bb3c3c0c788590f6e0a3a86dc0d50682035a0c8c20b0321029605380a50cf5106e1d787f10e95104e20d85f108251dd60468775088d436612581cf05d1435e05a82bb0f7e1d4a86ac381016e43141cb41938b52064a869c75701914346859872ca19f0d8c0af50cd84da030a3b0c7f10ec110fe1c08396887310e421f50cb8c6a1bfa864c3970fca1d027e9c3e91fa5431e2f685f7082d43163f2875497bb16f45ee50c38efe05da153c6b50df50a7e1538671053d03360748093095a0332860c8550fb102a6054867a82d705ac0c350bf816a000c02b50bd84fe065285dc297052219ea85cc7810e7a015a85bc095016d42d6438875921671d3c05b50b1832a1e1c3be476780761d9a857cf6d0e89421605a9085019542b6122801a8ecf01bc85687448eb7026407c80cb0eb61d9a856cf6d00b142ae0218076a15319dc33682a4a14f08e4156825c948729444e382f515a126c652182f11361429617d82ef1375428e0218064a007149c8014ef59dea21d2850c23d110d427e04c80c8a13b020403f8e46a13701040375099811a020c6f04e0f803e008c0108e0ea12f09fc165509588f202da849c7850e5d424614980d8a11f0a4c16547d18fa21d82846c16102e9))) (q (q (ReplayFast.packedGroup 6 0x3b5c9438ecea57311a42a68508858f093c1634f378aee18b40c78f36a56f14c47a144858daa3b5c24252b59dda3cd2959c61121e54ac60a9814f255f011c03c52ad81fe02b2955d14b02994aa60268116a54f1acc2a686fa8aa3154477c51cb8d6a0d048e552a58ab61bea77fc8490d99217e2a68f3a890b4a1c43c43e7873212120bdc3170482072c77f885f02f60f9a824c6a320914a8e31a85b29de33bc48ea525388ae494a950c10305c9415619f9054a53f0cfc7ae4f2788ae3c9a94ec4570929491622a9244a537115481c529987d2400a94bc5770c560f7c431529582a23c44851812ca0bb15dc82e434982060d2282ac10320a92db6289850f16d94a4e2fd867aa4ef08f43449276a217045488552918a4e0c5c8ff528f815e04ba946c6370b654a2e34486cf2513115492552878bce197416b527788aa49da39cc7170e714a16062818b05514a0e254887aa50314b47d952178a1e485a7f3c2411fcd49fe0318230a4d70e54935527d8a5a3d0a93dc3db10c549e631988628f031e0439e8bdca4ef1abc44351d9a3b205e2861d0c30ed9428635190a0a4eb07245be523f88ae48fa403c3dd0811111e40384468b5b18842e0869f0b5949ce1868470a4e3186c2cd50ff8a36043c87f4f7f80de3dfc0ab477581be1dd289ec03d010a44f2937c0950169444e04a80e5222520ee00f8023090d201629b883b1009492e2bb924a8a770fbc29d8504a4db11148ea4fc79f8e1642935c48720ee02bc029812ca4d30e54346857507ba14343048f970fee218c78c863b080d43ae8759076a4cf11fc40b8868a4cb041429f8502a4c715dc31588629e073c0c13952618c56219283bc50d20ed442e29f910aa4bf1514068814e873f070417781df1f6a0e7a92ec6b90b6d496e2f482dca1c30e5487052598a7e04148855257a3da488a92ad0a3025d494e9219222a4a316d4927c3c90b71493626c8be2a4971aac43d4f2f841e3cbc2d64f5b81e23d6a7a7c1051e9d431e2938063218d492629391fe8e3f1e1438f523588ae189c0e186d50c12488c91a86550cba490a923c6350d6216d2922c4d90905490e36a882f106a21ec7aa85e705bd488e2869222a483017c099523f87be13ea91ac50d07ba48d2863c451218d3d3e29e851b1e9d48369068116a0731a8481c523da02a0f3c81a523b8c1218145ba4417889a0f9420b4017802e045a91cc0a9022d48de49d82f111c9415e34a9056a43f143490f50698d4641a224ac577092948d67929222a46713645f552318c2e218a917cc1f043228d2916c52700c604d2805c30b201528f651e8a85055a2b1251ec2b3147911be23783eb05d1166634a8598a457307c60485bf182948a62e28c18a44f15dc3568495831e125290fc68d072a487c911c457244548962ce8c109f973e5c3fb8fcaa4470f7427d4ee18a1a3b82910c7d71089487e8778590a43717b42fb84109dc31a3430285c508ae0e541ee858d21de13ea2ccc6190b2e3b842cc5213a436484c4f142b985722a1c1568ac6a39f0bec8e7521d9e4a13ea7f6c5bd183918062fc85fd0c023fb290dc221042a28ca90cc5c11809013e0278045082d0ae615c82b3147d485e22b84fa87130e24239521597fa2e8c2968be8a42708644d452118a5a2f92907d207079e060c2cc520d802611ca905c6d308ae21e251ec2b91479167e2cc83cf0b3d482608a853f08de0fac1754ee182fe3b82903c1830b3d48160e1823d031e1ed6145820f0f3a1ed2901c7010e062f1a900c09b01a947fe03181328b1f1834343858e9eb703140a6438780320e1c7ad51fd84823fa27dcc18f1f7247928fdc1c30c5a450e36a9142a3f30bbc30290f90e56438a8fbc2fb042a47d60de8fbe9dfb41cc2fc8efc9ea7063c7a985bf1e1d43e60b981c121f147ce22683e5200511c628d8470a1fb11a487e4fdf87ba14447ef51f18da218c40e1832b10c61f2441882df0cbe13ea8b3c6050b7a459c8f251ef8f2e22628f2c5bd1e1d438e11d82f521c50dde1558376976b17145da51978aee465a8c6c0e52319466606f91988e5f06b4397516b81ca45aa86bc0e721ad3f8e3508fe290cf1824433488987ba22220e4c3170391404e34490129ef702647bd50dd8d5a437228ec5230a393c9e3468f269e1b007c7864fad847a3eb27adc6351eb544061619100a2eb039c8ba51878106461a8c5c083231545de0719176a2bb069c8ae515581ca02da3b3c07d0ecd064e0d681928eef15e43bb47378af61cda0b3c57b02cd1cd62bd87348ef315e43bc43838af20e0a88bc43323c942360d3908ca1c31814870509d8bde4552440c62b1101422635c9088a133020c84e4871811e4262437c0dd10e11a96352886e908f1b544234ec386823b0a865c6b12195405634a9014a1ef05a40ce4fad83820ca416b4f5b8d62443277ec33d21ed0916122911687cf0f9c7ad810705d10e7e3428fac839b03a477e41c98d2a060442f839f039a072400d8245017a09ea27cc53109f147b67ac82dca20708fc1619102a3d72b0457f83271461130e26180d6a3d343640ce449590f21ec4145448f891e125433d51e7826e3faa8f2c14500f541360c1904d0309478e219813f1fad47861b882ca8b2b16540c35095812a03a484a51df837203bc39851dd894e137a784cf0902bd476e1b5815ea3b31e143b9404d809e) (ReplayFast.packedGroup 6 0x4c44387870d16622d0c94e8a04a6231a0c351823d0daa4c443898b3514122d1c22b932ca69b09849a3934b8e1e4d263868b4ea68f09849a2cb5526871c4c6114f858a7a3e129a0c54b03dd2f7e17a89e8943f1a8c11e86d517be287c9968be2868719bc1a186faa67f14ac99ec44d0ad94cee59b850f16a94ce629e930c9ff71ac480292a30a563fea99bc32711f53bc61ed8ef0a66b0c9c4f75333a54a260a998c6a3047a1b545fb8bf3265a2882952c6b306724a92997c997132623fc996c5c125f94cae2039329888615ba993c44519c93eae11e8faaa5e30984351823d0daa21ec3ec83bf0f8e27a492492f114714c9654181c913c54c8e1ef862508ae1b5443d87d9077e20bc4f492ff247d4c865a085c5169d42160499084a63f070c16b5311847a1b545fb8457132e152c80284959462125460a52ff81e2492281cced7105a40e2970c6932235469e28f91a6a5a31494771527b8ba61662833c693074a127224dc4e7093540e683384fc8b2b05a42ca4f5b8c2649ea401c5750c1e0f9a28ec51d1fa50f9e36a86310386218a1dfc6d50382182c43143b78a9215b2130c7010e0e265c13085270e021c1c1df83290d4608f492c8bf7076e2f241f3852b0a9215145ce931117c60f7c44e8459105a3b5c27e92d101e249244f043e7a4b22fdc29393150ad615b45f184d70886113422c852f173a4c441ef8803113e2274033881b105a3d147ad84fc876f1c1c380826124b22fdc46488c70a4e0fe41df83290d461a0c22b83b70a5615242a28b9d17c64c441ef84d9113e2274409881b25fe20b481c85750af215ec27e80c701e203d400681310fca02bc1f343b78e0e1c04130925917ee115c46488c70a4e1c2419486a30ada11345ce93130a620f7c44f889d25fe20b42bc857b19e24bac27e42618e021c1c4cb87070e021c241df83290d4608f41db81d325c21494130871f8a9207ba130c5250e021c1c5bf83bf26122fdc1ee88c9118e0ca4351823d0daa2e749898531113e22743d587b3105a4c742a28be308b213f407880f501e604c405780c115020ac4342906904c20a2c2ba85790af6069c38f8176a63b14940f752e18d460ca4383870126122fdc5bf8bc908ae143495a8b9d146218c47ee852f17c6152422784e50add3f767ee86eea5af04c4979856b015e4b5a1dbd30917ee2dfc36a89e1076e2f2429292d11eaa22949898b9d0a924c545f192e11d8e1a140608a80a5a3070487182df150203c477143b78c2e07041ee88c9118e1b54341845724a6143496880f501e6305495a8b9d0a9228c431890f30af215ec38b87190ed61fa40ac8cf10a5e0edc5f152b5a62614c495a531b81824ae298cc4e70ae14c562929314a62f0e3424e52ff8d4608f436a868325fe115c43d501d89e21bba7e0c5251f810efe1df87010e0e1c241898b4c9f831184271901c8bc33d5445287cb0e4e116429786ef0bc213f21dfc7010e0e1c241df82ed06521a8c11e86d5169a2a043428fc11de62fdc18a852513c23eb49708be309c615042b552e19eaa22943e384590a5e4b8443d4fc18e021c243838b4d05da0ca43518b9d0c5e0c544f08fad1eaa229498986ef1f822fda98ac4e30ad53f06292852b0ad6469c27181051f810efe38083bf26171c1c5e453018b82220281fc53f234d353e1b78d4e877f1c241df87011ffb1c1c5a645df8fb21b147fe43bf86264c2c17683150d061c0419486a3047a1b549808457090a1c1c3d8889d1502278415890e305161f1c989818b10f641745ce85df182a1bbc31b852f17c60efc81f53138c5e14c4377530b8e024c2a988c70717c62e74987c62f0a661bba986c51b03dd4c2628d9308a5ff1c0497f930b8a364c14984c53f03dd4c1e3838a80a60b1c1c4cb41ef8ad60f442b641e783ce07bc30141e38e56078a981c5390a3613942b553018e0e2fda97fc7070e022fda97ec57721823c3a933c575072a499a07ec51b01f94bee1d5842aa013150480452f980c2040409952f78c6e10da962c51b020a14fc962428d85620a327b0cf6110bd4bb6341857525d933860e18f50876f0edc1df8ce0a5eb1b5417a861721e615e42bd815b19a94bce2bc857b02b633b27a8c2d71ea21b9a978c0f1108d4bbe3d5825ca48b1a0c922520b905a115c27d85e524150eee1dd838aa5db488487052eb81e603d40ad52e9831e1f1c3d9828aa5cf15e42bd8ce902b71c740ad504b9126223c43d882b2095056e3b8815982b200c40ad52e58d46063c78786c705154b8e4238f771e1d353e1b98d4ea5c3177c3775131a2620b7a918c3db24614b7e0c785ac85ab0b5443152dd8aaa442296dc63925b3157437e52d790d2135c40b8482a5ab181410b906b1f4b3e947df528d8d724a32969c17320d6212c131513b847607040b982dd2276098a151c33505454b4636885770c5243ca967ceef10894b3611f82c305414b2e1848efca4f30f7c93c52c98dce176c90b52c78e3a1dc2962c1330a9e4b0e8a58150a4c315dc93052a186124a82960c313257f0b0c1bc52bda21e067a840c30921014aee3028862a57304c409a8045022d47ee2bb91fa9e03199c2be8f0104e903f608280fc8aa7154c42f81051ec14a9e03f81569ec317dc95c47d1822a03f229ac7d10a69154e1a192a68a9f0fbc2a9850481fb153c07e45038a0614143378f60a50f)) (q (ReplayFast.packedGroup 6 0x115c341854b1d9a0ce495290050c72287c2b985990a1a19842bb8a2b17320c9c2968d848b330fa434186a3047a1b54507932d16f515ce1f48b7f182a14342bb8660890b115c1f4868304c21a8c11e86d511aa234c611899f170e14341ee86090b320ac4242852b0a8a15243918beb174a20c441784d9088a18944008813109221ec444842d248a1b342bc857b007601f405980b10b96226a242c5990562098416f8c2307d22e1c30483dd11a623541a584570d061a8c11e86d50bae2fac26c857313d2070417a925701ea03cc51c83270c4e43cc24292f48ae70b7c13085d717d613642cc82b118460fa45c3860907ba143446988d50696115c34186a3047a1b5413f831514720c9c0e192350c4e03d4079857321e615e42bd87170ed6056466c8cd119d247842b383d51cb233322ebc59905620b7c1a584a104c2308c1f48b870c120f7446988d508ae1a0c351823d0daa09fc51c81c30c4e43cc193857b0af2494c07a80f30e2e1c6c3b5883d02b233c466c8cd10a6e47842228ccd19ca19041e98cf48b33098454482611ed20b7c1f4826118461b5411e84570d462e1c9768c11247a27a40e083dd0d06494c07a80f3184627a45c3860911a623541a58a390c4e085c87985790af61c5c3b58159045e33322b9c4570daa03c407a80f325ad0b7e9a393530a96401416f449588ae143c82586e70bae176c43d882f1d950fa61f4870d0b3215cc0a0823d092a25fc29e90fd200a25dc4c788fb25160c9c3e39062892b0fa4386859902820bdc34184570a1e4cdc85043e987d216642b98495130625ec29e84551a9d0fa6536845709d216642b986d702820ac434186a3047a1b54167827f142a25ec26c89971a9e151c4b283df0c4a0fa447f857f0c6a3d5c19381c323fe239417a860b042e43cc2428d4b23c234ba8ffc527062a018c30e922d026602749544eff8aee43ca6a7c5990ae634ce341900507d129b62cc935294131ac49514599a64a15ce50485990e1a15ca504c5990e1a098492c8bf90b321c340a082f70d06098422b850f21420c9c51945998b322824130925917fd28269a386d502821a8c22b82b10d06098411e93110a8a15245f58ba509b20f7c6998625141229b450482610a922e9431281410562093c341827f25e20b246a54a0984c2050423a8a089a6709846114d2b862a27a2536c31513d2070430590f31ed212162428d4f110a1b343208d2b06da34ca504c527049e0bb417a89e923fe21a691680ff0185179e1938900892b43f44c14343905e20d443d8f550bce0b7216fc45709d21254504414182820b7c1a1870d121d0d0e16f814112250b7e0a082df0a1609841a1850f24b24d04536434385be142c9a0935102830b7c0a0850b0686143c386857303de14f44bf457384c226621a1c2df02820d0c28586830d46166450a934d03de136429585470a7a260c22a8313047a1b54167896507be15cc43d88690fb220bc40f84fd096603c41d681331326018c03088e524f607044c588ff0c2249e22b9c6d70aea15dc2b9898b1326186431a86b11dfe018402681329dff1a5491c927a942b1a0c87e85432666401422b83e98d4608f436a932e8687142c167827f26a61c3c28783e9068625121f4d3530e1e09844a7434387d214f41a185008b3309844cf414185be142c1308a150282143c386925926822fe20a0c50b2682098492c8bff08ae0c4c97c86830d46308c988852b0a8a15249a68ba509b20f7c31292f10aea15dc6088c1d24f603c40a080ff09fa0de42cc882f055616ec77f527b8262468e05e927a942b0b7c50a870f0a1e1c3492c8b30942b496450a854b200a28243898bf708ae125618e849494131a0c3518b4d168e170450444958d061a8c11e86d505661c4c24a4a15a4b20b7c130934326750b7e2938a1526820b7c38691a3121d0b7e16f8a15a3460984544870d1505198622a86830d4608f436a866110f61f643db882f10aa49f45cc8a15064e4b928d1d29d0a4e4c8c9aa91a306264d040f785470a7a1c344bf870d0a4e115434186a3047a1b544b09281105e204c43d92451ae602bc17c922d11c1468e992870d23454d5699182df8a4e4a749aa834b268207bc2a3853d1306115434186a3047a1b544b2927d105e20d4409924b10f63d5492289930bce33b47ab8f0d06360b7a9abcb350e262fda9aad32526a7265c389894ca64b149c9a05323a53a4c94991870d04c22fe492c8998a64b4a74991934b0e1a1a0c13086a3047a0c4c29384550daa26649888549173e4a04417887b0aea35cc60582f926494d2e130934aa64709849918bff24b2267a991c4d90d060984351823d133e4d4c5aa83130a4e115461193110a922e9493e9323105e15d46d98813182211fc34a8619071a0f542cb535384c24d0a9a8c26115114a761308527253a4d343868be5268225da9a6c52704c22fac9a0897a965f2cbc3898be2a53b1a0c87e929d269a1acc2a192a50dee1bec18d934f0e1a4d4422b897ea6a3428417c90c711c14d3e2a19005254a1a0c351823d0daa4ccc22b932ea69b4c449a6870d04c215144cc53118a4e4c429a6c52704c2267c2a2931188a215b294ed0fd0d061a8c11e86d5269a1acc2a186fb200a0c6c94e82b30d8e28243868b3116864c445024a09847a1b5459a8a09168e4c4622b92fca53b1a0c351823d0daa) (ReplayFast.packedGroup 6 0x272e4318ef70386238c80689388ff70cdc96045998b321d6e1f0899a8b33166434b83e112e116663ad8f210ff6144c2cc8b6a8ff73c843318f6313961d6c490860d141a2e545b58625088a0f6c1ca91d50fea1fcc42087fb143e16ec2de8bf1200a282429592fa941b166479049cb8eb63c842cc8bf48eb73c841f089950a1e115c490860d0cc6272c4ac83950eb61c8c078852b0d9e19f433187111df21bec802894b12c60cdc4c8907f24da249449c87f5047a40b24e5c60d0d9e15d441887271f2e1fdc388926516b22c3c31283df141a1f540de81c31396403456a4b599ec62d62790c3e113391ebe28d8ede8eb7488c4188f970fee49921f0c7af07c230845a98711184901ce067807287c31ebc2a589210aea1a5c33e86632032415437d90050dee41ac18d861f1e422c945a58b51140e2c5c5678b451532181436781c30b7a08f435691e5031e40c497e90dd10a2109c22b845501c23b3c42383e10eb53c867908ba10e222e6a790cf210e2228d49178b0318322b140e18fb89e43307c5178afd18262afc367860d05e6070c822818f084e3c8280cc55d1df11ebe33187af167e30923d7c663167e1eba21ec45724d501ce31b819b087a10dc03990188f5f1a5c5e78c2113162ff449087af112a3e5c3fb9265170a431c582927b860a0cc41bd9277a01608ba932c395143e18fc80750c793162ff461087af111e20ac44a8697179e143c4908575218e2e8c1ef8625247e0efc078929113cd431e2a4844d0a4e15b23d7c697179e143c490860d0d9e15d433e866b0dce29b458282f913ce28dc31381c30f5e2e148f99291174603c493c8831247d1ebe28784570c1a1b3c2ba839524d20f7440a883110ca121c23f8ecb0fe614ac3d74bb7876212da4c5c6691999248634a892113162edc6078703180d2ede4c586951242198c6038711167a262459fc339167d248649086970d2a262c3868bb687df0fbc2845021866a3c1255bc61d156d3b3687b92509577114494c4935866a4b02490c98b0d2a248449a870f0e022d0255bd0c702f526361828663065e4af49664935956e248434a866b126a29b44c64ab78d2a262c4908ab70e024b0455d4ab79242262c34a870115760cd44c649218d2a198c8108ab71d9a1be4199833712412ade2fc902124ca1bd4803898b0d2a4b0455b52658d2a198c810898b20861bec19b8ab78e1a2ada810d02113161a543868b3aa4a70c1417250218e1e262a2ccc6690cc614f42cc90e895e30ccc1829020926b1c044c54921926a031c4904ab795e2031c55b5245860a474478142a385860a8a91dc7071811415619f8b3f8a961bea55cc54b20d5262e34a8c0d0d2e2eec59f8c11131641542a58af320d62ae259fc695181a1a5c5dd923b248a2cfc198833524a52ae60638ab8a4a72ae40638af2a48b1a544c5523b8d2a303434b8bbb0cd62cfc9608ab9018e2bcc536898a967f1c2459f4bbf838628d255dcabb018e2bd250bc6250c4e285a5dccbb7178e16fc5df4bb5976a2ee21bac31306e948e62e085bd181947fe1ec8ef683ab075420551e18e4643bc5bd50d1878e10da026c04d247142b62a09200874f0e9c7fac45108252bee7fa847e95ef2bdc57d50a1818248b257cc4630a2e140257bcaf70e1a2be2835c341054d41662318ccca04f16ec50f4fa989c611842674f65834e3d927c3c03b00d93dde08a903e9e1f287c1ca90ea8f5f135c23d932a85f70bec3d74ed59daa3c3a5a4c18f16913da6087853a9e7740bc180817325de224a1a4d07506923fa2791c4590a5a3cd278cc38d015e1272780cf871e35369629690369b0b4d245aa4d4f999a2ffa122c317018240541229057074242b2699c09321a127264e4817314a533d617b82f314a533c633b8f0099a30cfc96e451d8d261472666c51b24c92f5e353930e96f71a3482c4a6d86624a8250fc68d1e312856303923a941f184483548ab8a8a4c52122c61b062e030480a818103fe415c1d0805f048922a62dd85bf0b66305a44dc61120d605cc7d4485f9f563ddc96f4849847a4ba47d5466183863c8c7d544858a863cea234d02d0ef5031e2429339018d0fa62899276818f121423480c70e1a0fa4341823d0bae19844ab861311f60c9c0e18f5105ee0be4470846907d2031c38684850cc2255c2eb897f018e1c34351823d0daa115c16f890f247a261a330c27f0bbf3b3419c92a50a9618e42a645d78a1e144c5b4455383863cda2a6d2b101ae003c051807902a11216063870d04c212145fc93091331121606382610e1a0fa45c085130d061a8c11e86d508ae0b7c6058a33064e428417b82f9150648f44f1446988d2031c386870f07d21a0c351823d04fe2c3430984851656115499c823d0daa2cc44a483dd0a9640145a18a050aee18b427ac1c321e5121636a82cf0aa61acc2ab854316621bdc8138a05200a115c30f81c31dfe2d0a234d34b018f121499c80c7090a13d42348bd708aa260c3418ecd0c6a4cc2234d33308d2153442f85998a3615ce2fb850089eb031c9ab9339090b09840638bff2612267a16fc6830aea499c1ca860f0bbd031e24282df0696115c27483e90d061a8c11e86d50ae6256c4cb88a9115614341ee8609269e25ec26c8d330a56151c27a8965106220bc22286251002206c43d8889085a3d1401d80c725e615842b18da48ae7)))) (q (q (ReplayFast.packedGroup 6 0x19f4387867d028217241a083370d2a01ca34bc0291ec91a5638689488cfb05042e48341066e18de9a980728b9317240a080730cc61bec2a1854b0e1a25da2e4c1410cc61bec2a1854b12f5148629080730e1e172429080730d2e1c3459145c98cc6050459f852100e61a5c2dbc70d12dd148634b814100e6198c3d78b3f164e1c4c5e443e595e2050634b875b02822f44039870d179505ee06382f9136d0506039817b0e1a05043ad8998860b15d4445417b8eb6267c0a0c75b00e6093c0bd83050e1a1c3c5c08b4f24f62c040a0893515850c163ad8073268a49ec58380c7126a2b2216fc22f06f505ee3ad80730cd605ec16f8305268a0a8c56480c714da2c1a182c0730eb605ec16f866b0e1a1c3c5a782a31586031c5368b0085bf2fac3868be482f705ec4908a1f109a205c1ca875b00e619f433484d908aa404c7e7850d1a9d05ee3ad807312421a5c127867d0cd2171456a817b17022f2c16f8bf9199a1d6c03989210b8a266216fc39508ae144430686cf0b921af436282df08fe205440788131f2e1fdc415889316f6403c83b92230dce059404481dd0f0205d20bdc52112422b5403985bf0b8a16ec3ad86950d2e19ac3318bcb17f2305c28783e5173e16dc5f286370b6a05ec91f80f113321c3c99082a315860c145b5417b80e624842e2875b0a422fe41f28b9f0c6e0f7c56a860d0d9e15d44188a330b323bdc58089e30c3a05ea31bcad50d2e01cc49085c50eb62f2c34a85f90e1e4c8431b8ac3018e2c045f890068c6f1d6c03989210b8a16dc5f2866b054626622dbc3df15aa1a5c03989210b8a1d6c5e5850f08ae16fc60b860d0d9e16ec2ba86950cfa19a433184d9250214b4418882f0a723f8c40982ed0e1e0eac23f93210b6e16cc1c685f707162efc51990610b322c021f2c0730eb616ec49085c515aa1a5c5e5852117f216fc60b850f08ae183434a867d0cd6198c22683e520da18dc5f288a90b6a13641d583bd0e1e4c8475a88930dce0bb477288191022120c0578bbf0586400c7814ee580e61a8434b875b1796136422b8663096e03144cc9021177f2b0c0638bbf23d22c0275ac0730eb624842e285bf182e1a5c5e5866311520eac5f286a110363fbc2958ff10add2fc61988998860b0c148f44bbf818e2c044cc833102260444887801a96d7031c580452180e624842e2875b0cd21484082899896b32c1c0638ac895ab2484039875b0b8a308a55dc3371ead2a2e195832d15152836380894c93ff1c2459a475b80e61c043ad41df83ca021c0ef475b80e61c243ad49cb95ba0984551475b8eb6272a4fbcac104c22bfa3adc0730eb61c1c3358a6d06262bfc130898d1581272e7fe807290d70cac435498d866a4afa3adc0730eb64c124c5c7231e4e20c43628f97143d222e3088ef690070f64401486b8386222a3d7c69712e51d6e38080728d6f0484208465993ee0ca44ff41d58bd2075225cd285097118a61ca8ef08b33070c93c45399f66143c78b44f388ae0e54286848687c31b4431783db10c61f24450865905ad0b561ca90eb16f501ce16a899b05aa01cc4c58bfa85ab0f8403986690e062fd43d783e10e062e6c0398bf5145e0b549398afc85ab0f84317870300e62fd449086970eb61b442ba86690656070c16a8be117ae228444e8f5b1dae2df428c8ee501e221ac55d89de85ab070c30685750a7243f45be8513072a3bc4221851b0ad909be2de899080e70f84039859907c21c14039c3e109e6248433e869704de01cc16a866b0e062d2c57e8a6d132913ce33e869712420f84137807305aa19ac4e58b5085ab1b442ba82d509e62f3460f8ac508ae188c3548329047a21ec3eb889f108a1bbc2978be7201241b48138b8289e71b442ba860d0e062f1c55f84570a1e1aa4194823d10f6221c3eb87c70fea20bc17682f9101e44c44ef80f123e610f45be42d58aea1adc30687030da22f1c55f8c1308ae143c3548329047a18a443d87d9110e1f1c417889f22621bbc27982d48d6f1b445e68c1f158a306422b86a9047a16f497e8a3480e709bc1f08695141a307c5a886b7160601cc2ea8c19133624842de866b0a920cd41518be70a5e3ad42a0c32b146901ce506826f16a21adc5818697179a2b541f086630a8228d45f3832b0d4e14bc7ee8b8307ca11344cd8549066a3c1403992cc8d6f0b0c3358663065e263478292cd0a8229b45ac45418cd2150427286b696b348049224ad587c2188c8204a0d87c21c0c5a58935132909be1f0869704de1d6e9018bcc84df0f84490857504de18343ad8a0d0a620f7c7d988310e060f9c5174a0d95aa0f823adc26f124218343ad83e10aea283456ac7031735283628784570da214c431783df1f6620c4381886316962bf40dd8305200e41bc18d833112461aa495a426f8eb60f843358c1f17422d4413789cb960629b44cd426f933624842ba860507be1894137883107ce28d2137c3df0a62115c36889210aea4adc27e850b01e20c4c5df813110c609bc450837906360cd498986a915891d6e1f0870507c216663858c1e87c3166479083e10cc63d8c4b145998b323c841f086690eb63e144c0475b87c226543ad8f2111fa0f7c34b89710a1e115c31289210c1a1b3c2ba867d0cc61c444a589cb10622254765923f0dce14ac37d900520860cdc4c88939124a16f435682d325f9) (q (ReplayFast.packedGroup 6 0x185417c81c106561c145a585af17ea0b6455f8335258229fc345823b1152418c28787c90f8e2f1c3ca87ab1f5214a45f080f10d4e178216cc52706ee2bf460f82d313be18c419585af17ea1aa45518f55114a4c4c377933f17350b4e60f837715fa16bc5fa83a714fe13dc2ed82d9145e0b4c5be8b9923e607245cd8c0707be13e42ba860d07ce20c2169ca2f0bb60b6460f83a714fe13dc28e8b4b062a0ddc57e85af17ea0f74309864b07ce47c441880f105a64b445e390251d961bac324464b8aea48f460346498c62070c36983e723e243cc450901c8bb70ddc5b58afc85b3307c1d38a7f09ee14745a5831506ee2bf42d78bf515aa0b645be861307ba28bc16dc2db07ce03c444a92d1204a1b9a16ccc1f074e29fc27b851d16960c5497f82d8874f14745a58315183e0ddc57e85af17ea0bdc1d3851116fa2dac8f99249145e2e6c07881c30c620f7c298865f11190e9e2ed8bc70a4a0ddc57e823b183e0bdc3458a2f0656070c7a8860d0c26301c5be8063074d176e1bb8afd0476307c17b868b0b5e2fd42878457145e0cac0e1888710ea3d4437587cb0bb63c7a27bc3170b5e2fd4288850f16fa42845e3428b8a960ce414542db86562b548f842d986ee2bf427b88350e4e3d5444b82db05b2177449044f78b5e2fd41bb8afd09ee2f842a284f91736113451781c305b63d5444c856d0a462f1c81292c88a3b1c1460f437786ee147460f43779842152c19f828b06ee2d2a28ec1030a3a0b7e18483311da20b7a2d7c51b0b5d0dde6108377168d16be0f7853f1329155693a8c068a3b1c145a544418dd21ad45a344278a861bea1edd17f0765084636f864907b62e6c1088633145d08461088bf50c921b7c1ed8b9b0dba2efc3678a2f07be19342cc81c30f92192c7d586b5157d0f6e76190190aba18e455f86b10dfa304c517831b067218b40e1884916960d9c1c242118dbe2efc32686490d9e0f6c8e58cd10aaa2fbc55f8afd200a1f246098a2f0f3a2154316818f064e070c2d78211084e218c1d5806717360f6431c844087b71b7c3438c07177e4094328864d184214747798517207e2df45cd8f7701e20f6c3178afd172e450a5f7d1cb19a22afc57e8fab145d2efe3458a7f0d0e301c81286150c26277c76e8b7c8a5314a45df816d02e63b6c6034bbf83ca098c029928e973303c41769248972f070c5174b6b865628ba1bbc6b5157e1acc5f0869b2196304c37e861f0c7228bc5cd8323031e1b6442c87290f6e3e8c53f900b1f32277a145d0cb18261bf437d82a7145e187c31c869b0d662afc5cd8be1031e1b6442888591dae1ca43db828b20a62bf2145c327047a3cac7d5828b04260bb41bb4b4798421bec2a58994915308ec3458f508db31aac45445098db24a4c2844b3f8d5a212258cc45720012bc62ba92ba95d30c4c7714add8bd64c4a56ac65b0c9a195432e888695970ce496d48078c2614444034aaf912a3e5c5074aa385f23eb254acf57033d24c630786870a221b9a490c6510dcd0e161938fab031e3e8410741d1a1b20b94173866b0ce209342f985f903a2481c88683850035092e12581cf05d524760dd82171e6d235e0b98d02915318ac79444f987be13e2445c3a1240d1f361988f5c864b18c419286ee8cbf197c32b832b0f9a3c4a2e4c62b075a15dc3bd8ecf1e5a1ff488288808aa3247449845218442235a0a0c14115290a8e11f82a287cb0cdc1534141818e2bda039cacb0282198c2e48aaf00e63d8c5cb4073955e172403981410cc615441f28b190e262e721f2c6630282154455785c90a4201cc1f28add018e2a8c19b888a8c6f0cdc78245c9955e01cc29085c909b2115445481411242198c31b8ad515d214ac37d833726a52b56578853d0df6401419b8ad495e34d5c55d8bf295972abc31b88a900e62b2c9a94ae98c56473256acb470e263052565c1410cc63d8c45485210b92115403986a109b2248419b92cd1e0a2aec37d86f903160314295861f1e8a207442a8acb239a264a565cb9d0b5a2e62557c6370282198c7b188a900e61724350852109b21c3c3868aaf15960cdc78286fb018a14ac7a28819105a4a044b04acb80e61c3c38688a912912abe45485210b92115403984d90282248433189491ec60cdc55d86fb0df214ac29e861f172647345f7488b8a7a1bea31bc52100e618dc387870d1116031c454894907ca24da445c0730c6e1c3445489228c6f22a431b892707ca22a4290888b00e518de31b88a98a4205040398663155e152c82a906b11512abe0a08663167d22a645486950e261af2454c70f0e1a1e022adc55b2009134e2ad84d2902317142df8b428b931724290814100e62044454867d15e22cba454c8110b9214840a080730cc61c3c4548af10cc6050403985210b92204438788a920aa250a454c7af167e22a448ec0c7123922a659f893090231724290814100e62044387870d11521e0495289231527031c49b47818f022a5a454c14100e620442a1870d0e1e198c8219055129120460a080730cc6150c408904320aa4d4a408c663028201cc29085c9102222a459f86949153249c445c0c7127520460a085c90a4201cc331834b0e26150c35e86fb067e4d4a3d7cacb018e2a4a3c0c0c715991d6e49980c7123d19f633e8aae8d7b2b040638afe8d2b2b440638a9a8cfb031c57445c980e6) (ReplayFast.packedGroup 6 0x289a603c70d14712fd660d8ac7031e28da5f8c9e717df1c344f4417b8cce05ec33a8525092e2b6e1e5857082f705ec4d5c995061215520bdc6510f6e15f42c0817b1b320ea41e58fda82f719443db8db902f6453c646847b0fa32f445e586eb8e1a2f3a0bdc6510f6e36e42aa82a1034217f42f78f9d0fa235ec4d5817b03fe1bac3728ada82f7194415081a11f3a05ec3e8c6510f6e36e401182a1034234a4014855506960dcc6a487d119ed05ee32887b71a220a846bd817b03ae08bc6a4417b82f627a25f0c54501a52e665f08ce28f6f1edc5cc4be1999616a467b41a18afe160c0d04bc79b16162c6844bbf9886312c23d8c2c935735ec33b866704f626ac646847b14cd2e6e8968c6c973315f4605857f182e16fc1084b97958608445808b7d818e2f2a294c52919ed2dae1b08363199d044e08881131e652d4e6c28b5296972a7450545598ab22f4242cc8591a7d1c066058701150526562fe867713292d2699a8a44968f0d8c6b04aad978a063c5564a9d96922a723e2c2a10bfa19dc2c1858113f6282c18e8a030f8a0baa0bdc9e7137a05ec4e94afd95422d845c280c715b12b9e50792cf21c5100e62184031b1926ce4d9830105f2291256dc1271b792b5661e8d65080235b255fcd3106d6335a551cc33199e07646644a7f840a332a4cad1d705d1221e0d881b519f51f46076916c8bb733e42c58d1e8a5344e466442a18bb61edc15042a59fda3042150c9950ca2357453f824f0a52155433686770afa0a94150827d1a22221c12a83151af50a96294857d182229fc2aa85db065e28e458382a505da16bc69542a58a5226543288d5d14fe093c33686770afa160c2c08d7b04ae095417a8c8d1a2227a413e909d054a017c3e84a7f8afa15fc2ea8a7f0a5215541898a8894ff265429485550cda19dc2bf85830cce2a2413b879d033e0a8419a9201184a13948994a2f80863cca4efc57d0b0606124cac5290aaa0b0c54485db0aaa1edc2bf857d0baa0b0c2948995062a44bc688857d110d26562bf857d0aaa17542ed87b7058644bc68885290bfa41bc6bd89ab0dd6221e608817313d11bae6bd85fd0bde07e40ff8b0706e2447c6c382d1198d14a62aa85db0bfa15f42bf86eb058617543db8529110e41bc6bd82f7114b1c3458248878bb6155437582c30a5215fc2be85d50f6e44bc6888315110e05cc38689e68dd715541a5827f0dd6248432888a51aba323489791271a2206c486b8091012a3ccc66381011229248633b86671f25221e2ed857d110d1bae32886eb017e3ccc2aa834b0bb622946ae852519ee04246de80eb12421c345fe85111709248601c83f900c2313c0428f0900b122963db85da8dd722942bf85831e221baa452c5db0aaa0c4c4c6870d133904262c18581021122360a29172910f1c34607486384760bdc12e485998e611ec69c484982e634423e8c09b00351ede2bf87b6821304247a647b78f6e17142de8c1a8f6f15f42bf9219181d1e762bf85830dd507ae2be858303d60612395ccf722c6333a394d32116a51c060b989e28dd7067c85446df84761a3c0e081731f7e3ed412e46dd9a1a162c6c9465f99be310c65e808501ca3c022edc5db0bc308445a7870f1845176e2ed86510bfa17848378b010afa302c2bf8c170cda308c79c92cd1506084417b85bf1af519462bf857d0ba917862bf857d0baa15f4605857f182e17841618211225e2a0c2df8d1102e60c544f1464ba2660842324c0a322c9178679c866d0cee0a842edc33513310f6e1ed83988b5f06f496a455996521c445e545558aaa4d1461245558aaa1c443868b528aab0f9c5a7454f97962f3c2e28bbc8a772a24294c70d150d1476042815581ca0552282c7010e060842237d30b179911062a292b087d70f1c1e8843686932b3456881158e1a2b3a05cc0b9001205e207ec44101fa0d2487f8c2317c614cc4cb8b9d022a0e9e28d854e86930d2487f80fc86930d2422080fd021e26641d3851b0a750e9e4bb853312c10d2636780fd088214ac08a851d074e0cec19883eb08de28cc5a782ed22162e0430991a717961a2428986e7112a0d2428d8f6913c6484c11885051a8247fc5cf451d81fa045429587051e820cc428d87d10a762cac2998b1481fb146c07e44f98e02084207ec441160213e456d8533126e03f457344f98a76041449b4441888213e419f8339159a0f9c57f44f9926e265c220833309ef0f9c4a44441888214ac7a044419e9e24da1f3c70f04210e9e580910913310e1601d8f7e86ef15640a740d38136034a16cc633047a0c74357818f0db2214442c8ed70e521edc7d58f311e550b4e1209252851726e436c42159f361cac8fb4211932a0ddc57e82d318420b6455f828b16960c7460f8c2105162d2c16c8abf0a960ddc57e82f3042229fc1568a2f184240146099045109108461bb8afd18420b6455f823d042a277c27b83850422223c777931f145d084610886e6870b18343098554842b0ddc57e8c2105b22afc11e854b0b5e2fd436981c105ae1f1c10a90cb168e304c3598be108b20844925421586ee2bf40e08c2105b22afc2a58339145e2d2c10a900518260b6e316838485b30d0422042d3945e307c16989df0c2a0ddc57e82f9038216bc5fa832b0e0a2d2c16c8b7d07ba14444548ad514fe0c4c16d42d9983e0ddc57e82d313be))) (q (q (ReplayFast.packedGroup 6 0x2d2c02289ee969717ec2f78065082204844f7ccbd19be245e04a89ee80bb00142df874f122e341c66f80e500ba010c79980910322359454ec25b016906462fd85ef03e204ac20890a280bb007c79c8d1f000a1dfc2df89171a0e069c0148cdf1eda310c0c88d6506e608b40e9865f00ba2a2e2018a7d8246364a48bc0051eda15f42c1912f030a26b412781d3188642fc5ee80dd197a192464f419183ba4572002cf39003e347c0148005193e037454e872d032216fe3e28d8c8323001464f80930eb20f441e28d9122ee362a002c0051afa16fc0c88d388f4301f47c345bf8b7e022c66f45bf9a3e06a468f8029003e29f4396419186e22d62002c1911a3e17f433b831b000a16fc1018c611a721d143d08113065a0cac545837305c61bb448b81451b292a2e18d822d058a402c54547a18cda17d437c474586960b2a002cd1f0f422d2c69c81a9000a36341abc08f06ae191411440059a3e2d2c69c85f50636064433686f902261bb46ca80050bcf0f4c6cc40058f121d141e291171b1631840c98081000a179a5a5c31b0cda17d45a586f902252d2e18d8d1f0f121db42fe86770afe2d641b98cdf1aca0b8c0728a9d17be0f4c1e28b4b1b312f7e6c6808d219d2d660c882ca9697362c2d4819706522bda3e2c08d19bd064668f866d0bea2d2c1498d7d03221f1257ac08d02ad06460c88a7d81ca337a0c8c2931afa09fc3c4801f0afa160c54e8a7d1b322bd40c881611a0e44bc0c28269201635945ef8c61010201f45ac4bdf8afe16043248cbd05a22bdc2d48d8b086a131c1e041918322065463085a9028a01ec21a8d8a94fb0a4c6be827f00521e245ef8d0702c20644630814500ea010c6218a7d0e592f7e2be858307a636343968089011e2d6662189ad1a712a7601981a70352341c69c81eb15392d2e13f875922a6327a5a4c4ab096236445a0c3c71b152bd601481ad0e592ab601480271a3e0a5464f4a9d8eda35948678cde94fb02241e98d8c944f289c1604a2d8cee199c0f58277225d289e51383d50d923642513c6c71b3127be07280b493bb277c0e98056939300ec8c591af1b1a26ce21489ab878a362a424c1011e651f166ca86ff0d031bb408945bf8afe160c10585be8bcf15fc2c191890b7f069468f458f80fe022c62c43238a0a48ec60642ad8afe15f42ea82111832279491c8848854316fc2de821082f7326404d8c728227160c4ee857d139206244d982ad054215fc0d2811319f20c8c16783270d022d22089c58313ba15f44e4818913660ab40bd828119fa1f142bf85e713660ab418d85fd0cee044c5ac43238b1e15fc2c182a1034a27742be89c903120c8c4d982ad19f20c245a489ab02e626f22c7c57f0b060a840d289c913ba26cc156831b0bfa19dc171858d0b1e34624e4c32313ba26cc156831b02f60a8433b857f0b0640440d28b491392163c68a82b1160927262be82ad136615fc2c182a1034a05ec1938a2d0baa27224d5cf6715e9179e15689b31356179c49e47c58d0227ba191c7c513660ab418d85fd0cee0c8a4eec9b3055a0c6c2fe867713ba289c191c3270646253c569811382260baa513c9dd0f8b0ab418d87c5120127762fe82ad0636401c4ee816d13660ab42be857f183e0c9c5838af715ea2c04343916693bb05ec33b8667062609d24e4cd5d050234a24d9c2a113650ab615082ad13672b241508ac70e1a2b0a490c70d1331235e2c18581008e027400d489983823d423dbc14301591a065138173135101b60368743237916364d98b0717be2a22156c2ad183d0c4664a8cab0b52328215ccc1314650ab62bf82a10b06069418882ad068a346c0bd8d5116960acc5fa42ad8bfa19dc2c691d705d207ac34082b9031e15fc2be8c050cee17f4174817b061a3fa453e89dd055a05cc67e42b98d0219dc2fe91d705d215fc2c182a1034a05ec68a830d05711a0618882a10bfa19dc8eb858d05d207ac2bf8583034a15f45a08a9d19f20c347f489c88b1b0c442c6857f05422d2c0bd91228b1b15fc2c182a1034a344c2c6857f0b060a840d2817b06ce34522c6cb53062305ec188858d06120dfa2c6c3110f6e063c340858c8f6f15fc2c182a1034a346c340c36f13290c46188857f0b060a840d2817b0b1e345458286c70d9234a41ea8d248b1b15fc2be8c050bfa19dc2c19007202229f44ee818911ad0c463db817b054215fc5f8818f17ea031c556831111320dbc2c68681183922666a88d870d920f546c1468182f615fc17b89208b1b35346bd86c907aa35c2188c17b06fe15fc1508bf117ea031c556857d031e30143db823d05da4c7c3e487c71eaa3e5c3d5889906222774573831314f90c46176857f0afa301434086750cce0c4460e8a7d0c1a1b9c158825f0b1a142c78c4bf18f6e15fc2c182a1034a15f42ea8d28924329f4060892096b30c9c2c7caf7031e280a0bdcc210ca21edc0bd85550b1e0dc433b85fd05c60a840d08d29054215fc5fa84e7172e1c34421cb5917a1163e61086510f6e35ec2f7817b09ae0aac15085fd0afa15fc6a48bf103f205b46958c0b18460844343858f1086221456190450d9934ae1e8912497e315f42c181851a22075c5f889e2999b1ab431683272409308615081a10aaa0db41b986510f6e34a46a48d870406307e5198a3918271c3451b4a2d8afa15fc5168a330b7a) (ReplayFast.packedGroup 6 0x34ca3a5c2950341100e17c86e686d3075c84643678dca335a004c6750cda13446cf80091b690d5e6dd8d9f0962329a0c3c32b02250436890810d094e12ac650410d9b3612c4652406181460432004cdbd194e1b142568bda800b337c1ab8d9500c232f40c38c61000a31fc03f811b02323594621800900762724857805686af001463f8061197a04641b34061830e318403085f50bf60d5c2b283c719be36346c5843b00fe461c210874b0e8620343b5844902b21c443898ba086af01841e883570ad90d9e621818718c201841ab8d930aca0f1c6c684031b160c0e2108766830f0d5c6c9800518fe235c65e8303030e327c66f80df06ce310c201913c86cf0c0c1b38d95000a31fc46b85ef06ae17ec20886750a0e364c2c185810086006c05f85bf0a92452a1b3c3031b1a1f140c38c9f1692001463f88d7197a3dec66f4187860636340028c7f00c20d5c6c9809b030e3ccc6ca80390086310c201808900b21d04406919d16810c0e1e88061800a31fc2c185811b22337c07683690ea632f43d181251aca018464f809906ce1edc065807f0eae31843b5804302b2006c1a5835b017a0b346aa40618ea6001463f87a3024a359466f8cbd06ae19d42fd85071b2203b433384971b26026c7888f33049e018402185bf18c201fc0ab876d0f9e22340a38d7d0dca0d8c1688302911b337c03f8753197a364407681570ed61d0c84d8369136636523d1c75319be001463f8c43010a1edc64f809b1f861d4c1ab86670cea125c66f8c43010a1edc64f85fb0bde10642838d930f4615aa3dbc753197a0da466f8d9106ce3dea3d1c1450b7d1d4e6c88cdf01da001463f88d7023604646308d65188601fc004803b00ae3db43b690ce8b7f16fc3a989730a2225aa3a9c50d0a26260a2dfc95b12aa143c4a9436986ae15c21b3c4ad13550d5e0028c7f023a04a40938cbd1aca337c62180091e363db43b6836302b108d604d8f32830f026c446404b9eda2f72004c1d303ba277c6834005801200146aa80af036a06c469c8a2d1a0d002602580051aaa039c0048c9f0126061c6218357016a16fc11a4357800a35542be8583049e096412b8d071aca07d40c441878012327c049804b1b1a00146aa80e7011208d405a824f030d08d601380051aaa039c00f87330ea100260258d8d000a3554073801f046a1d443e2835718c200943968f6d0efe0d9c683825922ea02d465e8091001205d40868c43239207742018a7d1ac90d9e0258d8d0f8a007c0028d5501ce0d5c63080250e5a3db411a8751015e19dc2c185810cce44bc1278277016a024404a801b197a01146218a8b23910d5e11a8751000a355407383571a0e192465e8095016a093c8974357846a1d440028d5522ea479c65e4235809616fc0028d5501ce007c39980291e72347a025c005015e19dc333823504f228b469c8d5506ce337c0258cbd012a00146aa8235049e02bc33b866704f2039c05a874f0eda28b47c68d38846b337c0028d5506d200140258cbd012a35540738357016a1d4c3df8235144d179e01e808700ad0d5e0028d55030f15f42c18259030e341a025ccdf000a355407380af0096022c042807f1a72310c6308a2d023e478c3248c751b2a327c5a49084809700146aa8369009508d60dc85e6809700146aa80e702be00146aa80e7015e007c3b6876f0e9e08d46838a2d1a7206d4897824f009508d63b7876d0e9e039c00f81b104b2012e05a80010e61001602582351a72337c07280050f461dbc1ab85e68f470d2c7c6465f883a0eba1abc2351a7206dc66f808b01ca0d5c00f873080bb022c8ed4005800a3db4025823500ba197c66f82351a720dac072805d009600143a780af0cea17f42f786670ac615946c9849d1b2211e405b80bb164e024412786e523ae3ccc8978d65008a07ec18c465f99be34e41b5866d0bea365437b81130dda35f432f8c430242047c6c98d6507a61b946cc86411699197e04589dd00ae00ec8c18c60846b0174002874f0afa160c11a8c43008a26b408f8d071aca096c3db42358f4600147b6823518c200ec02b81d313be341c0ee865f1ac908d611a805d000a1d3c02387b799be039405a80911e6508d611a87a3810a337a11ac04b00ba00147b6866d0bea08d402b803b18c2478c6ca86f702261bb48c18d7c846b093c8978d0704b635941b981d30459017666f8cbd00ba310c0028f6d01ca3c6c11a81d313ba359469c865f86e608b202eccbd012a0d5c02580050e9e337c07280b5049e44bc683805d0366179a1abc029155a068468f4235812a00143a780b5049e096c8978d0680bb32f404a80050e9e337c07280b5049e44bc683825b1aca017411a8d3880bb007c66f80e501160dac7a3404b815e007c33a86770b0616046c68f391a3e00a42df805d1a7206a466f80e506ae35f43d1820518c2012c32f804300361edc03a465f80963ce468f805d1a7206a4014801f1886277432f404b80ba34e479c8d1f003e00a42df81a919be03946c683571afa1e8c1028c610c8a1cc4404813d00963f5a3d1cd8d0c8a1cc43d1836b04510d5e0d480290e621e8c101835693bb15f42c181d303b20614683405d99be017463089ef188600ec0028f391a3e16fc0148f6d003e03944ee8d07034e3dd24f7c2350b0615f44d68d071e72347c002877f0e9e359412d915d03a6)) (q (ReplayFast.packedGroup 6 0x1433685f50bfa19dc2be857f025a07ac61a858b001a13b47998c3f05d62bdc4c28145019e1bfc3db8ab4801b00cc042807f18563ce461b8c3502c200148a883d3189e162c6168095078a31142d48381005a008c2be857f0072003438e89850fe21da40a29185076603e42968c4c806705ec0468005071a15f42c189ad00c225540c88d0b00863ce46b68d2300ee03246608033046a13b46418d8104b60d3478640c98b0615f44d68d0b000a0e342fd85ef223e320c8ae81d30d6e0192019c08d00c2328c0bd80050b0615f44d68d0b0066162c6d88955071a06446b680c90eae1dac07f85351b0103fe02183c9111903260468061000a160c0bd857d135a342c019858b1b6225540218f3301223ce4691803101920a1c1e4888d1b0101de0468061000a160c0bd857d135a342c4aa8f391a46010c7998091071a0644018866d0bfa19dc3be87830ea201dc65190d301fe09fc1428d811aae0dc48c1807500f24064174834480ef04346b64033811a160c0bd857d135a018468589551e72348c0218f33012200141c681911ada00c42fe867700ee360417180330efa1e0c3a880ff1946043611a8a9d190503fe018828721a500ce0b080330afa45bc0bb830105ea2bca03bc17b00ee02342c1857d135a018468589551e72348c0b080431e660244018803309da0dc41168075111a328c0e9814902ee36bc1e3877d1b4e1d5c07dc4ab019501de030808d02f6255479c8d23000a0e340c88d6d0b0615f44d68d0b006200cc33b857f0cce355c53d827504aa29bc8b7877f0f720aec0c789ea80c3160c2bf819f00fe01841e88c67078a318c002817b07a631a42c1857d135a31542c5857f18ae16a460083d30d8a31a2030c3c502f603ec08f8667024200141c6911f0cea12742fd91e30a02018407880431e66024479c83d30b0615f44d6807f006219b42bf84d500ee107407f8193021a31ac6458c6f18e232042c585a909622f620c9c357194d043601880050afa11f405b874d0ea21f9c3f0810d17562eec288839c821b00141c68bc7230a176a07fccab1a220ea46468d7b1b4612c412d908480ef010c79980ff00ed03ee021807901f6010c799809102f60f4c2c1857d135a19b42fa841d086610c40868193195613b437f86811b0d064e2c1817b0afa26b402180fb083a10cc21883111e72001433685f50bfa19dc2bf8cb1195e323c65f918502c213b42d487ef0dfe0bac65c8af70f1a044c19581928623160c0bd857d135a0f4c0218f33012203ec20e84330862043433b86670cda19d42848f39062213b41aa807489db050c03a4311800a19d433b857d0afe02b46498311024e162c8a08bec86ab160c0bd857d135a0f4c0218f33012203ec20e84330862043433b86670cda19d428485f50bfa1bfc0a782eb0226033c1aa86ed1afd0d560218f33012205ec79c85830afa26b401683550dda346a1aac005070215fc2d4918515ee1fa41aa8d0306560ca44f94355800a008c2be857f02c2162c38c80f517d9043633b86670cda19d42848f39005a001401185fd0afa15fc6938d0f198a32a46d08dbf02c20e042c585a9230a26145f687e902861c6417580f515dd03ee0bd80431e6619d433b80c5015a04942c1857d135a024409385071e7200c40028079083a10cc21880fb1a4e34841c084b106aa032a07dc0c5012203ec086913681f700cc3af87590eba1d5c3c287650fda1dac2c787631b4234246b484ed02c2056407d82f105de05d23b1c0c5000a0e041d7810d87a204322c7c005198a46ac65f4535869a0562283c07906af03140188005083a10cc21883571b3e032c1c083558eba1fb41d7417b8116023433a86770b1e27bc69e80431e6605ec06283551a86048409380ac86ab022c2c789ef011a34f40bd80431e660244018800506aa11f4639911f1966141c20e84330862351c69d84ed096214d4065450793de452c2c7435593de163c28580431e6600141c686750cce0d5405f849c86ab022c4f7858f011a34f41aa817b00863ccc04885071a8e10cc03c450782b21dac3ab913709620f1469d43558a16022c2c789ef011a34f40bd80c5000a0e3433686750bde0d548558edf1e9210cc218896b12a6351c69d84d50a2212c45d443558a1603140218f330bf619d433b83551a6a04f40a48cb3015a141c6a384ed024a02f46988a5f05fa2eca1aac3550ec604946394763818a19d433b80af255905ee0218f33000a0e3433686750cee199c0bd8c99015e01848958cb30a12351c55691910e9a1d3c3b1876d02b22b6c24e8d4309da25ac07d80cf02862a9c18e8d3495b704ac5b58d30955b010c799817b015e00141c6847d10b2159c6a143a9998e31a48f18dbe800b00141e683a8951702148c89079236d29f604a916a94f7355c1ad8d6c944f15f42c19149135a3e723a5c9c90e9644d21d4ca27000a15f42c085250a4e0ea253cc1b7035e06d4688914f1ab929c61b280a0944f2b6c00249ef8116021461c49dd81da037c65249c9805600a469049b381d635624d5cf391f3925560468c64911b17d42fd914b00ea052421b42ad8afa0ab460647cf8afe29c43e782a10b8a29e2424c63f22491f3e2bf8a7b14e11f162be857f064614145c88db71b7e1b141508c18844f06a40ed8205044d1ede19481128f4703fc42447678cea199c7f2475381ba) (ReplayFast.packedGroup 6 0x132a511c23b0509285e50b8b1f0a222c2250bc50f0a262c2a4f9c1d91e3525564aa8275048606724f7c07d17b9219e2bb83ad10cd27ae8dc84012191255611f827481f7026407d42d186960b442aa492b8656420a3ffc33506f109462ba825b04a248842c8430b8a1e0f7c268923f0bba47b2120c2f701e213420c0c30b23fa072c12090570c36060408c81fe8fdb18343ff87ec91af17dc57c48a9813e030a44dc3312411226601080230d1e164241dc4571075223631c833f25b121be1318fb503c91ffe7c887fe90c714f47e948538d12143c22b883b102a1fdc00e80230c2641da3ffc02100461a1c2c8462b8d560eb4315852d07be11643ff842a9093076c0eb8dcc90433a0c74084211bd1196632c832d06562a323f7c675262e00123f6c6871e291f8631a819e89a71acc26944958d9e12523dbc6d316311e960758a70899708ec265446f8a0a11ba3c2c2f711511a5e010869683ab17740ea45998da61662300c68b1e7514e634485388bff17fc300464f8c22193a03bc6b300ed1b7e17a86de8efb1a2c431476588862122201c61508051d8e2fb925089e71a3427947618c1e3c3a16ac60f05a91d761938b3e8c7b0bd431e46378c1e487a213c6b3084d11ae35a8636877711ac1dd47538c46285a3a4c51b1ed11c2e03990168db701cc36d46ff80e6440234cc07321bd09d6039827484f701cc13d427780e609da332c0730d31124e33286670cd2198c24991948d6f1a3493346818da6412a300c5f30c01197e3568f528c9f0bbc87c46498d9e3d6a31ec68f2275179e36992788bb71a1482445ab8d0a41a22d4c6d324d1164e5e080048b1f01cc87d454f8c1249b2258c0730b2508a62008228800f037404984b1000e451a17fc2ff246e253217fc54f05e60bfc46d454f92560be446e453588fa024c06e90d48a331c8c8778a1e84f301cc13c450981da055a1d7c1db0bcd01be03f8a7c800f1d243f6806f000e0eba283c0e704b20aea280c38107351356011808d01d61cb2244c6a10c4a0eb42e085ab073b214c2154229810a46da103c207040a39d2104cded1bce080c6fa4177977a05cc34786110aea1b5411d81c105ea153c507817725a6226c573834f108a213c07381b51dde1e5c16e81df03ca42dc3a887a50e7e46dc5e8839d041218f4114434f8d1e0bd40e0817711360d3c57344818912193c24044d18d12143c78b921683c707040f18faa89971a2c17b8ce08957085c8fa449d8c72151c37e44478e220f9a219c45909f510c635a83370df10b6e0e182da884b1a3c82d43fd831e1b62018c0311bf237ec20f8df685a31c2416841878c22061a1d4c0731dd10e761808613108a213c42088650f2e224c0f283fd205d0d9e184906e86af143c34486131e2e1c8a1aac3950a2640bc7c88ed2868b1a1c81b431186120dea171c0270ea50b463858210850f1b243638ec0850b15d47c041938c263f7a0c8c6151131061e2ba88650f223efa0bdc68d1f9d05de50782f51f4905861ca8ed2821b4724210844681ff3c4424584930cf503e635a8f6281931ab497e40bd8cd2198c28b853d0ae643a203bc337084d018630790ec806300c475d84211d7100c621484251d6d00b60068c91005a0034002838d0bf617f433b857d0bde160c0188119024e04946568cef19ae0ba403089ad00ee339c208808307fe314c1b38ad716ea0b4429480ff19b501de006802d0062160c2be8061135a049466b812719de00141c683d30a520f14372857d0afe160c601819f173101860168031001a04940938ccf0102314c51780bd225e17bc002838d0bfa07e4019d0a31e92452a018c02d001a00c4002838d0cea199c03b811f024231b4677849d012611f405b874d0fce00cc6678081011e314c67383c523c61e8c6718cf321560e04258865e8067003466b8c6d005a00141c686770afa160c33389ad0066332413d806118a501de03b802d001a19d433b80ad145e314c04183d119cd01de019800d006200146758c6d18a611ec0498083016e339c3a683c50eae45dc671406184b6020c5308ce707a614a2019c02d0cea19dc51780ad0f463faa016c02d01120034002838d0bf617bc2bf803300c201dc1e285670aca32446718cef19e60f4c79c84b1080a2e6420c8b6280c3339c33686750aca0f1426a4033805a0224006866d0cea018401984d080c3003403080c9021a33ac07c8c90821b00141c6866d0bea17ec2f78419089a158c28c86f707a61f1408940f9801a00c4002857d0afe338c1e98f39070212b45cc83b316c62f643f3839510421372064c02d00ef02240068ce680c300b4044800d00670f14673402d98660036002808500fe00cc8a88c2b07a63ce46278c37078a31141c085a9001a30bc0168c31013201841d98761226d01861e28c45096212b46268565189500b600283c5188a0e0446b91e3185a313425891c110dd0036042803300fe30ac3248033010a01fc6158f39186e45441e98c4f078a31142d4866d0cea17f433b857f186200340168c3d05d22bdc1688c3f2352445c1e884ca805b00cc042817b00fe30ac79c8c3722a20f4c62783c5188a16a4002857d0afe07ac61a858b005a050c4c2402d8cda17d42fe86770afa15fc61f82eb15ee26140a286ff030e288a006c085006630c40bd807f18563ce461b915107a6313c1e28c450b52))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2c1048a4f02b21dcc43687150c0e143c46f893311ee078c48f4a7f859e3eba482d21b02620db437c48d99226236417c8904892b1a2424a45c987be1722438c6210c4e23e2112ca7f18a5022e0458224810321c40404133942e139c2b2853d0a8e152c2b0813321560f1c7f983d5079a2cf4622822f189707b49384c458b7e09bc75f8ebd1c02108461c42278c8239dc1138eac97832f041b18e82821b18fc3228e891d1a04346f74c438a962d2a579caf30e2230fe3898b8295e72bcc3868b1096972d2c4a64b6b86c60d747214a17942e2daa61cc96518071c344b14bb394961c445b14b5996b225625b5c3d50aca152c29e856109ce2cf258ccbb30c822c625acc70d12b52cf62df82089617276c5278b0b0c822dac0378bba9617293c43889db16b20dac59e8b0a95472dac3208b0a942f300c11948dd942e2c9c588850d166908265518208821b100408645218a422372551c6451545300e18a822e97b30f543b24bc19d2638bc5e0919896eb37ac3208dfc954718fc74a42099d1e190475f4207840e08246018e868ecb44943b286411a79293e72c8b7487df118c1f74a49809217c48684a4195462f6251dca41149228ec0638a4e963f385c00f8b1e893f04e424f409f879a104200cc09f04ce061433d801908e510462f785fb0821090e12182768017443c172800a8487090c1394c03841639b2590c695164d050659085c102812c865a28c031ce525364a6894a815b19dc33a80ac828305045904c358136035a4a6c70d12990fa65278b51165a2c945878acf15320fa4601cb5105ee2b3a551cc0304b6095c72e4a9d804e2a723f0c1a9178e1cc2395c023003a1caa1adc1690fc1028655180a11cba06cc73e4207840e08221acc35b06b1001e7488e171bd6374474580071c5d07fe2f785fd03fd30c619c814e814b1b5c06a80d90d6a0292617c5f120452e4619f815296df17142e08b6e81bb2e4406e4af3962e11145874ad184de3a4a4ddc877138e2bcc4dd91cf15a1271e43b82ef05ea271a601ce5f1cf2096470a48e59c3a3a9471b8eab1be6001c6ea48db91b60bdc4724c0181ca3d1a1c5c01b08ca0e2a59ec1551e16464212ac255167a387412c8e6697eb3a7473482591c412f6e72b8de30852395212acb3d04ae09547084b63a47248a46014b3d9cc6386c12d8e96967300ac01480251bc900460088c2e87ef007c011801d1b8d05ae8dd816b17e9005e1fb8016953b00ac54e40dd81ba380c0708e069497292c59c8b3c930b26146154aa381422f6a4c2c0df01d638ac3218e348e5730046e745b98afe175439543f781162d8a00bcb63011e021c6e5401387ee004c00b4439878e10e2294c5291546275a0fbc00503ee30e46988d4903ba33ea137c26f131217044c244bd897a16e23f7c6670fdd09be2e2826e985f005408b4c2b81be03ac71940ad815a3cca525c5c514953086046802701be45a48e24c1fa2224b8413e435b86b63a5c1af8e7a8a43086429043599c8e39341ac8e50982702347ba4bc7804e2f1a606c70f12c521c60458870810302044384bd99c2638545ec8e0c972303945c84c0581524ae2040c08f010102860db81af036a2f7c732406d80760284036876d042e44a2600cdd90c86375a5edcbdf17b52fd62c1867a97e346647124beda33238e25efd11d03512f6e0d881b91cc1075e0eb89d686b70d6c1b28e82912300a44484bd986b6095443b8a50978f00ac0148e26978306cc0d68e5a967f149459f40dd81ce039406e8e22977b323431f8c82977737ac31f8dee9767374c31f8dd096c72d8c042808d1ba12d8e6e480891c8d01f65b18de100fa3722041cbb3177602240418dc09777372c03e8de297670214046807f1b892eae22683b6963f2c7c7454b999c1218fc7054b9181d6037c7024871a13221c46f54b3f89ce2cfa5bace470c7e39225b5ce190c7e385a59fcb3f0ae12d8e042807f1b852d667248e191bde01bc71e4b4b8e261c444cd48dd91de085c46e4b4985a21554282870716a10d861b08e4a810302046f14b418c8a39a254ec0251bb927160ec8a9c844b02040438dc08447089411189c70e1a271259fc0c109330f2c24c4b1f80561cca051c0a301ad2c663228dda9617191471044158bde17ec20a4af780e6099c33d4aef83da01920d4caef15ee06dc0d48e7095ef2bbc73581ad1cf92bbe0d581b9036a39ba280d0c50a0127ae1e285b2801740a400d40039f1611ec001800b13d5001e214800685c711f41714a7b838629ea573c4591fc23c8a1dcc3b92111001e03e8006815706e436580aa887717ec2fa843a819f003c06780748173039c12c80b895b703b47be4ab592460ac41084aad875a21e440c8f1c8bc7178c2e449a38a5e1c8a4d0c9a1134528fe11d823d147d26f611d8a829347268c4de41e3842e078a553c68d1dce488a53bc68d0d2229da425c42510963b4a0eec1dd153b162c4eb49db93b619143208e4093b738ec31f8e3c82ef299c4e9817715c926d609b812c9347268c19689b4934326844ed4481872a213440b848095232a4411c8a4493b726dc19389a893430cac19489a08487090c0c249d98f6e20ba4ebc9db13ae1c344ec4a8d8cf6125c1c6800494fb439c418434f84760d3a172c24d02220b9253dc62710c929c63fc840694df0e547e68b7a94bf1b4c90e4a2f864e) (q (ReplayFast.packedGroup 6 0x276c5518a4f01160b1c889408b80260064003914b200a0f1c02690db002a41ac0d28b39016a159c5518081149e06a400f80a8809b0a9c06c80a32585006605a8527016a013400380130032159c06e4019800e02d42b38013009a022c802812b0242142c5a583d520fe08bc0f683cd189609bc09e831b06e209cc00c8b59088a2fd43b9413d8df60a9c1bc867104f60b22045c04d000e004c05a8567011603768ab8438811702d42b380070256048402690ab01020f545278aa313b6444c1278b4b10da0dea026c007002604f406e8339011649fc02640dda34a452c0a9408b802641ac165404d8026001c045813d200a0f541fc906b0306053402680630a4e15b4206840f078e07cc1a480dd070e082451d81a30282387c3208e148283050471c8ea31d5214d4758414183d202c432081411d0245ec73f420988ea3f645d98e851d36394c70f8223036a46320a6c007023e05320f9d04f0485060e19c837c81170cfc0458b90829b04f40098007029a452c095933c827b004c835800709ce02d409e914b2146048477c91a502564a7c61882330ce20c6c1658277009a07a41f4870d0d2904f605a8013000e04840a6404d86c20132045d1a5229501b61998307203d00b6291856c800f004c9888013005a022c00383e501b1001e1e88013005a001c77c866d0c721b5c5248438800f004c045834b005a40141e3800700f60f4454e808307aa08bc0e9831518722d642228bdb11ca05643b6806d06e203741e683f71eea01f46ed8e211d3a095c85f407d8b96170c4c8406d83a6004c80283d5011600b437d82a706f2198c1e682c92236093c1378ddb1c42039485f400780260f1c045834b005a0f5403d807d03de159c5278b191546039461c8b59088a001c0368b7480930f1c77c866d0c721b5c21b85f1009102a60728f74811700b45a5406b81161bea016c01320d600b419c849d0a9900b6009900520d6068c1ea8233059600b40968135014604042b380dd1632005c52781570ed61dc43a1813d01ba0f1c03c806b23621c52035c1a901520d6458f8b75044e01ac3d0402d80260f5411983d10ada2c645518017149e048c07289db012a444c127802c827b469409e8438827f159c21c40b587a2004c2b640a9888a2bca04fc33f20aa022e37e867120e101f6045807c813b0f74268404d96d6392a016c03d227e055c0e9876b14fe0c6200cc95111e2241c49789650c12132a009c019002604640168019002604741e88774805b006400981190aca0064009811d09ce14f42a3854b1fe60f54016857d120900b62b280130032139c2a58547013a030c03983cd07aa3fcc08e811b0a7a00b4379809f219a013204fc379169500b600c801309ce152c2a38565013a030c03983cd07aa3fcc08e853d005a01362ce8904805b139c01686f50032463c00983c70a96151c7eb8a9d0aca020c04e80c300e60f341ea8ff302361b5c86682670cf60bfc77e83f5034608cc0d4872b149e26142398f46805b004c00c809d018601cc1e683d51fe604742a585470a7a159437c85ed0b2e2412009c0190b36004c09f85472155004e1ea80190b3604847f980190a9614f40098565013e166c016811f045e463c02686f301520f1c05a40a98dae0ccc19b837f25720b2403980a8816b047c04f86d7016a0b3416580731dfa301205aca4f1546039400f811f009a0204239815f0eda1dbc3a781f32572004404880b50d32060c520864504a907ce19e81a30fc107a659381338e1a2c92026cb4b023e0dea016c01300c6166a009c0190b36011403280190b36152c29e8369023e1bd43798565008a463c36b801302662bbc0f988a9079a19941e38e0f153a08cc1a58333066e0dc4008804d033a03740168a271e8e0b8a099c6d717b2293c104813300e602a495c833d06660b2c385413390da2374166813280271b5c00c859b0a7a151c1b486f50a96047c3f78565008a1bc40f481f30c06004c1998b4a8de311d45278081154603945a5834b0666057c95c876d012242ca1b4c5470a7a152c00c859b008a1b5c273811f1d4e237c3328c4306d20dec0f481f310fe17d437880a925720d9c78382c890ff1be4336887e920b30e45ac85bf04de111475f48df96960dec454c3cd189521fe36b887f0026180a436c33710bf0b241bf459b8b3615942b087748e2b1c545ba459b8ac2285c09a44ff83523dd2239c133149d0b8e0028b9919de0b8c648438790ee271c5284369823e0de217fc4ff2419078e1c3847282670d8c7254019826614f42a3854b0aca15840f182ff0de61bd41ea86d709ce0f1c7f8809f079a104c0928063215608bc527859b0cca09bc454824f00322d2c61c834b066e05640d1876d0efe217c3228b411cee0da4756485f95a23a342108dee8c3346645f88bed1c520da4718459b8c32166c8278183002a030a410c3f516950bfe2a581e30ac215942a3813305fe42ac3bac3cd08250bfe17f83cd0826018c11745219c82377c2108e3e85ff0f1c90083f9079a104c092806320f60dec29082ff1d06391471688210ee9078e2b085650a96151c29e81331f62014c8558c4300c604c483f82ed10da0cdc1b783d506961ba47f981e30e1a264c47f893b10be249a436cc431f6204cc2b080630aca08bc1be813106260b241e686b512091dce488870d12251c563228bba83c7) (ReplayFast.packedGroup 6 0x2d6c2eb8b7e938b0014011800d180127062008c4e84d33ce44e441dd83fe00142be81dc82d700141c6866d0cea19cc2be866704d205aa4dfc0050afa30f468089c51af526ee23b847d190d26c6002838d0bde160c826408f801a339c0478cce860700141c68ad51ada30f462e83031ad10ba62fe867705d23c4405280e3136521de00280230e5a3d1c7b68ce7195a470c61940a5814a21dc85289b0936700141c68cd715aa30f489e8cb6935f2f8461a46979a021a5c68c49a58e9e00141c690bf177e02ea18cc67704f617f42be85ef03f221dc05289b1063226ec1af898492a300146b88c79228a32da443c951110e06bc67e40e393ba038a4b4c969136633aa112d15b22c102060028023010208948a6915b1ee92616002838d173507766648cd71866077467b42c7951e0b1c7c1496981de03b46694951910e34b249ecd0f0dda340a071cceb01c63242499c029004e3252497c14724011a1e3438ae29253248c99b8936923f300c4b043b187623ffc2244913920a1b2474d49058d8e1b1474c48ed866e1ad447648f3956a243a1acc359170d23b654a82a891d723ec4c7875d126d1c9610889231332098449b400b8e4a002a472cb7f0a0a2e0246fc2c9066a0b32454c6a31151155651e8b5114a20ac454d45518aaa14142a8447388e627b2112c225199d2376386870706c1236e1088b970a0a1af246cc4292135191651c8645140122a634f8abc82a7034419a815287ef0fdc39846198c322b7a35ec6bd179111ce51889f5144a269411c84728947128c941445382e618440f2435b8cf2114c1d686ab10363cb41ad487f83821b5493048758c562d0a436c9d91e85210e57f8a3104760eea408c8110a6214bc5c64811972614cc5e947ef97962e0409e8c0a877b4c1c54242238d724a348c983bd04451f868d0870d0e222cca3e1cb7f0e0e2e0a2f1c3ad0bc51ebe3838ac48f431c1c5fd473b8c461cea3c0cb1d0f5e2cb23bac70916451dc638989e68e871c4c54346298aea18a21a1c64d06851cee353852f1fb91cae2ba8a5e8cfb2f9c33e8ba88e2b2d8c915470b8e0e0bfa378ca3914621c1c51a42c79ed60b1a34ac15301460542016c44d0059196e3878bfc885f082c21743438cb6195432e834309f51a1e5e68261155519965908b508cb31b5411d86911de919164fc8261146918be4e58ba08c332e8c5c580c71549185e3898b028c072cbc5f345f18e262b122e1c18f051516763868a988b371c1c5f3455185a215422cbc5bb206a30222a8cb491699153638190868a6b2e743838ba08a432e7c3868ba28a0f2fe43868bfc89731164350852d075a3cd4573883110aa1b14440435b89721b6213cc35b04f1116e2bc845b10f513fe1a184fc893f0f7c7928f2283271a2c0c944738562180221ec5c5141d0d0e36a8342881f19b4207432b86620b4a0f9c32b03e621d21ddc92b1db20eea20ac005071a105221bca4b16762044108440f8cce19dc33a8a8c85c30b8447e43f1810e06d41f8440d94e629ac531851914ad0fc60ed873b075d0fa61f488d887db08fc13b43e991b60bd4180893a87c304c461a826687770cac789421d843a26621c3c07321c90e164b4855112f10da634486870d1629821b0c84318490d6656b8b8304c22a7a1a4c5750daa08ec9108ed2867b27044eb8395137d0c7e36a8a22863327441788ae2860f267449e8929018e25d217fca3506562c0a171c26116f90b8647988eb018e23b2163ca391ee22c1a12ac255042109661088a97056229320ecc25903b226ba133c331029d095e002840507fe311a12ac7811645090e2008a8a844f2c8c59d83951619088e0cd801a843b24dc19588fa84130c7c98f41f39db224aa0f6c62f0c2e070487183e11eaa19547e441a595fe0cac518418399ee36c462791c71955053604c91368283086416d40a181ca028204fc54b013d04fe3699296827b1434553410d947e2a4207dc0ed01f503760d88506816b0fb41dd40a98c1e10f2050c0850709022e170837c80fb0c4c788407597be0282018c65900622c141938ac68063196451b401996de01f200bd215002e14c42978b8e802f2e542998bd48027007c3e14007802600c405a863907d60fc41e8843900ea001c0938013023a0f341e383d107aa022c054872b002e0062052c877148501f65bc8b72809b0134388870d161d013661f8b108063004c003808b078e01341ea83d1079a07bc08e80a9014a08bc293808b00f607bc61c8b59088a049c1a58bdb02b21db47b680310046074c54e900501060374137807d1eea446c615866306e21bea06ec52117ba376a054cc3104650296119804c811748048358c34809b001c009804d024e07ba026c007079a0f44009900507aa0f1c58c872b03de293c00b811d13b600649008129009a0d2c1bd837f02b201ec19b81a3059209b43b6824f00e63db43bf859d17ba09bc30c810d043a2f02026c013000e07bc1ea83d1023a0f1c1e6872b002e2d2c00cca4f200a41ac0d18c35178e30c4165898509fd001e0098019016a001c77c91a50cc619b40528143027d001e0098019000e0134045823306720cdc06c408b8026001c05a8019009a0f548a58567078e02045518a4f003e039404580d921220a6c054408b87aa022a054cb3909fd022e00980070032013419c906b016a159c8a58081093e))) (q (q (ReplayFast.packedGroup 6 0x3bec01d892f001201d404084771ae236e4041c6e50e2902062bf857d0baa07ec041897280eb000c002838d0bf617bc09284190b7d00ee2bf857d0baa19cc001840f000a089401d800d00ea21240fd89731b46323404090d522fa466c6638c4f023e020e3728d7a810300142bf83fb0a222e245d38bad175e12245d840758afe15f42ea86730006103c0028db51b7a322423d81fa80bf15fc2be85d50ce6000c207800500a211bc23b805f1b7101462bf857d0baa000c02f8dbc80771d9c4c281fb19ed000e00185630ace146c1e985f50cda1bdc089844f0ca61f12001c0510076000a02fc5050e29016e28287c2807717d420a866d114e044c002857d0a4a00ea028c127000604ac33685f5114e044c33b857d0b06016c4d6827b00a231d428283bc80a3000c33685f5114e04ac02d857d0b0626b433b827b07aa15441a5811313a215842fd8371078e0fac1348121022624f44d5914b00a22ef412d89c50f9e33da02dc003025619b42fa88a70cee15f42bf85d50eca15441bd85250242265402d89b104f6236c2bf857d0baa26c419a83e880b726542a8837f06f615fc2be85d50eca017c056829311b501462fe867705d6054410e8cdb138a31ea001c5250a4e00142be857f0102000c094811d00ea023c328808300a2339c61981dd195a33dc20089df007a00640e9805a80a31944028408f80ea000c08e8129010214940028651011e25a405281d31e7208a40668ce71866332c04484011121033604080030252047403a8651011e01460068050814b19dc4ef827505d101464b4856f00a21e744d981a1139208a44998876811f453c0ff822c80eb000c0948995023a020429285270afa02941a5865101c601d46198cd7195a16e466783f119a501d64b485fd0bde07f4047815f0eda3db40fc807519e206a443b8029186e344c1d78cb080eb25a42f785fd03fa023c002838d0afa15fc2c186671e22062403a8183019a21dc38a87cf0c860bdc45640e38ca215f48a781f714f20d2c047856f06f61d940668293135d03362be80e3030621dc2c988c4814b000c09480810a4a149c32880a5229e192a052c5ef0bfa07f4002838d0afa15fc0fb852913960d7c19e843703b6313a001c0810a4a149c28d867702d6265409680f103b2000c0418277145a31d42b7852b0819020e002866d0bea15f41b886f9022600ee282832308de0e543e140038a4e1494040816b132a04b407881d9000a0e3433b800304ee28b484e80a518ea35c456a8c7908f62952001c51b0a4e1494040816b132a04b43d1803b000a19b42bf85810ade15442a18f6313760f04181808306c6339c6758c3318da33dc3628002810700142be857f044e10dc02689c11b6100ee11282cd03d615bc16583c9049e074c13f8feb010610ec18182330a8645e401d876d0eb2433c6758c6d19c60334648403b934a090c616803b18a108ce112866d0afe160c2c083470abe0924250801b0072090c3b68823046633ac4c284dc846708cc0af42439eda269402b8c2c84670d345a341d98c9617bc0ec8651069617f40fe808f044a26c40ee815f0ede19dc2fe85ef03fa19444d8827b011e0894002838d0cda15fc2c0856f0eca14ac11985431ec60f044d5874b07ed08ce10881130a0a1a74421888683b317f42f781fd0cee15f42c1823304ee062405281d8846717f42f781fd03d719dc2be8583030a09ec166416b8a4a149c28d866d0bea05ac0f5823306de0c4c18a83730df215bc089852b0ca244cc2068505055908ce119816b8246020429285270afa160c0b58313062a0624002838d0cda17d42be857f0c9617541b687650a521be412188e502260e54191416b81021494293816a848700140fd8db1191a313c1218cc683f715f42bf8bb5137d05ae002838d0bfa15f42f7857f0c9617540b5876503f6084411385290e1e0dac42c8bc881031494293851b0a1604ac09381210ade14ac18c808107ae08ba037c47b00dd10362be857f0baa10321ebc6770afa160c4d6827b063215fc02f8f33015a17544d583d718ea103689987cf08190f5e79c834b044a19b42fa83710df20b2408980cf229a0f5c4c2846e87af0014011800d1e8d02062b789950afa15fc325837b0baa0f5c85186770afe15f42ea89b104f61d94108837b0b060fa419a819f08e626ac04043e98afe15f42ea83e90dba261a1ebc005071a017c056814707ae131c8484319844a265433b857d0b060c644d6827b0d2e02941668d7112a21b246a646978cee15f42c189ad04f600142bf81d3059a31d452389c9033e1a5a18cc995000a19b42fa857d0afe192c2ea8765044e0c644d8805f015a423c4e3431986322afa4e8c57d0dba0c8a4e5c415000a0e342be857f15aa1b746bd801916e127261ae836319a51a5e66b800d0d2d271e37c8550937f15f42bf8bb8937719b47b1807a846b1c2450640518bf617f411a8051028a42b403d464b8afa15fc2ea87650c95064617c8190910f00142be8a6514b20e5453a41d98cee09dc84e8415000a0e346988c791a0230f456a81d91a9921264dd80048dbb0014680858b1af508a611481b9035a3452114cd5d035634a20fcc0051ada30f41148cb683af17f42f781f9000a0e342be8d751a8636f468686dd03ad190e33b857d04ea221c0fb8f11137e21243218182867b00142be833c8baf) (ReplayFast.packedGroup 6 0x2e62928113008e09040fb40478aa207e405c80470a8a034426683c50add011e023824102261494293846f00b61c2c39d859a82a70bd40f640b98226011c3d781f90a16149c29281130482011c05c82c70d0e115c2a286a9256a0e1c31740b986b2054c322867d01721cea0a9cb5f155628645d48ae30d5211642978f8f1dda24aa023c241022607e42928527160e0b3416f8335170e2f442a28153099e034435d925f008e19a433c8fc5099a0aa40788c2507860f240b48ee124490b7e51c8935151208ec2928bd10d222fac0e186270a4e2e1c30483dd08ae2354469834b0a363ef4612808f0d4243cc67481590ed61dbc3ab82df198603cc07a92e685bf1a84348827f08ae142c0788123023a048490587ff190a312440c8885055602cc8a98085096e1b342e5919e859b14941b0424183f205ae0fe8550822705ac089851b0a0a2fe20b5c1130a3605aa089c1f90a361494293850b02260b341a485051f7a15445c0861307ba2f2c580824117ca414416f4241866a0a8c92f824115050b7e1a58b810c262f2c344845711962334580893505be2a0c26c86a104760bdc92b86e701e603d444992e710f50d263818551059a044c28d81f90a4a149c303870d126a2e1416fc33505be0f745e7835709a214ac078856f24be0cf6227801685bf2a1c17b8b04859b044c0fc84670aa1099e081826706120cc4775832b2529044e2a881f90a4a044c0fe88da822714940fc851b0a4e142c16f8fbd077a1c0c3a981fd15fa186419e88a50226181c22281c30c521a2411e80c7064e0d246079235032203cc07a89e7059a40d41e9856e859b2344429868908ae14ac2a287231e9622245f4882f13de1abc24f845b05990ef62a483868693031c5178a86867b0cf451b42df8a4a1c0c37541fd82060b7a0fcc51b03f2260c0fc851b03f907e604181f9132e0d2428d8527169603e403b83e515760ef21a4c9970a361494293834916960c6418483331eae407c24e83bd8a5601d20fcc1f9075f2d2c27b436d8e1e2c8a099c71102650ba64a382e9127e250c36c89b9250107e6041851b0a1607e41b680f900ee2aec0fd436d92460d24116c525042208b41b5ca9312dd08b628d850b06663d5c24e81fa83f3020c28d85270a1608b482380f900ee0f9455d852b0e1a07740fc81c3127108b6041822d0693150c359856f078a11b2116c0830a4a149c285836b06da0d2434483af070a0b841168f57200a0c6c2958723106220d4393870d18723e5c3fb8f55112e24e4932854f20c6100c4c4838d12224054471422d923e08b429681c303f10ebe2a38387889e15ba1b6c5250e1a25c21b5c30906660dec1bc833324ee0b221b1cdad10d90a36351828c86bf1c0c39241eb970e07ac5c041119572152c19f84d3013e469408892af01ae2e42071c0e304210d362959328869324b448d80c712b10d1e3898b5c868b1dd4108433d9436280c06389fa80d70ccc03543199276266c4b980c7124d0c0e5108bf704322cd2175c9630a5a25e2174c9471232063c47741db8e1e09520c4c1db03110b8e28285068117022c1bf42cd8af61ce2156c57703863b52001c00315ed0a86001838684f7000c8d641e78006079a13bc003217503fe00180fe84eb000c247426980061b6a130c00323290966001911484af000c2c74251800619ea121c1c31fa108d63ad89808467303449f422d8e1a24e2115c90b121a240c1fe88e88307060c108422987020eca113c67f0d122f3a112c71114a5087634086e683ff201422441fd92fe1c344c040759306264c4cb807512f625944cd83df091107760ee88f083f725fc108897712c212e44c741f98d9e1c345ac8c3912f2219c4c8407580ea265a0fbc6bd042107ae3868b84835306a44c041dd91fa23e447b84b911e9002e887800a83af075c0edc23512961c144cd41d9933a25d426c897c83af06244cf41a9931225641a28978834327fc5fd4189933a1c3c4a74185920a244c757418397f22ac41308aea82532cd43898bfa814b1aac0944083814a020a0b5c70d0e062ff2094c5e31061044e3868ac68213405460740e395520b8c57040cd84220acc12c40b9865a2a3a056d24d042102a65c284451745029628289970e0e266a047cc2524662f42041c99d1242267a03ac965088a256a02fc68f0691014634e88a880771a3405440198d1e0942006c52d15cd00260d880b8800b1a34537400380120f4400483c70ca201440018005071a10440068cf719ce0ffc2bf857d00322dc41508b76801b000c2b6800d0ca201440018005001219d42be857f0cce00ec23a84e3093601d402f825707fe04946d880831ad9017e002838d0006104426b866d0afe016c0898f63000e2d5c02f8b6916ee18ac5b2403b8ca200240288003000a0e342088075007636c41ff85d700b6044c040c543000d017e002857d0afe0ffc02f8b7116ee202415087df087e368a03ac0030211014600180090ada000c67786511b7a00146d5800d004619b42fa86770afa15fc2c183c700a2367c38a863f022600ac10885430df2152c363870f1ab610dc84888ed06da0dc4653819d03ae350c06f9149030a074c115405f87fe112a01dc57d0afe1c540fd85930a26143c5b3400980060424001856b0ae20f14221852b0ce6103c002866d0bea15f42bf85d500be044c2a18f630df2)) (q (ReplayFast.packedGroup 6 0x16a4419813f131617420b1c16303aa05d21f4c457038208ec31e82dd0f921f2c7cb87271da611f427d426f8d1619fc59f826e87c31514166417d82fa167a1ebc23b09b20f0622a85770d562ab21dec68d1f8e11fa1d3c575072a29c43ea404b8096208a1a3c3a716120d1c5ad43a7874e254a036c06d0ae10e9e1d3823516c10e9e5ad870716b90e8e952800702650e1e2a582cc870b2adc061433b86763d7218bc5430d660c5a1b4c33501a211021acc2f503e50c5e19986fa80cb019409742f18a360c0a160c60f058101361a0804c85d714b422c84b28567141429a42738a6a2e9212ac3d520d9033656580cd05d222347618255019a0ba44468ec3070a07da066c55d200a22341748acb04e62b347618a97140a2d342ae8b430aae0844595867f019a0acc21b824513860be4363875c856708f436a80c925c6116407883ef1661033654b8a4d019a0da2139c2e9159622342ae841d070a28c457f835904220acc175827313c2269c17882db05950bae15982eb0eba0b2e8028c1484e70ba4108888d15fe10741ac823d1d8647ac5188acb0c720e1c60a86b11d9a030418b82cb04e50e1e32f859720650e1617483e686d30bdc3ae435f85f21d721aecaff15020bd44f04359973a3b0c56043498d224a22181c53d0a050bae54082ef169905065448141160e0bbc5aa42e189620942116c1c304590b1e1378a848583115c1ee8ff684df1e7c13782c114d24a9448842c184de244425082b98a960b340038210855b11440d4426f8a0a2a1a04ec6130139083e04d80d70986083a130c501016d093620d909a80e301c429b422b81be427a107c4bb04c106a6292931881870c3c0d181a9018648b20f4c3a3082506a6293830f00c648b42288413092215c20d1c24d020e3fa20c7c51f1ff1038637485508197144c81d40c78e4620bc40991e104b613ca045c61306d21b9a040c47909b901d603a82eb055a0dc41b78339066e0ccc18d81a30102155c063408185c20d2c1098303011606a4358808103160ae4063c007132e0d2410840818d6240141708633038608f410980810d46031c3da896f0562001c484822b057102060408210811718cc0e1823d0aee1ab40c78ccd03d2083c0dc879b0f321ecc7968ed7051e0ff442380e101320e1406580f11ec21d7c04587bf04de031c3db82c084df25bc2d6897083470ab419c807506660cdc17081c305d608f4109831b034609bc0d441a3866e0ce418d8333055a0bac03a81a3063240141a482c704210d2606385b68607258c063895e8347084c0d1830303520f4c923430385c2070c11e826f8c5a063c107879b1e5a0b342a38543070a0c641fe928b12bd068e0d186350d620f4c4f541e98c5a063c79741a99322031c4b64075a63a1bcc37a8349055a0bac11e837106de0ce419b833304260c6c2a1807511f625dc4b081c30c661abc0d488f3199a1ed44c7818b249e491a0d4d0e90a4a0c0a03ac52b042608bc00390e9026615c422183d308a20f141e58a0925c221c403a826f142a191c4398f2d167e07a417b870d03510d2619c833705d60ab41b8836f05d2084c47d8f630ce21ac44c78ccd203623ca18ec54326290c1e3b191b486071a6498d42eb866e0ce417589230e1a2492175c339066e249a174c5570a8e0b7e00382cc8573401431a84bc855b0ab419c833305710b36099856a858f150c03680070ae10ae649c870d126d0ab619c833312750a8e0998568845b1aac11642799eaa17aa120c6d50cc108fe23586b5066e10c4966823f0586480413c41fb83f6149413342358a960f942ef404d809a3bea119c105074d08b61d685770daa11641ef8879232e43cc3fe842f0bb108ae87b89548433189443241fb88ce0c2408183e083bb1bc428282b8831311342fc85f30a4e3d241e18fd50a9217fa045c23512d501262858049011603e428d81330ac2001c80281fa81170624036c04901060f94035c56102650126099806b0a4a01b428d8561200a159c28580490872022c3878981124a25c44bc82eb03b9022e4a082e9128901b60eb806b8266158410c808300d6410c03682c9045e022a10cc1330a4a08641af83068433001c11689228093012403d400d875a00320eec1dd046626442e18f4283db08e417e849483d308ac483414199ea2b4c17e8a44826707e40238ab9009b152c28d85df009a050459a8bf715664014510830317e604440998aec828301342ef851b0fc102e679b86410559013602685df0a9640142928527028204440fb80b90c2e17c436980c7063a2e0c51a922f18320f74304855281732aac571831d0171050608886648267050408ac35d199902e63698b5f155628645718bc307ba182410c8552809b177c292804d042204440ed404d8a4e177c2928111009a152c2ef81330e220f7436981e908ae07b42ad86270d12181c08a81c30b3a08f406380b9168907b612089fc82670134099900503d909064f880c7140d07b61ee87110d12115c30386d30f0204543868a0715322d1431381c3047a1abc77f40b98aee11a2023c51b0226011c5ff8bf70a361e82023c5510172149408980471792115c2938b7f07ba090457f8c2303f2142c19a81ed0546497c54081a501e20844348823b09f61a7492141ed8a4a044c0238bc904822bfc2938b7f18462f8c29789a30d4e1c9c451892b1461) (ReplayFast.packedGroup 6 0x74c34785850aea1b4c0b180e70fae117422f84f109d62f441ee823b05ee058416e8895038e05963fb871b080e102c39e808900ad039e46183dd1056195c5e8851102c213ec44a80f301ea1fdc203840b0112039c5ee4163818e230c023802f00aa001404b83dd1056162c0b78589004208ec0e9868f0b0a15d4369845917a21f5c2888161095e13ec44a877701e603d43fb871b080e102c39e808917b9031e023802f00aa001404b83dd1056162c0b78589004208ec0e9868f0b0a15d436984570a1a1c8c91187d701e603d406384af09521ddc160847f102a204c3fb889320ee05840448bdd11aa1ce2063c047005e015400280971056488c07a80f304761a3c2ba86d308ae1f5c391850d07ba162c0b785890042074c2c280c7058211fc40a88130fee224c83b816101122f7446a80e78e7a1f4c38d8777083e16941da40c7808e00bc11d80050b12162c04b882b0e461a3c2ba86d308ae1f5c28683dd0b0a1afc06384070fee22540b08c24818f135c1a6409784761a3c2ba86d316c2115c3eb858b0b1213a45c38b6d05ee1b9c449881308fe012e35f8b84800b00140e18a11018e20ac00281c5038e17a42ee8047047601540e9802f0d1e161402588c311822f4428882f702c222544498f970f561644131825d0722039c05b8097012a13ea05bc71d22b1012e2ba86d308ae0e54286863716f60b548f087d7077a213425486bf0ff2205c20380e90112012c26f4005808e16140028457068e02dc4478162816f001422b83470c1e0f7446088c308be1174023823b005e1a3c2ba86d31dde21945e8851105ee1e1437382dd112603d43d5877d04c606e407380b70e9a1e1c38b87350b460a041068196800b011c11d868f0aea1b4c06380050fad031e0238585108a223c0638b7b02c72f440b0c51105ee022a063cb61170e018611d82f71f6d0016023802f00c21a6c01785750da60f7430788650b42031c5e883950a1a2dec16a91e1000a213425487f9080e022431d842303fd031e30786d30aea0f74432861f008e20ac11d802f0b761a3c2c2851105ee022c27d87ed112a224c07980f51f2e1eac5bd859104c609744618bc50722039c05b85b50e9a062c0b3871680c308ec34784e916c22e1c3068b6d05ee1b9c44987ab018d01660b0873480ab00bc023868f0b0a15d4369806102ee115c02a88bf117a273456c861102e608ec17a81c102c63efc0ef81e5036e02c402f805901661cf4131863d0f161eb43d480f31f2e3bbc3eb859121c60e4c38d87350512080c0b0416385ea08ec0b984570d1e1e4c3d5831f018f09743608b848163070417a823b02e6184422b868f0e621c8439e8787015602c406381e50f261e4442087ab063e3bbc12e82dd21c61b0407a8283002608540b085910e6e0e4c38b41618b4e065a063c05f00b102ae0e082f5047605cc308868f0c7a21bc07a805880bf0bd401e83e307d101562c2806102ee115c01780470d1e0e5428680c702e60d540b082d523c20014426801d00aa205c074858d160e235411d805f109612a405540c7805e279c2e289e280c3058c0308309008e1a3c0b289d313d205d4063852b04ce239a0bac50d0c1e1b9c04e8895112603c43fb8813007505960b180610612011c0ba816517a105d60b9850d02c218dc42680f10ff2205c01d4165808e058c0178355179e17145e54163805e2e142e28b8080c3011c03089d316522f44288902f112a1e548fb8a1a80c300bc2c28729008e018445788b113d204fe28683950c1e0f7434782fd0dce027444a88931f2e1fdc4098b7b0816403c0748171007a02247c44061808e0d540b0884f0f2e47dc51c402f80c200bc5c2870d170d03de3e6895c80c303dc28680470d1e0f74030844308ae05ec26b8f790a3103de01786eb17a100be5e5802f17010196557902e805f011c50f884d102e13cc0588761108a20ac911803d072a143422b868f01d22104449851907ba0184044801d0c1e15d4369802f01ee40bc46a813f10661da403240f7943e213440b8761108a20ac911850d0d1e03a41ee8061011200745ee873d119a1cc2017c047143e213440b84f301621d84422882b244600f41ca850d08ae14641ee868f00c2022400e860f0aea1b4c017813f0ed2058c5ee873d0e8220342248423083e03dc4328779038a1c6a0b1c6d30aea115c1ee83950c1e1d8428c80470d1e14340308a1f108a21340bd88171056488c01e84f3016200bc09f87691082224c044902f00ca309426c81fe80cb20ac91183dd0da6019209fc089003a202c39f844900ae108c20f88650ef206fc38e40478b0a296c53383dd0a1a29dc22b813f0a56011c0bd806109ae4ca2032c42301ee0704432404794b604fc53384570b0a29dc307850d072a0f7445a88b70aea1b4c0b18815106213cc23f80e9244602bc04a84d701e249bc3a687510eaa1e0c41481d5080e1fd44208b7b03662a0c87084df23ba128c1c181650e2e05d401c804703a601920eac44314ce296c1ca858514ee115c2868163102a11fc26b8f79027d058e533860f0a1a0e541ee8f970fee2dec2039077036602241f5803f03aa42e40b143eb94ce16a454140e988ae14341ca84f301d211fa09fc60f14ce14341ca83dd116a22dc39185191e4e4784418882f03661fdc409840720ee13cc04480e90e5a00dc3bf886102c6)))) (q (q (ReplayFast.packedGroup 6 0x6e40d88d171af233fc14c829d05c1015e85b8cb4807700ec02b8cd4807700ec02fcd4b037201661ea8d7880af09fc613857b0af215dc2ba80571e2211d42488d6300b2345c0ca87890fba0e6a02cc299053a03fa02bc03b1a9609fc01a857b0aee093c02a8787032a345c14d8d5f06a20aec3dd876f02b1015601a876b00970f44023caf51ad500ee01a8c2705220a5414b80ff1a2e0f3413680291ac633fc1e88023034e35ac6098cd4806b309c2bd8577006a335407280ed01d6037c63b8d6f1a96326c023827f05220a5414b80ff1a2e42c401d404799aa037c64d80e518ee026c0758d4b01da35bc61385790aee15d461a820f2232128423a84911ace46fc6b1403f8852093201dc57b0aea093c136817919fd00be31186251749004e95280070025008695282b88033424c0bc40138a960e8c2b5400b85ca002a002c2d10032004c3e880050076154401088a5160d00860618021184a279c51b850f060240bc8f784aa804300bc1b381bb0be6301c5f785c50c0a15d421e8845109e00843cb81730c0a085c2d781e1060209cc0298527082d00ee00c80130fa2115c00285750da62c046118211169e28cc061860d0a1e278c0de902f112a224c2f385ab173e2b0c0c48366805f115c2ba86d30b8a00bc2ed88450e1a283c4f4402f936e2b2428780648033245400c801303fa2912009c013008d008636983df0431004e01d802f0fa2115c2c28a770aea1b4c11d802113c61c04466861105ea0704611850f0dce0194300819100c2225444981b90fae1e543d586c10506077c0098262804300bc00285270c0a08ec16785850fa229dc2c6802113d2143c37388e7111e20ac777803f01e2012c4ea8055099626a202ac2cf0636497c4d0404ba5022eac4e740218a4e181411d82cf08ae0fe42ba86d30382012c4158eef0fae438c16e831b01e200844cf805717d601542778a7b1471015e92f836080ab3c8c5d58ba48043181428786e7004222543ca84ab116501460688376809707040b98605047621143c887a91f6e226450781df04c623542e380b3016100ee01787d1000a00ec02582210ee1012e00287d1005e00ec3a180050fa200bc01d8771000a1f44017803b23f20d4c36f403b8b0a29dc1fc8a8313c61c0446688cb0c2200ec1cf821080770d3c10a81c105de08ec22b85750da6086c10f803b109610941c987ad0f5202c43ca8eef0fae02cc2298fa705ba02ac02f80f30e7a1e2c02c871a8077087c10d834f056e02c2017c02f000a1f442c28a770076183428782f30dce223c777882b1126204c031861d0a4e47cc02580af025e03c401f923f04762972025c50f08ae120c24384d7071a15ac20c852b07b23b2a01dcc230c0a2a24167802f0696050400287d10aea08ec1a5845723e62e941ef862514720c840e1820904f21962017c0050fa200bc01d8b55062a00144349248807700ec023c53b150500ee3e8860d04760bdc2c28a770a1e1b9c4478eef007e03c444a800500760c54924403fa4b6134201dc60d0aea282c2cc91f3163500be2c28a770aea24544cc899f0c0a143c17b86e7112a24042cc91f312cd008630286e711261eac44a87951f2e08ec0b981c100ca18040c8843d0c9e077c13185c70506004a00cca83044a2a22002c019000a2b9402a85590f9a25d200cc0550076011c34780210a1a115c1ca802f007e11fc26b801900961c8c29582cc80970e54418804b0fee153c611401980aa00ec0d180210a1a115c01785bb008e161400c82471fd203c4085922300962e9411182a518450066023868f0042143422b8395005e015401d803f08fe1b1461280191836011c34780210a1a115c1ca802f00aa00ec01f847f1076074c2dd88d1174604fc8368b530f9a076200cc45700421434023868f072a00bc02a803b007e121c30785750da616f4028801900ae3e5c5bd825318461edc449893080af1a3c2c28575112a1f6404582391591014604b802e807f0c3c0e5850d072a183c1ee845703a616ec34785750da620544078f970fee3f2c4158b7b20ee101c2f6922302e200f404480f100ae3fa486c873d046e19c412387eb0fae06742da8051007e025e2de86ad158500fe60e92650ba100ee0108005160e00ec40a8f970fee4994580403b8042011c22b850d00aa0014583804b244603c445c81d3117604fc5698315072a1a3c2c2848700761fd43fb8841112a00fc5bd403b8a1a00ea025c3950d1e1614418882f0e4e3e5c409889716f6121c01fc25b011500860028055005e011c56c803f0042162c2c38b87007e1a3c07b8b1305fa1b9c44987ab214e2a8419d895c807f143c5c34021800a2b6402a802f008e1a3c01088131126012c01f8b86809718345c340218d1e2e1c30680210b222104449803f8dce0bf407b8b1280432e1c30684570d1e121c23f857504b6094c373889300961eda002c02f008e1a3c27480050b12025c447802116c22e1c5b682f70dcd008604b888f101e1fcc01780050b16011c0b88589004208ec02a81d30d1e16141ee816117a2143483b84f301d2101c044825b11aa1cb47b68bdd00ae00fc92b4097805e00142c5804702de1624010805503a61614415809707ba031c46180e717a2144417b816103263e3c44a80f301ea11740b240e7818e230c023802f00aa001404b8eef0b1605bc2c480210476) (q (ReplayFast.packedGroup 6 0x11f46b9808d0002326c01a8121196a008c3a78917049e055c3b58757045609fc16440238eda1d640aa822b0696425a00cc6410b9900562bc857500120e64032840107fe30ec0938d72801333540048d6f0fba1db4025400999aa1f943aa80011936002463b809308f64552004c0230fb6335400a8cb519aa1f7c41c87dd10461db401a8009023a04646b98c3b080a02140af85150e1e138200ac7570002326c013857b0af2053404c80fb095a1c5c6bb8d670072010462d843500f100263ed80230002326c013857b0af211dc6b9811d196a026438b803d024e30ea001c03d01321c5a000c0150012006465a81390276357c6bb800118ee30d400184a1008a359a000c015003232d409b8c5b0002358c0238d6f19aa00d404487dd0eda4a9a00cc0011ac6011c6b78cd5003231dc23d8089218a464200cc0011ac6011c6b78015001215e42bb8575186a128400c8c5b0286357c0018d6704521fa43ee803b873611dc021400399aa000c04683c51ad5000e0048c35098a132425080471ade335401a8c270af615d401d824f00e6000c12c8cff04ca352c1a881b123b2057200cc009186a128402a8d770002358c0238d6f19aa008c01a8c270af615e42ba802500fe00ec1278073007e359c26484c504b2000c1328cff1a9606c400c40558002358c0238d6f002a3354004814518b601bc4d78c76808f005466a80011ac6008c0048035008e028c65a80551aee051462d802500fe010402b40558012011c66a8c3518ee035c04880011ac6022c01a85790aee15d4130847d1ae6159c6b58af5083e457c3b54047802a33540008d630aee128425f84c11aee359c11487d30e8e20f40228cb5008e316c0a18d5f00aa1bb429b40559ace107c032404780fe2362022c0011ac615dc11487d3107a005466a8035026e04e462d8d5f085201c200accd50002358c00480350aee034c00a8d6f0f4e036426084a11ace08a43f381310ed6159c02340158012034c63b80011ac600d423d80890fba1f94411875509ba46442508f3f196900061e580451a960f3400a84a119aa35ac0468009000226bc15140019ade335401a8c770002010e0998d728003007c23c8081039a208c413882500021d3c3b7873301760ad40af4015802a316c0128009186a31dc00f8cd51ad60f346b7808d008a352c01a8f7323be017a00ac0971876002461a8c7719aa35ac1e6808d008a352c02184ed1abe005402a80da802b0d4400f8009002a067468b80290356300204bc009186a35ac029809718b6028479f812c814330d44da409799aa002461a8c7701421084030c3c31acd015e2bd857901ae024438b8200808b0f3c1e18d79079a359c66a8d6f1ad600242bd85790aee15d4046804518ee30d4250803b0766093c13687e919fe1dfc0d98178808b35ac04685790aee011461d805718b6108431f83b080af455c02ac145054501160578d6b00a6011462d89b500121e9c09640458842028201dcf1108ea2b6a004c0091a2e01146b1803b035a017a01dc27f0af615dc0048d17032a15d43c78861008a358c01d8d6f079e35e436285ce808b01541498d5f0012345c01d8d6f04fe15ec2bc85770aea015c63b809b008a069c0d68cff1af2433423a839b0fc61f6c3c687e70332082c62d83c91ace0ecc25384a11aee051406a4057807635bc02a82931abe002468b827f006a15ec2bb847b01121f8c3f2878d0eaa06641058c5b23ce015a02ac0091a2e00ec6b7827f0af615dc6a581ab032a1e243ee805518ee01840448d6280c3352c0048d17035609fc2bd8577032a00ec6b7878f10c2016402fc3cf1af1015601d8d6f1a9609fc2bd85770012345c0d581950f1e218402c8d7900be011613f857b0aee002468b81950f121f743c38029007635bc01a85790aea008c390839b08ee35cc0938cd5010a30ea004c03b1ade309c2bc85770aea0a5414c829d1a96015423a800904ea358c1cd87e30fb61f7441f87e70eda01646bc804509620944230827b0792359c1d984a71aee051466a8c5b00fe1422022c03b1ade0a546a5805508ea15d42bc8299053a309c00482751ac60e6c3f1883f00b235e43ee8cff036233541e483d31ace35ac01584d48013015414d8d5f052a352c14e8299007635bc13f8c7707da00243dc885d008a358c02c8d790b2a018467f40598aee15d436581b90b9d011601d8055071a3e7a004cc7708ea352c61385790aea1d3c3bf87dd001233fc0b4827d0d26094423280450736358a022cc771ade12346b99095196a011409a40558536357c14a8d4b007635bc13f80350aee15d402a8d790d9606e42e788610f82016415f40898af215d423d839a80c3037402cc35119a9015602c80550792359a02cc3d31ad6023466a405580aa0a546a5805900bf0f3c6b14059807635bc015827f006a15e42bb8575004645a401b87bd0fe21f941d9839b09b211ec15e8c77049e3c4202ac2951a96309c03081b1036a029c67f8d2f02d20f3c2d88d6300b201541174059807635bc01a8579094203441e98d6b072e07e46b9405583ce0fcc1c4403b8076015468b829500bd015601d81ad00b100ee66a827f0af615dc01d8d17032a1e1c02a404b806a012a01dccd5052a352c14d8d5f06a200ec63b801f011200ac045c3c71acd022604480351e8d0226046806587a235aa030cc270356) (ReplayFast.packedGroup 6 0xbc46a88d300e2135c26d803f00820bb418a84ff13d203d4079860b038201fc87985790af61c5c05b87db0736000a020c0730e1a1c1c02e899f00120204022905917fe07f4583807109ae00fc5f586c90d8a1a842968fbd08b2022c60e8b3f0a4a00bc469849900be0cd40a4814703ba2b240e1804111be0dfa020c31b0696084c1b883d30f6a38d40208e4f031a01a48cc405f817e0de41bd83d305920f141e5925d0d7208bc0cd85b300be17dc1c5407180e61c1c386805d133e0024040804520b22ffc1ef8beb08b214b459f8a890d0a3ef429284750d4200bc1a58089062a0ab402f803d03ba18240e190f30aea3044349861b02fa01c2044c2cf07be235446989e90b1a182c0e090f30af215ec27f80f501e61c5c3b5883702b233b467485150aca4c9a040c0730e1a1c1c02e899f010201ac0fe88dd00321a0c004804517d62c1c49a8a8904761b54047852b0782307435c853f17fe1a8404485651fe20f3490d803d1ede11146d4886c81132ffc01f808908a23dba044cdb310d9020603987070e1a01744cf81fd160e237449a8a89047600645f586a1001201140f7850b0a4e00d428d803d17fe11142968362801301cc386870700ba267c2a48089011a07f458388dd126a2a2411d80190d0602045ff8beb08b21a847de81ef0a4e04cc01e83c70c120f741ea928d183a00240ee857709e90236383805d0e1a267c2a48525076e0f442b540898e0e0174386899f010b13941f040818e1a1c1c02e8233133d0176039801300ba150c042405d8e1a020416780890632017416640858e1a01cc4bd8081059e022418c805d124e08f435186d50a5614f42a3898312ca0f7c22c86250116264c7ab8085063601d447f808d0f621ff44428091167e1dca048c3df0d461a14158828d0d9a12b42158443007d0236039870d124e0b3c18c8ed71f560bb459f885e811718942bb85c1075a4c0444188510d8621e2044c0810daa01cc38683e5157601dc3fd80f90a7a264c4bd877312ca260c2bb869f26021a1411d845921810206039870d0102001c044838712764b2c493408980e61c3404080070d460e1c49d897b066612747ab8965132615dc1d6930110a2215c416881f011214ac29e89830da60f7c1758459220e1b0c43c80f104720b4c3b9408980e61c3416f8081a54a0c5c49d407f8aea182c0c3877b0c82210450740738aa201fc386871100e6020458b40738112154403984d3169501ce044807f0c0e1c4438686cf0aa22cb4023854b19a2027c802807301e22d1422c852d07be029427e40898aa2022455c8b4a811301fc388870d159e15440448007070e011a044c07f0e221c3454c86070d9e15442428557084e4c0c30f8635162e0c6c5038073168a021e1ef81c3017101fe2a8807f090a18d45a584d31572021c0448b511f822c82044c713245e185c60c8a35158a045416d40878aa201fc5a58ab909a6121431a85430aaa4c543328713245e185c60c8a35199a2b12042c6250d42401429585bb0d8a18fc5048ffb0756439c40e4081819a2d2a03fc551000e0e1c5a540738fc204a2038c46520ce02fc349801b08ca0e84273849680df0e041ed406593ee308a030c21103b607da02fc10124810176271800680b7284c514805987be0eb42968a7d220d015e4f3870313c9015617a8001077d014619a805080971b147504047929a2522013c027166e196c5ff404584e6010e2828520808337c43648dfe807f04cc2b8403d80b607aa01dc0490ad900e68889250806f0eb41ce83fc806b159c099403389022dea015c6d514f500a628682c0804f15340d0401da0560072012c5e50685008e337835a803f1b4c24f401da116074200cc46f0fa1002631386211455000e1e980010012007c01283cb188234dc04380191b1e3374001811b04d632ec00e8c9d01be009a00ecc2901363c44249848b04ee138c61a40039b2e34dc66e8d530006327400e811b1975007604d80eb036e021c00e857b0aee1e943b5876d0ede1e1c7b6919f13e62f746c48d0503a6446413891110045000e69b8cdd1aa603ac1b28087023632ec00191bc803333746cb81b7188215dc2ba80ed0056354c08d826b197600646cb81b7010e007442d885d10c2000c7b68037193a27cc0148f111a0a307c68e402b89ae0aac0158034804f000c1004025803e0f4401283c507963622001c027003a15ec2bc8002804b00941e58d96804b00941e5802b805631046a98d8f003a06e4077805910c200dc0428cdc804b15ec08d826b07a20dcc16283cb078a363c13f8c411b2e32ec6c4801d19ba021407691710e5e327414a8d1c803f0f2c63e4009800200241e5812518f9002600083cb0012007c08f8cba803f337400f857b0af202540198c5f004a010496392a6806715ec2ba8cdd0066074c0f881f51a6e341402e81af218500ce0959181006500d61e28d88804742f468e400981ca3372000c0091ac60f2c0048d6300020f346b740158a92020a000ccd51ad602340048d630002326c01a81570ed61f9c03085790aee12b41d94009802a35bc2ba8579001200ea00ac0231ad6005463b80090af215d42b38d7308fa0e6a011c01518ee008c6a58cd5011a15e42ba80090732100461d839b08fa35cc0008c9b024232d48899171055e3082011ccd50af215d40048399080230ec00a8c770736))) (q (q (ReplayFast.packedGroup 6 0xc3c77e805d0666403416483788043014c088802100bb1c4402340578222263c02b8021006d015e0288f630222258400b897f00aa25dc29688fb00a60e1418789571dfa3e542e1892280ab044418b803680a70444001899680a3014419f8333006d014608880510ce241d40238021845e0082028c6b50e8a0144088800304221c3c4cb405182224194023404588b242d2021c06308a207a2020c00305c62fda01dc00304222cac38786028073018c7fa403780060022018c00311b500be22c86330a5a007c326865d043900ae4cb86cf12de24dc1b5892301f201dc55d83e5047e25844bb898f0a560f5c487402186660c4200bc10f05e100562ba86af0d1e0bea009c0391db50036384821080130ebc4cb400780060182002c6ab0019000e0398003000a004c00a84a1000e002400b89808013000c0048073000a004c47e80150c0e1b3c010892507ca4b2c55d80f90a5624e44c8896303861722010c003001201cc002801311fa189c00a84a1000e181c13f86af0042258c1ef852d0062264435886351eae03641fa831b00ea24e411e81c3005600fc221802f106220bc40085e70f6610b464b8205051d00be0048073000a004c00180150042258c296802e806314b41ef8627094200dc221806c805700540048073000a004c001802112c614b447e86270942001c303823d064e04cc01f8443005600be7d98f9512e20ab45ac402b838614b41ef8831106a20042f38f5508560b5c25686e51b6500a64238f59220d00861748004803714f41f240178a7a0b3200ac073000a004c00188fd00e600140098003002a258c2ab8978802b01cc00280130006005c19b8925001201cc0028015002e006c98190f50636189c00986070d9e000c49c8981010e264200dc073000a004c0018978802f01cc00280130006109c4bc401580e600140098003062e25e2004c00500e6000c01080031335001600180050e06005c004801517f500260398003000a1c0c00d8b0300120114311853100520bb41898315058e015c305899b005e0ca45628369005500be0e083df0da2438c9438f55113a2b72015c313058e2f9c3538359146900a600180050e06006c581854100e6000c0048045000a1c0c0158ac500522f5c5f38369010500a603980030052006422b8009008a001429883df0e06006c58180170c46228444e882d09fa266c078898d24920b1c02a80568057000c014801908ae002402280050a620f7c381801b1606005c29386230da21aa411e86ef1142227481c899b01e24be4924813100ae182c0e0805524c62bc41638c1923460c8a00dc01b00e500a615680168013005c293844d0011005e0398003007a0014381801717f600a401f82cd0a5600ac04183e10a922f9c02286a708b21cec5eb81fd08de227c5818b3f058e054c18f80570646186c1e583d31fb100ae0418073000600aa014c003000a1c0c4cd800300e600a4015c0050e0607f417f40298006001438184e517ce1cec273846e802f4c240414005800a005c29f8082802f4c340024015a4b2020a002c015007a00141568018802b005c0018c25000a00641378bfd002a14ac81b8be90a8a267200ac003000a00646128bfd002e0054303851104de1b9c447882b262a2fa419e8f94802f000c039800500322cfc1638c2506020bdc02b8b050f9a020a00ac00503520062004c0150ad900160418003184a2ff400480050e3e010a002c00300e611d40fe8b05184a2ff428784570d120024303841d0c4a0f7c01484d10dce14e407888951126223c29580170a5a1fdc40982cd0ada135c221848308fe02bc098812f06260c5402992ab000a015c40384c1077e21fc0378d9c80530f7c312800300e607f45828c250a1e115c30382ed05f20bdc02b82c7146e070c014803d24920724078872b181d00a60e183df0c4a000c612850f0c0e1b3c22283a7247a303a004c0730006309430388cf11a20d2c28581130a4e00d429284d7007a006411384570012011405486250052303c00d8b05146e070c01582f905ee015c1639015071a2bec2a7402b88ae0f7426880cb01ea03cc44a88930fee192440984090af215ec6728483258e1472004c0730012006e0fe80828013000c00d82c70012107403985250032115c293803d07ba3094113811309ae01ac28586070d9e233c4688b0505ee1344065899d01ea03cc449888f1026206c7778a3708fe418c0e1802b071e0c6c01891d30af6195438c814f00a21fa40628bb717d1006e03980030a4a006422b8c25044e149c01e811309ae01ac01a850b0d9e0c4c00d8c1b04aa2fa401d83cd03f626345828ac7006208f435781910d6e042402b401b80e60c4c00480030a4a006422b8527007a0f7461282270c0e1b3c2bb862100362c144ce898d158e28dc356823d09e9006e0398003184a181c367906105a647f47f38ac7146e0c6c48e8056801301cc00185250032115c61282270a4e00f408984d70a1603c4091811d027a02749118c0f105e204c23f838d00120b1c80a805705f22c140fe810b020e0ea4024817f016a006a004c0730006309408982f7160a07f4272804880071c1c386805d133e0214386805d00e61c1c4cf8081167e149454481fd160e08ec0f780730e0e1c3402e899f00120204022905917fe0f7c0fe8b0717d611642968b3f15121a147de84750d42) (ReplayFast.packedGroup 6 0x416400d827f0e4a00dc0058027005614f457c83d90a2e0c0c078801b006a1ac4431800f00620bb449b8957131e23ec11e861323f500c60058c2f0062238449b898f11f60aac1af402b8a2e0c0c05e84630232126a013c00b042219fc00d827f000e009c071870f164608d40154027804e00ce0058211000e0db2013c007002e006200dc01b1562009c01c8040804f006c5588027000a0d044bf401b80664164019801b124600fc0eb4045803a261a01fc6b5006b14f446b90e88067006c0038aa90066001c5e591cb000e25ba019c0070689006e0198923003600f44cc4033800e00cc82c8aa880674164019403186fe00c41bc401384221c3c0054007806a154401b8013157211d40034033866a00cc29f8105029e4b14082831500fa013a01ac03f03fa002c2828475261208d45cb8b01046a24d4541823b00160bdc19a82110d121b3c5fc8457008a149c035803502662e0404e8357019603c4449925f02a2053c82e8015019e0f1c60b83b91e7a4bda022c335042208d4005804501e2497c5f286a1092a14ac0f74045846a002c04e830b17022eac5cf403f807e004c041403f80161a2423a82110056020a01ec505001500767dd852309ce0f4c2b84015902248445cf400b8016139400583e1132d002e0058ac1002a308c0028341132d0056070899717c600fc61186a7003a062c518800b15820cd401e846715fe0694495886b113a084c76b804501e2090c00a8a80808b2f8c0058ac1066a00fc61186a7007a28c400e818b08ce2bfc43e806710d6084c02a814a806714fc019403f801600e4560401d80162b0400e8c2300730cdc002401d97c6007401e8996803b2f8c3538a3100162b0400e906105863b2457f8bc912561154056889f103612d4062829f066a265a00ec03917c61a9c3688a3100162b04540803f003a2bfc0d2892b047607cc450889f06920d7442a8bc9132e0cd41d292e104220f542dd868511021a949258b9d094a1524759401d807e002c560846723a20d9c00e85f3039e198c907403f950200e4518800b15822f8c604803f15fe119c4cb403f8d4e1b44495823b1142227c1dd8349063e03c45e4845917ee3b148da880316fd00e65f186a71462002c5608c150d72265c19a92cd1502119c57f892b047607cc44f83bb06ba03c401c866b007e302418f845908aa2fdc1838bc8807f174c92e83c3223500e65f186a71462265c0058ac1182a1ae419a92cd08ce2bfc540823b077603c4495889f103622740d286d10696231c46482a9018a0844342929b08b62f241838bf708b203d407988790af6056c66c401d80162b0419782471ebe4202006c5752565002e01c899700160444611400b8072265c0818be3007e2fdc29784590da21abc13f8a310c620cb4377889f001a1f34198832b061229b412582e700162a0433582370be60a14604801d1116014c60a400d801a2d3201fc6d100720b3c4cb8be30d5e03f444d853f221611c45a68a3116fe0c3c3a48631064a278411889a7173a22840de8d45246100f6297853317ee08cc5ce403984fe01644cb8235132e03345ce8aff17c62d342a58a3105b20b2a019c10502a100c6117804500ea0dbc1b880570006141401f84d709ce00640188c0b0096236c19a86ff07da05b405784e5079a012401c803d0a2600ca025c4d7000647f4078810f070a1fbc0204031a2060604018403f8006084402b836f06e204cc01f83d3030a1b94143804b1d3d015e02b807500062b0419a808280af01d4041827f00ea0cc402d404580ea015c1988335008a016e001805980ca0842022c057066a0cc403a836f06361b3c00188db03ba14141088b01158611d482c826f00b22a0c0869063207a0ac402080010f8e1eac3d9887b008a097a02cc0030a0a1b943718b0109962a0a02bc0750105015614a837c80a70d245e4404f8a36496492a4045808a0a32011c31d010500860018960802f0ccc002401585860dd2008c0511ec5003e03a8005884e12740028ab90a961bec1668695255e01e40a7800f09850016001899700420a9c29e8003002625fc01086b51eae005c12482a700d614f48d985ed0006109c24e8117000a0044221804f008d0046078861f00462582002c01700420a9c29e8f57084e127400880f100a601ac8d9861f002a000c002803f088601540cf820680ab016c50e4023931e01644bb400589ae263c4b0800512ed005e24e84271eae000c01091b3054e1ad429e806b00a641f400a861f0dae005c4bf88fb040e062c4c7897712c20a2c79140178a561b844bf89370d9e23ec4c7896112ee070c2bb83df002e1dec48780230541011e023897e80a7127403d40478a22255a010cf5700060054009803712460df41bd82ab05da23aa00ac003002612747ab8427002a248c8d982a70c3e14ac29e893711f6265c4bf898f12c225dc00b890f0ff600da00bc2f70d1608ec11640158006004c7ab8427093a265c02480150426265c367827f125224dc47d897f131e25840e182db07be1b8c79b40158a7a1bec37e866f0ae5004e02980511ec6044400b86d700aa008431a900520e60fd4295804700ae25fc4918013061a09a492890f704ae0ea406081e2802725dc357845912c21b3c48782fd0d1607b46d2896f12ae0e1400988e1002a261a02bc11100a2008431a88208043014c08880570042)) (q (ReplayFast.packedGroup 4 0x2c8a006c009001a152c2a8400d9156149400482cd0ada135c2218211001e002c2a8803b0e1e401443a40098012003401e823513c6001c11a8bcb001e002c29287cd00860c545808b810c26144451986330386000400f80128003001c5e5800b0aea000460582f7048a2a0a006c009001e0f7c2748007001625bc470800d126e00f447d899903860c74002897706360cdc2968923005203c4292804312ae011c57486130f0a243a006c00b002e009a004c009001a002c1f38a04802722ac5f2400d801200f447d823514650026003800b001225bc01982350a0a2f2a004c01d001a002401e85e1001e00142a5900500761494026856d09ae110c315801316850026004800d803a00340418211003a00344bb86a1037a18cc0058615001e0f7c2748005002e0cdc49b892305f209040178575008a011a006c00b042219fc20e800f09d208d400a803d17ca11643508525001a006c81b82f903fa2c02006c1bd0c66003c1ef800b0d9e0c140068831046e13f453680f116022ba44de401d800e0074011896e804f13e44cc401d800e22ac00e8007046a006200ec0131645006e0038bcb17020074605400f801e006c13f802703060844005870f1662001419c897e804f003c0058041002e1f82007c027001e00ac0c785508057014401a400f804e) (ReplayFast.packedGroup 3 0x60004006816b0009000600e800d0aa2002c006905f001a001c00c80050012152400582110cfe003401e8be50d4200b40078459001a233446585250696002c3678b810a220f740088a831d9203041898ae9158603c411e8433105e21ec0008ec68023144430984590d9e08ec17b86e71126116c43d857b19da4bac0124009801a00241598b9e801b0014004800b019a08d41f38b14800b0024007800700161b3c4b780210106001418e801101f243c418d8977126e248c4c7821108b208f433f88fb244e1b1c0644009801a002401b400d8012001c005800d088e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27019 : (runProg 6 (evenMask 217) (s27019,get4 s27019 0) p27019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6637 := (m.poolC false [34, 45] [48] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h15 h64 h78 h80 h87 h100 h112 h120 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u67 := (R u100 (R u68 Z163 68) 100)
  have u66 := (R u100 (R u68 Z167 68) 100)
  have u72 := (R u100 (R u68 Z170 68) 100)
  have u76 := (R u100 (R u68 Z172 68) 100)
  have u84 := (R u100 (R u68 Z173 68) 100)
  have u14 := (R u78 Z652 78)
  have u36 := (R u100 Z1818 100)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27019 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1128,(R (R Z5233 u87 87) u126 126),Z1128,Z1128⟩,⟨Z1937,(R Z5854 u124 124),Z1937,Z1937⟩,⟨(R u117 Z2751 117),Z7032,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3841,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1346,(R (R Z5413 u120 120) u126 126),Z1346,Z1346⟩,⟨Z2158,Z6142,Z2158,Z2158⟩,⟨(R u57 Z2948 57),Z7645,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4936 u15 15) u87 87),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1518,(R Z5583 u120 120),Z1518,Z1518⟩,⟨Z2342,Z6362,Z2342,Z2342⟩,(R u64 Z3265 64)⟩,⟨⟨Z908,(R (R Z5033 u15 15) u124 124),Z908,Z908⟩,⟨(R u1 Z1663 1),(R Z5704 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6578,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3491⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3725,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1197,(R (R Z5290 u87 87) u126 126),Z1197,Z1197⟩,⟨Z1984,(R (R Z5870 u120 120) u124 124),Z1984,Z1984⟩,⟨(R u53 Z2807 53),Z7161,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3884,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,Z5453,Z1389,Z1389⟩,⟨Z2189,Z6206,Z2189,Z2189⟩,⟨(R u57 Z3002 57),Z7728,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4960 u15 15),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1557,Z5612,Z1557,Z1557⟩,⟨(R u78 Z2383 78),Z6422,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3327⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5058 u87 87),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1746,(R (R Z5750 u124 124) u126 126),Z1746,Z1746⟩,⟨Z2618,Z6642,Z2618,Z2618⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3757,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1268 121),Z5327,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2029,Z5997,Z2029,Z2029⟩,⟨(R u64 Z2877 64),Z7386,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u78 Z485 78),Z4585,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1420,(R (R Z5504 u120 120) u126 126),Z1420,Z1420⟩,⟨Z2224,Z6270,Z2224,Z2224⟩,⟨Z3061,Z7844,Z3061,Z3061⟩⟩,⟨⟨Z747,(R Z4981 u15 15),Z747,Z747⟩,⟨Z1598,Z5642,Z1598,Z1598⟩,⟨(R u112 Z2432 112),Z6477,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3380⟩,⟨⟨(R u53 Z1032 53),Z5117,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1817 u67 67),(R Z5780 u124 124),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2671,(R Z6716 u80 80),Z2671,Z2671⟩,Z3587⟩⟩,⟨⟨⟨(R u78 Z263 78),Z3799,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1312,Z5376,Z1312,Z1312⟩,⟨(R u121 Z2112 121),Z6070,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2929 57),Z7510,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4917 u15 15) u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1476,(R Z5547 u120 120),Z1476,Z1476⟩,⟨(R (R Z2268 u36 36) u48 48),(R Z6321 u80 80),(R (R Z2268 u36 36) u48 48),(R (R Z2268 u36 36) u48 48)⟩,(R u64 Z3172 64)⟩,⟨⟨(R u1 Z814 1),(R (R Z5008 u15 15) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u64 Z1621 64),Z5671,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u112 Z2481 112),Z6534,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3430⟩,⟨⟨Z1099,(R (R Z5188 u120 120) u126 126),Z1099,Z1099⟩,⟨(R u53 Z1887 53),(R (R Z5811 u120 120) u124 124),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2728 53),(R Z6934 u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3691,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1138,(R (R Z5245 u87 87) u126 126),Z1138,Z1138⟩,⟨Z1948,(R (R Z5858 u120 120) u126 126),Z1948,Z1948⟩,⟨(R u53 Z2756 53),(R Z7076 u80 80),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3861,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1359,(R Z5417 u126 126),Z1359,Z1359⟩,⟨Z2162,Z6154,Z2162,Z2162⟩,⟨(R u57 Z2952 57),Z7665,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4942 u15 15),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u78 Z1529 78),Z5588,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2347,Z6374,Z2347,Z2347⟩,(R u64 Z3271 64)⟩,⟨⟨(R Z915 u66 66),(R (R Z5044 u15 15) u124 124),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u65 Z1703 65),Z5709,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2573,Z6601,Z2573,Z2573⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3732,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1207,(R (R Z5303 u87 87) u120 120),Z1207,Z1207⟩,⟨Z1995,Z5922,Z1995,Z1995⟩,⟨(R u53 Z2817 53),Z7225,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4113 u15 15) u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,(R Z5469 u120 120),Z1393,Z1393⟩,⟨Z2195,Z6222,Z2195,Z2195⟩,⟨(R u57 Z3012 57),Z7752,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4965 u15 15),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1566,Z5616,Z1566,Z1566⟩,⟨(R u78 Z2392 78),Z6442,(R u78 Z2392 78),(R u78 Z2392 78)⟩,Z3339⟩,⟨⟨(R u4 Z976 4),(R Z5072 u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1763 u66 66),(R Z5759 u126 126),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2623,Z6657,Z2623,Z2623⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3778,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1277 121),Z5342,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2055 u36 36) u48 48),Z6009,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u57 Z2914 57),(R Z7432 u80 80),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4715 u120 120) u126 126),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5508 u126 126),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2235,(R Z6294 u80 80),Z2235,Z2235⟩,(R u64 Z3071 64)⟩,⟨⟨Z751,(R (R Z4987 u15 15) u120 120),Z751,Z751⟩,⟨(R Z1604 u87 87),Z5646,(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R u112 Z2436 112),Z6486,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3386⟩,⟨⟨(R u117 Z1056 117),Z5126,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u100 (R u68 Z1854 68) 100),(R (R Z5784 u120 120) u126 126),(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨Z2681,(R Z6781 u80 80),Z2681,Z2681⟩,Z3594⟩⟩,⟨⟨⟨Z291,Z3805,Z291,Z291⟩,⟨Z1325,(R Z5387 u124 124),Z1325,Z1325⟩,⟨(R u121 Z2121 121),Z6094,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2933 121),Z7555,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4921 u15 15) u87 87),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1498,(R Z5557 u126 126),Z1498,Z1498⟩,⟨Z2295,(R Z6329 u80 80),Z2295,Z2295⟩,Z3211⟩,⟨⟨(R u65 Z840 65),(R Z5012 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u64 Z1625 64),(R Z5683 u120 120),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u112 (R Z2502 u80 80) 112),Z6542,(R u112 (R Z2502 u80 80) 112),(R u112 (R Z2502 u80 80) 112)⟩,Z3446⟩,⟨⟨Z1105,(R Z5192 u126 126),Z1105,Z1105⟩,⟨(R u117 Z1905 117),(R Z5815 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2735 53),Z6972,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3708,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1155,(R Z5257 u87 87),Z1155,Z1155⟩,⟨Z1971,(R Z5862 u126 126),Z1971,Z1971⟩,⟨(R u53 Z2760 53),Z7089,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z387,Z3875,Z387,Z387⟩,⟨Z1370,Z5430,Z1370,Z1370⟩,⟨Z2177,(R Z6174 u80 80),Z2177,Z2177⟩,⟨(R u57 Z2956 57),Z7675,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z637,(R (R Z4949 u15 15) u124 124),Z637,Z637⟩,⟨Z1537,(R Z5596 u126 126),Z1537,Z1537⟩,⟨Z2356,Z6394,Z2356,Z2356⟩,(R u64 Z3279 64)⟩,⟨⟨Z938,(R (R Z5048 u15 15) u124 124),Z938,Z938⟩,⟨Z1718,(R Z5723 u126 126),Z1718,Z1718⟩,⟨Z2585,Z6610,Z2585,Z2585⟩,Z3527⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3738,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u120 120),(R (R (R Z5308 u87 87) u120 120) u126 126),(R (R (R Z1232 u72 72) u87 87) u120 120),(R (R (R Z1232 u72 72) u87 87) u120 120)⟩,⟨Z2010,Z5966,Z2010,Z2010⟩,⟨(R u53 Z2821 53),Z7236,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z450,Z4187,Z450,Z450⟩,⟨Z1398,(R Z5484 u120 120),Z1398,Z1398⟩,⟨Z2207,Z6242,Z2207,Z2207⟩,⟨(R u121 Z3036 121),Z7764,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z4970 u15 15),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1582,(R Z5628 u120 120),Z1582,Z1582⟩,⟨Z2415,Z6454,Z2415,Z2415⟩,Z3353⟩,⟨⟨(R u4 Z984 4),(R Z5086 u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1788 u36 36),(R Z5765 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2646,Z6666,Z2646,Z2646⟩,Z3574⟩⟩,⟨⟨⟨Z225,Z3786,Z225,Z225⟩,⟨Z1294,(R Z5350 u126 126),Z1294,Z1294⟩,⟨(R u112 (R u100 Z2067 100) 112),Z6030,(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,⟨(R u57 Z2918 57),(R Z7447 u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z538,(R Z4727 u124 124),Z538,Z538⟩,⟨Z1450,(R Z5519 u126 126),Z1450,Z1450⟩,⟨Z2239,(R Z6305 u80 80),Z2239,Z2239⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z755 u80 80),(R Z4991 u15 15),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1612,(R (R Z5650 u124 124) u126 126),Z1612,Z1612⟩,⟨Z2441,Z6498,Z2441,Z2441⟩,Z3417⟩,⟨⟨(R u117 Z1069 117),(R Z5155 u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u100 (R u68 Z1862 68) 100),(R Z5788 u126 126),(R u100 (R u68 Z1862 68) 100),(R u100 (R u68 Z1862 68) 100)⟩,⟨(R Z2691 u36 36),Z6823,(R Z2691 u36 36),(R Z2691 u36 36)⟩,Z3613⟩⟩,⟨⟨⟨(R Z306 u15 15),Z3823,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1331,(R Z5404 u120 120),Z1331,Z1331⟩,⟨(R u121 Z2128 121),Z6118,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2938 121),Z7586,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z599,(R (R Z4926 u15 15) u87 87),Z599,Z599⟩,⟨Z1502,(R Z5573 u120 120),Z1502,Z1502⟩,⟨Z2308,(R Z6337 u80 80),Z2308,Z2308⟩,Z3254⟩,⟨⟨Z879,(R (R Z5018 u15 15) u124 124),Z879,Z879⟩,⟨Z1637,(R Z5694 u120 120),Z1637,Z1637⟩,⟨(R (R u112 (R Z2506 u80 80) 112) u128 128),Z6550,(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128)⟩,Z3472⟩,⟨⟨Z1116,(R Z5209 u87 87),Z1116,Z1116⟩,⟨(R u117 Z1913 117),(R Z5829 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2740 117),Z6990,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3718,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1191,(R (R Z5275 u87 87) u126 126),Z1191,Z1191⟩,⟨Z1975,(R (R Z5866 u124 124) u126 126),Z1975,Z1975⟩,⟨(R u117 Z2785 117),Z7116,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3879,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1381,(R Z5440 u124 124),Z1381,Z1381⟩,⟨Z2184,Z6186,Z2184,Z2184⟩,⟨(R (R Z2998 u124 124) u126 126),Z7692,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4953 u15 15),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1548 u126 126),(R Z5606 u126 126),(R Z1548 u126 126),(R Z1548 u126 126)⟩,⟨(R u112 Z2376 112),Z6410,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3319⟩,⟨⟨Z943,(R (R Z5053 u15 15) u120 120),Z943,Z943⟩,⟨(R Z1735 u36 36),(R Z5745 u126 126),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2608,Z6622,Z2608,Z2608⟩,Z3538⟩⟩,⟨⟨⟨Z175,Z3745,Z175,Z175⟩,⟨(R u57 Z1239 57),(R (R Z5312 u87 87) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2025,Z5982,Z2025,Z2025⟩,⟨(R u117 Z2846 117),Z7255,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z464,Z4417,Z464,Z464⟩,⟨Z1407,(R Z5497 u126 126),Z1407,Z1407⟩,⟨Z2215,Z6258,Z2215,Z2215⟩,⟨(R u121 Z3040 121),Z7800,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z743,(R (R Z4976 u15 15) u124 124),Z743,Z743⟩,⟨Z1589,Z5638,Z1589,Z1589⟩,⟨(R u112 Z2428 112),Z6462,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3372⟩,⟨⟨(R u4 Z990 4),Z5102,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u100 Z1797 100),(R Z5776 u124 124),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2665,Z6682,Z2665,Z2665⟩,Z3582⟩⟩,⟨⟨⟨(R Z250 u14 14),Z3792,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1302,(R Z5361 u126 126),Z1302,Z1302⟩,⟨(R u57 Z2095 57),Z6054,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2922 57),(R Z7477 u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z4905 u15 15),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1470,Z5531,Z1470,Z1470⟩,⟨Z2245,(R Z6313 u80 80),Z2245,Z2245⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u48 48),(R (R Z4999 u15 15) u124 124),(R (R (R Z781 u14 14) u15 15) u48 48),(R (R (R Z781 u14 14) u15 15) u48 48)⟩,⟨Z1617,(R Z5660 u124 124),Z1617,Z1617⟩,⟨Z2445,Z6514,Z2445,Z2445⟩,Z3424⟩,⟨⟨Z1088,(R Z5180 u124 124),Z1088,Z1088⟩,⟨Z1871,Z5802,Z1871,Z1871⟩,⟨(R u53 Z2723 53),Z6861,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3629⟩⟩,⟨⟨⟨(R (R (R Z330 u67 67) u72 72) u87 87),Z3835,(R (R (R Z330 u67 67) u72 72) u87 87),(R (R (R Z330 u67 67) u72 72) u87 87)⟩,⟨Z1338,(R Z5408 u120 120),Z1338,Z1338⟩,⟨Z2149,Z6130,Z2149,Z2149⟩,⟨(R u121 Z2944 121),Z7633,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4932 u15 15) u87 87),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1509,(R Z5578 u124 124),Z1509,Z1509⟩,⟨Z2319,Z6350,Z2319,Z2319⟩,(R Z3259 u128 128)⟩,⟨⟨Z888,(R (R Z5026 u15 15) u124 124),Z888,Z888⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5699 u124 124),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6561,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3481⟩,⟨⟨Z1124,(R (R Z5220 u87 87) u126 126),Z1124,Z1124⟩,⟨Z1924,(R Z5834 u120 120),Z1924,Z1924⟩,⟨(R u117 Z2745 117),Z7010,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3686,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1134,(R Z5234 u87 87),Z1134,Z1134⟩,⟨Z1939,(R Z5855 u126 126),Z1939,Z1939⟩,⟨(R u117 Z2752 117),(R Z7038 u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3854,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1348,(R Z5414 u120 120),Z1348,Z1348⟩,⟨Z2159,Z6146,Z2159,Z2159⟩,⟨(R u57 Z2949 57),Z7646,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4937 u15 15),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1523 u14 14),(R (R Z5584 u124 124) u126 126),(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨Z2344,Z6366,Z2344,Z2344⟩,(R u64 Z3266 64)⟩,⟨⟨(R (R Z911 u66 66) u84 84),(R (R Z5034 u15 15) u126 126),(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨Z1680,(R (R Z5705 u124 124) u126 126),Z1680,Z1680⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6582,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3726,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1198,(R Z5298 u87 87),Z1198,Z1198⟩,⟨Z1985,(R (R Z5871 u120 120) u126 126),Z1985,Z1985⟩,⟨(R u53 Z2808 53),(R Z7191 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3885,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,(R Z5462 u126 126),Z1390,Z1390⟩,⟨Z2190,Z6210,Z2190,Z2190⟩,⟨(R u57 Z3003 57),Z7746,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z688 78),(R (R Z4962 u15 15) u120 120),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1558,(R Z5613 u120 120),Z1558,Z1558⟩,⟨(R u112 Z2385 112),Z6426,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3331⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5059 u87 87),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u100 Z1749 100),(R Z5751 u124 124),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2620,Z6646,Z2620,Z2620⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3763,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1270 121),(R Z5338 u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2030,Z5998,Z2030,Z2030⟩,⟨Z2878,(R Z7423 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R (R Z490 u66 66) u76 76),Z4587,(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,⟨Z1421,(R Z5505 u120 120),Z1421,Z1421⟩,⟨Z2225,Z6273,Z2225,Z2225⟩,(R u64 Z3064 64)⟩,⟨⟨Z748,(R Z4982 u15 15),Z748,Z748⟩,⟨(R Z1600 u87 87),(R Z5643 u120 120),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u112 Z2433 112),Z6478,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3382⟩,⟨⟨(R u53 Z1038 53),(R Z5123 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u100 (R u68 Z1848 68) 100),(R Z5781 u126 126),(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨Z2673,Z6719,Z2673,Z2673⟩,Z3589⟩⟩,⟨⟨⟨(R u78 Z274 78),Z3800,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1313,(R Z5379 u124 124),Z1313,Z1313⟩,⟨(R u121 Z2115 121),Z6074,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2930 121),Z7516,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4918 u15 15) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1495,(R Z5549 u126 126),Z1495,Z1495⟩,⟨(R u112 Z2269 112),(R Z6322 u80 80),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u64 Z3173 64)⟩,⟨⟨(R u1 Z817 1),(R (R Z5009 u15 15) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u64 Z1622 64),Z5675,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u112 Z2482 112),Z6537,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3441⟩,⟨⟨Z1100,(R Z5189 u120 120),Z1100,Z1100⟩,⟨(R u53 Z1891 53),(R (R Z5812 u120 120) u126 126),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2729 53),(R Z6940 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3692,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1146,(R Z5246 u87 87),Z1146,Z1146⟩,⟨Z1949,(R Z5859 u120 120),Z1949,Z1949⟩,⟨(R u53 Z2757 53),(R Z7080 u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3866,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1363,Z5418,Z1363,Z1363⟩,⟨Z2166,Z6158,Z2166,Z2166⟩,⟨(R u57 Z2953 57),Z7667,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4943 u15 15),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1531,Z5590,Z1531,Z1531⟩,⟨Z2348,Z6378,Z2348,Z2348⟩,(R u64 Z3273 64)⟩,⟨⟨Z917,(R (R Z5045 u15 15) u126 126),Z917,Z917⟩,⟨Z1706,Z5716,Z1706,Z1706⟩,⟨Z2576,Z6602,Z2576,Z2576⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3733,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1208,(R (R Z5305 u87 87) u126 126),Z1208,Z1208⟩,⟨Z1998,Z5954,Z1998,Z1998⟩,⟨(R u53 Z2818 53),Z7227,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4115 u15 15) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1394,(R Z5471 u126 126),Z1394,Z1394⟩,⟨Z2196,Z6226,Z2196,Z2196⟩,⟨(R u57 Z3013 57),Z7756,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4966 u15 15),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1568,(R Z5621 u120 120),Z1568,Z1568⟩,⟨Z2401,Z6449,Z2401,Z2401⟩,Z3341⟩,⟨⟨(R u4 Z978 4),Z5074,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1765,Z5762,Z1765,Z1765⟩,⟨Z2634,Z6658,Z2634,Z2634⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3780,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1279 121),Z5346,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2056 u36 36) u48 48),Z6010,(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R u57 Z2915 57),(R Z7434 u80 80),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4717 u120 120),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5512,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2236,(R Z6298 u80 80),Z2236,Z2236⟩,Z3072⟩,⟨⟨(R Z752 u80 80),(R (R Z4988 u15 15) u124 124),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1606,(R (R Z5647 u120 120) u124 124),Z1606,Z1606⟩,⟨(R u112 Z2437 112),Z6493,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3390⟩,⟨⟨(R u117 Z1058 117),(R Z5135 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u100 (R u68 Z1857 68) 100),(R Z5785 u120 120),(R u100 (R u68 Z1857 68) 100),(R u100 (R u68 Z1857 68) 100)⟩,⟨Z2684,(R Z6787 u80 80),Z2684,Z2684⟩,Z3595⟩⟩,⟨⟨⟨Z297,Z3806,Z297,Z297⟩,⟨Z1326,(R Z5394 u124 124),Z1326,Z1326⟩,⟨(R u121 Z2123 121),Z6102,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2934 121),Z7567,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4922 u15 15) u87 87),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1499,(R Z5562 u120 120),Z1499,Z1499⟩,⟨Z2296,(R Z6330 u80 80),Z2296,Z2296⟩,(R u64 Z3217 64)⟩,⟨⟨(R u65 Z845 65),(R Z5013 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u64 Z1626 64),(R Z5684 u124 124),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6545,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,Z3469⟩,⟨⟨Z1113,(R Z5202 u87 87),Z1113,Z1113⟩,⟨(R u117 Z1907 117),(R Z5816 u126 126),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2736 53),Z6976,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3710,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1182,(R (R Z5264 u87 87) u120 120),Z1182,Z1182⟩,⟨Z1972,(R (R Z5863 u120 120) u124 124),Z1972,Z1972⟩,⟨(R u53 Z2761 53),Z7107,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3876,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1373,Z5434,Z1373,Z1373⟩,⟨Z2178,Z6178,Z2178,Z2178⟩,⟨(R u121 Z2980 121),Z7676,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z639,(R (R Z4950 u15 15) u126 126),Z639,Z639⟩,⟨(R u78 Z1538 78),Z5597,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2365,Z6402,Z2365,Z2365⟩,(R u64 Z3282 64)⟩,⟨⟨Z940,(R (R Z5049 u15 15) u126 126),Z940,Z940⟩,⟨Z1720,(R Z5728 u120 120),Z1720,Z1720⟩,⟨Z2601,Z6614,Z2601,Z2601⟩,Z3530⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3739,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R (R Z5309 u87 87) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120)⟩,⟨Z2012,(R Z5970 u80 80),Z2012,Z2012⟩,⟨(R u53 Z2822 53),Z7242,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z456,(R Z4251 u87 87),Z456,Z456⟩,⟨Z1401,(R Z5486 u126 126),Z1401,Z1401⟩,⟨Z2210,Z6246,Z2210,Z2210⟩,⟨(R u121 Z3037 121),Z7788,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4971 u15 15),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1583,(R Z5629 u124 124),Z1583,Z1583⟩,⟨Z2418,Z6457,Z2418,Z2418⟩,Z3355⟩,⟨⟨(R u4 Z986 4),Z5087,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1789 u36 36),(R Z5766 u126 126),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2660,Z6673,Z2660,Z2660⟩,Z3575⟩⟩,⟨⟨⟨Z228,Z3787,Z228,Z228⟩,⟨Z1296,Z5351,Z1296,Z1296⟩,⟨Z2083,(R Z6042 u80 80),Z2083,Z2083⟩,⟨(R u57 Z2919 57),(R Z7451 u80 80),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4729 u126 126),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1453,Z5520,Z1453,Z1453⟩,⟨Z2240,(R Z6306 u80 80),Z2240,Z2240⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z756 u80 80),(R Z4992 u15 15),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u64 Z1613 64),(R Z5651 u124 124),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2442,Z6501,Z2442,Z2442⟩,Z3418⟩,⟨⟨Z1076,Z5156,Z1076,Z1076⟩,⟨(R u100 (R u68 Z1863 68) 100),(R Z5792 u120 120),(R u100 (R u68 Z1863 68) 100),(R u100 (R u68 Z1863 68) 100)⟩,⟨(R u100 Z2695 100),Z6827,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3620⟩⟩,⟨⟨⟨Z322,Z3828,Z322,Z322⟩,⟨Z1335,(R Z5405 u124 124),Z1335,Z1335⟩,⟨Z2131,Z6122,Z2131,Z2131⟩,⟨(R u121 Z2939 121),Z7593,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z618,(R (R Z4927 u15 15) u87 87),Z618,Z618⟩,⟨Z1504,(R Z5575 u126 126),Z1504,Z1504⟩,⟨Z2310,(R Z6338 u80 80),Z2310,Z2310⟩,Z3256⟩,⟨⟨Z882,(R (R Z5019 u15 15) u126 126),Z882,Z882⟩,⟨Z1643,(R Z5695 u124 124),Z1643,Z1643⟩,⟨Z2507,Z6553,Z2507,Z2507⟩,Z3473⟩,⟨⟨Z1118,(R Z5217 u87 87),Z1118,Z1118⟩,⟨(R u117 Z1914 117),(R Z5830 u126 126),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2741 117),Z6995,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3719,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1193,(R Z5276 u87 87),Z1193,Z1193⟩,⟨Z1976,(R Z5867 u124 124),Z1976,Z1976⟩,⟨(R u117 Z2786 117),Z7122,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3881,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,(R Z5441 u126 126),Z1384,Z1384⟩,⟨Z2185,Z6193,Z2185,Z2185⟩,⟨Z2999,Z7695,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z684 78),(R Z4954 u15 15),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1553,Z5607,Z1553,Z1553⟩,⟨(R u112 (R u78 Z2378 78) 112),Z6414,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,Z3321⟩,⟨⟨Z958,(R (R (R Z5054 u15 15) u124 124) u126 126),Z958,Z958⟩,⟨(R Z1736 u36 36),(R (R Z5747 u120 120) u124 124),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2609,Z6634,Z2609,Z2609⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3750,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1242 57),Z5314,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2026,Z5989,Z2026,Z2026⟩,⟨Z2865,Z7337,Z2865,Z2865⟩⟩,⟨⟨(R Z466 u14 14),Z4419,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1415,Z5498,Z1415,Z1415⟩,⟨Z2219,Z6261,Z2219,Z2219⟩,⟨(R u121 Z3041 121),Z7805,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z744,(R (R Z4977 u15 15) u126 126),Z744,Z744⟩,⟨Z1591,(R Z5639 u120 120),Z1591,Z1591⟩,⟨(R u112 Z2429 112),Z6466,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3373⟩,⟨⟨Z1023,(R Z5113 u126 126),Z1023,Z1023⟩,⟨Z1802,(R Z5777 u126 126),Z1802,Z1802⟩,⟨Z2666,Z6690,Z2666,Z2666⟩,Z3583⟩⟩,⟨⟨⟨Z251,Z3793,Z251,Z251⟩,⟨Z1305,Z5362,Z1305,Z1305⟩,⟨(R u57 Z2097 57),Z6061,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2926 57),Z7495,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z545 u67 67),(R Z4907 u15 15),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1471,(R Z5538 u120 120),Z1471,Z1471⟩,⟨Z2252,(R Z6314 u80 80),Z2252,Z2252⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u48 48),(R (R Z5000 u15 15) u126 126),(R (R (R Z782 u14 14) u15 15) u48 48),(R (R (R Z782 u14 14) u15 15) u48 48)⟩,⟨Z1618,(R Z5668 u120 120),Z1618,Z1618⟩,⟨Z2446,Z6518,Z2446,Z2446⟩,Z3425⟩,⟨⟨Z1090,(R Z5181 u126 126),Z1090,Z1090⟩,⟨(R u53 Z1874 53),(R Z5804 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2724 53),Z6872,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3632⟩⟩,⟨⟨⟨(R (R (R Z332 u67 67) u72 72) u87 87),Z3837,(R (R (R Z332 u67 67) u72 72) u87 87),(R (R (R Z332 u67 67) u72 72) u87 87)⟩,⟨Z1339,(R Z5409 u124 124),Z1339,Z1339⟩,⟨Z2151,Z6134,Z2151,Z2151⟩,⟨(R u121 Z2945 121),Z7637,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R (R Z4933 u15 15) u87 87) u120 120),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1511,(R Z5579 u126 126),Z1511,Z1511⟩,⟨Z2320,Z6354,Z2320,Z2320⟩,(R Z3260 u128 128)⟩,⟨⟨Z895,(R (R Z5027 u15 15) u126 126),Z895,Z895⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5700 u126 126),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6562,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3483⟩,⟨⟨Z1125,(R Z5221 u87 87),Z1125,Z1125⟩,⟨Z1929,(R (R Z5835 u124 124) u126 126),Z1929,Z1929⟩,⟨(R u117 Z2747 117),Z7013,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3689,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1135,(R (R Z5243 u87 87) u120 120),Z1135,Z1135⟩,⟨Z1942,Z5856,Z1942,Z1942⟩,⟨(R u53 Z2754 53),Z7042,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3859,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1349,(R (R Z5415 u124 124) u126 126),Z1349,Z1349⟩,⟨Z2160,Z6149,Z2160,Z2160⟩,⟨(R u57 Z2950 57),Z7650,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4938 u15 15),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1527,(R Z5585 u124 124),Z1527,Z1527⟩,⟨Z2345,Z6369,Z2345,Z2345⟩,(R u64 Z3268 64)⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R Z5042 u15 15),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u65 Z1689 65),(R Z5706 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z6589,Z2560,Z2560⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3727,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1202,(R (R Z5299 u87 87) u120 120),Z1202,Z1202⟩,⟨Z1986,(R (R Z5872 u124 124) u126 126),Z1986,Z1986⟩,⟨(R u53 Z2809 53),Z7213,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3886,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,Z5463,Z1391,Z1391⟩,⟨Z2191,Z6214,Z2191,Z2191⟩,⟨(R u57 Z3010 57),Z7748,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4963 u15 15) u124 124),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1562,(R Z5614 u124 124),Z1562,Z1562⟩,⟨(R u112 (R u78 Z2387 78) 112),Z6430,(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,Z3335⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5069 u87 87) u120 120),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u100 Z1752 100),(R Z5752 u126 126),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2621,Z6653,Z2621,Z2621⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3775,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1271 121),Z5339,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2033,Z6002,Z2033,Z2033⟩,⟨(R u64 Z2879 64),(R Z7424 u80 80),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z493,(R Z4679 u120 120),Z493,Z493⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5506 u124 124) u126 126),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2230,Z6282,Z2230,Z2230⟩,(R u64 Z3069 64)⟩,⟨⟨Z749,(R Z4983 u15 15),Z749,Z749⟩,⟨(R Z1601 u87 87),(R Z5644 u124 124),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u112 Z2434 112),Z6481,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3384⟩,⟨⟨(R u53 Z1041 53),(R Z5124 u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u100 (R u68 Z1851 68) 100),Z5782,(R u100 (R u68 Z1851 68) 100),(R u100 (R u68 Z1851 68) 100)⟩,⟨Z2677,Z6725,Z2677,Z2677⟩,Z3591⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u72 72),Z3801,(R (R Z277 u66 66) u72 72),(R (R Z277 u66 66) u72 72)⟩,⟨Z1317,(R Z5380 u126 126),Z1317,Z1317⟩,⟨(R u121 Z2117 121),Z6078,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2931 121),Z7520,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4919 u15 15) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1496,Z5550,Z1496,Z1496⟩,⟨(R u112 (R u100 Z2273 100) 112),(R Z6325 u80 80),(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,(R u64 Z3174 64)⟩,⟨⟨(R u1 Z819 1),(R (R Z5010 u15 15) u126 126),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1623,(R Z5676 u120 120),Z1623,Z1623⟩,⟨(R u112 Z2485 112),Z6538,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3443⟩,⟨⟨Z1101,(R (R Z5190 u124 124) u126 126),Z1101,Z1101⟩,⟨(R u117 Z1900 117),(R Z5813 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2731 53),Z6964,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1147,(R (R Z5255 u87 87) u124 124),Z1147,Z1147⟩,⟨Z1963,(R (R Z5860 u124 124) u126 126),Z1963,Z1963⟩,⟨(R u53 Z2758 53),Z7083,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3868,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1364,(R Z5428 u124 124),Z1364,Z1364⟩,⟨Z2167,Z6162,Z2167,Z2167⟩,⟨(R u57 Z2954 57),Z7671,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4947 u15 15),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u78 Z1532 78),(R Z5594 u120 120),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2353,Z6386,Z2353,Z2353⟩,(R u64 Z3275 64)⟩,⟨⟨Z922,(R Z5046 u15 15),Z922,Z922⟩,⟨Z1712,(R Z5721 u120 120),Z1712,Z1712⟩,⟨Z2581,Z6606,Z2581,Z2581⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3735,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R Z5306 u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2001,Z5958,Z2001,Z2001⟩,⟨(R u53 Z2819 53),Z7228,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z436,Z4135,Z436,Z436⟩,⟨Z1395,Z5472,Z1395,Z1395⟩,⟨Z2198,(R Z6234 u80 80),Z2198,Z2198⟩,⟨(R u57 Z3014 57),Z7757,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4967 u15 15),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1571,(R Z5622 u124 124),Z1571,Z1571⟩,⟨Z2412,Z6450,Z2412,Z2412⟩,Z3351⟩,⟨⟨(R u4 Z980 4),Z5075,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1782,Z5763,Z1782,Z1782⟩,⟨Z2635,Z6661,Z2635,Z2635⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3782,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1280 121),(R Z5348 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2058 112),Z6018,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2916 57),(R Z7438 u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z517,(R Z4719 u120 120),Z517,Z517⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z5517 u120 120),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨Z2237,(R Z6301 u80 80),Z2237,Z2237⟩,Z3076⟩,⟨⟨(R Z753 u80 80),(R (R Z4989 u15 15) u126 126),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1609,(R (R Z5648 u120 120) u126 126),Z1609,Z1609⟩,⟨Z2439,Z6494,Z2439,Z2439⟩,Z3412⟩,⟨⟨(R u117 Z1059 117),Z5137,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u100 (R u68 Z1859 68) 100),(R (R Z5786 u124 124) u126 126),(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,⟨(R Z2689 u36 36),Z6800,(R Z2689 u36 36),(R Z2689 u36 36)⟩,Z3596⟩⟩,⟨⟨⟨(R Z302 u15 15),Z3808,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1328,Z5396,Z1328,Z1328⟩,⟨(R u121 Z2125 121),(R Z6110 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2936 121),Z7574,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4923 u15 15) u87 87),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1500,(R Z5564 u126 126),Z1500,Z1500⟩,⟨Z2299,(R Z6333 u80 80),Z2299,Z2299⟩,(R u64 Z3221 64)⟩,⟨⟨Z864,(R Z5016 u15 15),Z864,Z864⟩,⟨Z1633,Z5686,Z1633,Z1633⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),Z6546,(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩,Z3470⟩,⟨⟨Z1114,(R (R Z5204 u87 87) u120 120),Z1114,Z1114⟩,⟨(R u117 Z1909 117),Z5823,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2737 117),Z6978,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3712,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1184,(R (R Z5266 u87 87) u126 126),Z1184,Z1184⟩,⟨Z1973,(R (R Z5864 u120 120) u126 126),Z1973,Z1973⟩,⟨(R u53 Z2762 53),Z7108,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3877,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,Z5438,Z1375,Z1375⟩,⟨Z2182,Z6182,Z2182,Z2182⟩,⟨(R u121 Z2981 121),Z7683,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z641,(R Z4951 u15 15),Z641,Z641⟩,⟨(R u78 Z1540 78),(R Z5604 u120 120),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R (R Z2374 u14 14) u48 48),Z6406,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,(R u64 (R Z3287 u48 48) 64)⟩,⟨⟨Z941,(R (R (R Z5051 u15 15) u120 120) u124 124),Z941,Z941⟩,⟨Z1729,(R Z5729 u124 124),Z1729,Z1729⟩,⟨Z2602,Z6618,Z2602,Z2602⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3741,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z5310 u87 87) u124 124) u126 126),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2021,Z5974,Z2021,Z2021⟩,⟨(R u117 Z2843 117),Z7246,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z461 u14 14),Z4309,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1405,Z5494,Z1405,Z1405⟩,⟨Z2212,Z6253,Z2212,Z2212⟩,⟨(R u121 Z3038 121),Z7794,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z4973 u15 15),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1585,(R Z5630 u126 126),Z1585,Z1585⟩,⟨(R (R Z2423 u15 15) u48 48),Z6458,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3357⟩,⟨⟨(R u4 Z987 4),Z5088,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1790 u36 36),Z5774,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2661,Z6674,Z2661,Z2661⟩,Z3577⟩⟩,⟨⟨⟨Z244,Z3789,Z244,Z244⟩,⟨Z1299,Z5353,Z1299,Z1299⟩,⟨(R u57 Z2086 57),Z6046,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2920 57),(R Z7468 u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z4731 u126 126),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1455,(R Z5529 u124 124),Z1455,Z1455⟩,⟨Z2241,(R Z6309 u80 80),Z2241,Z2241⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R Z779 u14 14) u15 15),(R Z4994 u15 15),(R (R Z779 u14 14) u15 15),(R (R Z779 u14 14) u15 15)⟩,⟨Z1614,(R Z5652 u126 126),Z1614,Z1614⟩,⟨Z2443,Z6502,Z2443,Z2443⟩,Z3420⟩,⟨⟨Z1082,Z5164,Z1082,Z1082⟩,⟨(R u100 (R u68 Z1864 68) 100),(R Z5793 u124 124),(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),Z6842,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩,Z3621⟩⟩,⟨⟨⟨(R (R (R Z328 u67 67) u72 72) u87 87),Z3830,(R (R (R Z328 u67 67) u72 72) u87 87),(R (R (R Z328 u67 67) u72 72) u87 87)⟩,⟨Z1336,(R Z5406 u126 126),Z1336,Z1336⟩,⟨Z2136,Z6126,Z2136,Z2136⟩,⟨(R u121 Z2942 121),Z7601,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z619,(R (R Z4928 u15 15) u87 87),Z619,Z619⟩,⟨Z1505,Z5576,Z1505,Z1505⟩,⟨Z2316,(R Z6341 u80 80),Z2316,Z2316⟩,Z3257⟩,⟨⟨Z885,(R Z5020 u15 15),Z885,Z885⟩,⟨(R Z1653 u80 80),(R Z5696 u126 126),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6554,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3475⟩,⟨⟨Z1119,(R (R Z5218 u87 87) u120 120),Z1119,Z1119⟩,⟨(R u117 Z1917 117),(R (R Z5832 u120 120) u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2742 117),Z7005,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3721,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1195,(R (R Z5281 u87 87) u120 120),Z1195,Z1195⟩,⟨Z1977,(R Z5868 u126 126),Z1977,Z1977⟩,⟨(R u117 Z2789 117),Z7131,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3882,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1387,Z5442,Z1387,Z1387⟩,⟨Z2187,Z6201,Z2187,Z2187⟩,⟨(R u57 Z3000 57),Z7721,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4957 u15 15),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1554,Z5608,Z1554,Z1554⟩,⟨Z2379,Z6417,Z2379,Z2379⟩,Z3323⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z5055 u15 15) u124 124),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R Z1738 u36 36),(R (R Z5748 u120 120) u126 126),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2610,Z6637,Z2610,Z2610⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3753,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1248 57),(R Z5325 u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2027,Z5990,Z2027,Z2027⟩,⟨(R u64 Z2868 64),Z7341,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u78 Z472 78),Z4509,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1418,Z5502,Z1418,Z1418⟩,⟨Z2220,Z6262,Z2220,Z2220⟩,⟨(R u64 Z3057 64),Z7828,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z745,(R Z4978 u15 15),Z745,Z745⟩,⟨Z1592,(R Z5640 u124 124),Z1592,Z1592⟩,⟨(R u112 Z2430 112),Z6470,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3375⟩,⟨⟨(R u53 Z1027 53),Z5114,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1803,Z5778,Z1803,Z1803⟩,⟨Z2667,Z6694,Z2667,Z2667⟩,Z3585⟩⟩,⟨⟨⟨(R Z254 u14 14),Z3794,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1310,Z5372,Z1310,Z1310⟩,⟨(R u57 Z2100 57),Z6062,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2927 57),Z7501,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4908 u15 15),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1472,(R Z5540 u126 126),Z1472,Z1472⟩,⟨(R (R Z2264 u36 36) u48 48),(R Z6317 u80 80),(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,(R u64 Z3170 64)⟩,⟨⟨(R (R Z783 u15 15) u48 48),(R Z5001 u15 15),(R (R Z783 u15 15) u48 48),(R (R Z783 u15 15) u48 48)⟩,⟨(R u64 Z1619 64),(R Z5669 u124 124),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2447,Z6526,Z2447,Z2447⟩,Z3427⟩,⟨⟨Z1093,Z5186,Z1093,Z1093⟩,⟨(R u53 Z1879 53),(R Z5808 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2725 53),Z6910,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z335 4),Z3839,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1340,Z5411,Z1340,Z1340⟩,⟨Z2154,Z6137,Z2154,Z2154⟩,⟨Z2946,Z7641,Z2946,Z2946⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R (R Z4934 u15 15) u87 87) u124 124),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1513,(R (R Z5581 u120 120) u124 124),Z1513,Z1513⟩,⟨Z2321,Z6358,Z2321,Z2321⟩,(R Z3261 u128 128)⟩,⟨⟨Z897,(R Z5028 u15 15),Z897,Z897⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5702 u120 120) u124 124),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6570,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3488⟩,⟨⟨Z1126,(R Z5222 u87 87),Z1126,Z1126⟩,⟨Z1933,(R Z5836 u124 124),Z1933,Z1933⟩,⟨(R u117 Z2748 117),Z7025,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3690,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1137,(R (R Z5244 u87 87) u124 124),Z1137,Z1137⟩,⟨Z1945,(R (R Z5857 u120 120) u124 124),Z1945,Z1945⟩,⟨(R u53 Z2755 53),(R Z7071 u80 80),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3860,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1358,(R Z5416 u124 124),Z1358,Z1358⟩,⟨Z2161,Z6150,Z2161,Z2161⟩,⟨(R u57 Z2951 57),Z7656,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4941 u15 15),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1528,(R Z5586 u126 126),Z1528,Z1528⟩,⟨Z2346,Z6370,Z2346,Z2346⟩,(R u64 Z3269 64)⟩,⟨⟨(R (R Z914 u66 66) u84 84),(R (R Z5043 u15 15) u120 120),(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨(R u65 Z1700 65),(R Z5707 u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2572,Z6594,Z2572,Z2572⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3729,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1203,(R Z5302 u87 87),Z1203,Z1203⟩,⟨Z1990,Z5914,Z1990,Z1990⟩,⟨(R u53 Z2810 53),Z7220,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3891,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,Z5465,Z1392,Z1392⟩,⟨Z2194,Z6218,Z2194,Z2194⟩,⟨(R u57 Z3011 57),Z7750,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4964 u15 15) u126 126),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1564,(R Z5615 u126 126),Z1564,Z1564⟩,⟨(R u112 (R u78 Z2389 78) 112),Z6438,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,Z3337⟩,⟨⟨(R u4 Z973 4),(R (R Z5071 u87 87) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1755,Z5753,Z1755,Z1755⟩,⟨Z2622,Z6654,Z2622,Z2622⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3776,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1274 121),Z5340,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2052 u36 36) u48 48),Z6006,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨Z2882,(R Z7428 u80 80),Z2882,Z2882⟩⟩,⟨⟨Z509,(R (R Z4713 u120 120) u126 126),Z509,Z509⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5507 u124 124),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨Z2233,Z6286,Z2233,Z2233⟩,(R u64 Z3070 64)⟩,⟨⟨Z750,(R Z4986 u15 15),Z750,Z750⟩,⟨(R Z1603 u87 87),(R Z5645 u126 126),(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨(R u112 Z2435 112),Z6482,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3385⟩,⟨⟨(R u53 Z1043 53),(R Z5125 u126 126),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u100 (R u68 Z1853 68) 100),(R (R Z5783 u120 120) u124 124),(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,⟨Z2679,Z6740,Z2679,Z2679⟩,Z3593⟩⟩,⟨⟨⟨Z281,Z3803,Z281,Z281⟩,⟨Z1322,Z5381,Z1322,Z1322⟩,⟨(R u121 Z2119 121),Z6082,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2932 121),Z7525,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4920 u15 15),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1497,(R Z5555 u120 120),Z1497,Z1497⟩,⟨(R u112 (R u100 Z2279 100) 112),(R Z6326 u80 80),(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,Z3183⟩,⟨⟨Z833,(R Z5011 u15 15),Z833,Z833⟩,⟨(R u64 Z1624 64),Z5681,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u112 Z2491 112),Z6541,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3445⟩,⟨⟨Z1103,(R Z5191 u124 124),Z1103,Z1103⟩,⟨(R u117 Z1903 117),(R (R Z5814 u124 124) u126 126),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2732 53),Z6967,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3707,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1151,(R (R Z5256 u87 87) u126 126),Z1151,Z1151⟩,⟨Z1966,(R Z5861 u124 124),Z1966,Z1966⟩,⟨(R u53 Z2759 53),Z7087,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3873,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1367,(R Z5429 u126 126),Z1367,Z1367⟩,⟨Z2171,Z6170,Z2171,Z2171⟩,⟨(R u57 Z2955 57),Z7674,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4948 u15 15) u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u78 Z1534 78),(R Z5595 u124 124),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2354,Z6390,Z2354,Z2354⟩,(R u64 Z3277 64)⟩,⟨⟨Z935,(R (R Z5047 u15 15) u120 120),Z935,Z935⟩,⟨Z1717,(R Z5722 u124 124),Z1717,Z1717⟩,⟨Z2582,Z6609,Z2582,Z2582⟩,Z3506⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3737,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R Z5307 u87 87) u120 120) u124 124),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120)⟩,⟨Z2003,Z5962,Z2003,Z2003⟩,⟨(R u53 Z2820 53),Z7232,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z440,Z4185,Z440,Z440⟩,⟨Z1396,(R Z5479 u126 126),Z1396,Z1396⟩,⟨Z2206,Z6238,Z2206,Z2206⟩,⟨(R u57 Z3015 57),Z7761,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4968 u15 15),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1580,(R Z5623 u126 126),Z1580,Z1580⟩,⟨Z2413,Z6453,Z2413,Z2413⟩,Z3352⟩,⟨⟨(R u4 Z982 4),Z5076,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1787 u36 36),(R Z5764 u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2639,Z6662,Z2639,Z2639⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3783,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1288,(R Z5349 u124 124),Z1288,Z1288⟩,⟨(R u112 (R u100 Z2061 100) 112),Z6022,(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨(R u57 Z2917 57),(R Z7442 u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z531,(R Z4725 u124 124),Z531,Z531⟩,⟨Z1447,(R Z5518 u124 124),Z1447,Z1447⟩,⟨Z2238,(R Z6302 u80 80),Z2238,Z2238⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z754 u80 80),(R Z4990 u15 15),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1611,(R Z5649 u120 120),Z1611,Z1611⟩,⟨Z2440,Z6497,Z2440,Z2440⟩,Z3413⟩,⟨⟨(R u117 Z1067 117),Z5147,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u100 (R u68 Z1860 68) 100),(R Z5787 u124 124),(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨(R Z2690 u36 36),Z6821,(R Z2690 u36 36),(R Z2690 u36 36)⟩,Z3599⟩⟩,⟨⟨⟨(R Z303 u15 15),Z3809,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1330,Z5403,Z1330,Z1330⟩,⟨(R u121 Z2126 121),Z6114,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2937 121),Z7576,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4924 u15 15) u87 87),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1501,Z5572,Z1501,Z1501⟩,⟨Z2304,(R Z6334 u80 80),Z2304,Z2304⟩,Z3237⟩,⟨⟨Z873,(R (R Z5017 u15 15) u120 120),Z873,Z873⟩,⟨Z1634,Z5693,Z1634,Z1634⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),Z6549,(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,Z3471⟩,⟨⟨Z1115,(R Z5207 u87 87),Z1115,Z1115⟩,⟨(R u117 Z1911 117),(R Z5828 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2738 117),Z6980,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3713,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1186,(R Z5267 u87 87),Z1186,Z1186⟩,⟨Z1974,(R Z5865 u120 120),Z1974,Z1974⟩,⟨(R u53 Z2763 53),Z7112,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3878,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1377,(R Z5439 u120 120),Z1377,Z1377⟩,⟨Z2183,Z6185,Z2183,Z2183⟩,⟨(R u121 Z2982 121),Z7691,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z651,(R Z4952 u15 15),Z651,Z651⟩,⟨(R u78 Z1543 78),(R Z5605 u124 124),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u112 Z2375 112),Z6409,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3317⟩,⟨⟨Z942,(R (R (R Z5052 u15 15) u120 120) u126 126),Z942,Z942⟩,⟨(R Z1734 u36 36),(R Z5730 u126 126),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2607,Z6621,Z2607,Z2607⟩,Z3534⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u36 36),Z3742,(R (R u4 Z158 4) u36 36),(R (R u4 Z158 4) u36 36)⟩,⟨Z1235,(R (R Z5311 u87 87) u124 124),Z1235,Z1235⟩,⟨Z2024,Z5978,Z2024,Z2024⟩,⟨(R u117 Z2844 117),Z7251,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z462 u14 14),Z4311,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1406,(R Z5495 u120 120),Z1406,Z1406⟩,⟨Z2213,Z6254,Z2213,Z2213⟩,⟨(R u121 Z3039 121),Z7797,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z742,(R (R Z4975 u15 15) u120 120),Z742,Z742⟩,⟨Z1586,Z5631,Z1586,Z1586⟩,⟨(R (R Z2426 u15 15) u48 48),Z6461,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z3359⟩,⟨⟨(R u4 Z989 4),Z5101,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1791,(R Z5775 u120 120),Z1791,Z1791⟩,⟨Z2663,Z6678,Z2663,Z2663⟩,Z3579⟩⟩,⟨⟨⟨(R Z249 u14 14),Z3791,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1300,(R Z5360 u124 124),Z1300,Z1300⟩,⟨(R u57 Z2089 57),Z6050,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2921 57),(R Z7476 u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4904 u15 15) u87 87),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1469,(R Z5530 u126 126),Z1469,Z1469⟩,⟨Z2242,(R Z6310 u80 80),Z2242,Z2242⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z4998 u15 15) u120 120),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u64 Z1615 64),(R Z5659 u120 120),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2444,Z6510,Z2444,Z2444⟩,Z3422⟩,⟨⟨Z1087,(R Z5179 u120 120),Z1087,Z1087⟩,⟨(R u100 Z1865 100),(R Z5794 u126 126),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u53 Z2722 53),Z6857,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3625⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u72 72),Z3833,(R (R Z329 u67 67) u72 72),(R (R Z329 u67 67) u72 72)⟩,⟨Z1337,Z5407,Z1337,Z1337⟩,⟨Z2147,Z6129,Z2147,Z2147⟩,⟨(R u121 Z2943 121),Z7621,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4929 u15 15) u87 87),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1507,(R Z5577 u120 120),Z1507,Z1507⟩,⟨Z2318,(R Z6342 u80 80),Z2318,Z2318⟩,(R Z3258 u128 128)⟩,⟨⟨Z887,(R (R Z5025 u15 15) u120 120),Z887,Z887⟩,⟨(R Z1654 u128 128),(R Z5698 u120 120),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6557,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3477⟩,⟨⟨Z1123,(R (R Z5219 u87 87) u124 124),Z1123,Z1123⟩,⟨Z1919,(R (R Z5833 u120 120) u126 126),Z1919,Z1919⟩,⟨(R u117 Z2744 117),Z7009,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3722,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1196,(R (R Z5283 u87 87) u126 126),Z1196,Z1196⟩,⟨Z1982,(R (R (R Z5869 u120 120) u124 124) u126 126),Z1982,Z1982⟩,⟨Z2806,Z7135,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z421 65),Z3883,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1388,(R Z5452 u126 126),Z1388,Z1388⟩,⟨Z2188,Z6202,Z2188,Z2188⟩,⟨(R u57 Z3001 57),Z7723,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4958 u15 15),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1555,Z5609,Z1555,Z1555⟩,⟨(R u78 Z2381 78),Z6418,(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3325⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z5056 u15 15) u126 126),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1744,(R Z5749 u120 120),Z1744,Z1744⟩,⟨Z2611,Z6638,Z2611,Z2611⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3756,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u121 Z1265 121),Z5326,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2028,Z5994,Z2028,Z2028⟩,⟨(R u64 Z2876 64),Z7381,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u78 Z473 78),Z4511,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1419,(R (R Z5503 u120 120) u124 124),Z1419,Z1419⟩,⟨Z2222,Z6266,Z2222,Z2222⟩,⟨Z3060,Z7838,Z3060,Z3060⟩⟩,⟨⟨Z746,(R Z4980 u15 15),Z746,Z746⟩,⟨Z1595,(R Z5641 u126 126),Z1595,Z1595⟩,⟨(R u112 Z2431 112),Z6474,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3376⟩,⟨⟨(R u53 Z1030 53),Z5115,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1808,(R Z5779 u120 120),Z1808,Z1808⟩,⟨Z2668,Z6702,Z2668,Z2668⟩,Z3586⟩⟩,⟨⟨⟨(R u78 Z262 78),Z3795,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1311,Z5374,Z1311,Z1311⟩,⟨(R u57 Z2102 57),Z6069,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2928 57),Z7502,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4913 u15 15),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1473,Z5541,Z1473,Z1473⟩,⟨(R (R Z2267 u36 36) u48 48),(R Z6318 u80 80),(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,(R u64 Z3171 64)⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R Z5002 u15 15),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1620,(R Z5670 u126 126),Z1620,Z1620⟩,⟨Z2453,Z6533,Z2453,Z2453⟩,Z3428⟩,⟨⟨Z1098,(R (R Z5187 u120 120) u124 124),Z1098,Z1098⟩,⟨(R u53 Z1885 53),(R Z5809 u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2726 53),Z6930,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z339 4),Z3840,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1341,(R (R Z5412 u120 120) u124 124),Z1341,Z1341⟩,⟨Z2157,Z6138,Z2157,Z2157⟩,⟨(R u57 Z2947 57),Z7644,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z626 78),(R (R (R Z4935 u15 15) u87 87) u126 126),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1515,(R (R Z5582 u120 120) u126 126),Z1515,Z1515⟩,⟨Z2334,Z6361,Z2334,Z2334⟩,Z3263⟩,⟨⟨Z899,(R (R Z5032 u15 15) u120 120),Z899,Z899⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5703 u120 120) u126 126),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6574,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3489⟩,⟨⟨Z1127,(R (R Z5232 u87 87) u124 124),Z1127,Z1127⟩,⟨Z1935,(R Z5837 u126 126),Z1935,Z1935⟩,⟨(R u117 Z2750 117),Z7029,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3683⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27019 ok27019)
