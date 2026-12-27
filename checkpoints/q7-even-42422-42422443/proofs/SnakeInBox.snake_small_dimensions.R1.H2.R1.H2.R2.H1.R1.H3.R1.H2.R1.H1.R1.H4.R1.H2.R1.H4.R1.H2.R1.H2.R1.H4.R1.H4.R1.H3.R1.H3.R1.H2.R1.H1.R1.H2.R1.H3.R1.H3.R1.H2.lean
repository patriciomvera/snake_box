import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s16293 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 139646433460324) (lf 155659) (lf 155659)) (lf 34637904994343) (lf 53332287299617) (lf 3482023)) (node (node (lf 13758505101) (lf 101165002326036) (lf 13758505101) (lf 13758505101)) (lf 104466222637226) (lf 7584194637) (lf 1089620)) (node (node (lf 12416393367) (lf 114360215797796) (lf 12416393367) (lf 12416393367)) (lf 13758980291) (lf 1024123) (lf 13690830878)) (node (lf 11476983971) (lf 65427317923927) (lf 3309873) (lf 963870384137617462))) (node (node (node (lf 7158066364012550996100) (lf 17181016076) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 8781505959783715651726) (lf 1153045214564909216) (lf 3539325)) (node (node (lf 5436088337) (lf 1153012774138593302) (lf 5436088337) (lf 5436088337)) (lf 69823216607263) (lf 16175194287) (lf 16107233392)) (node (node (lf 14698111115) (lf 17181311024) (lf 14698111115) (lf 14698111115)) (lf 1062962225558880396) (lf 141304358756543) (lf 1144031961552699422)) (node (lf 127005875364007) (lf 53332287332425) (lf 3490115) (lf 119860458373196))) (node (node (node (lf 1368199) (lf 7674566188674247294990) (lf 1368199) (lf 1368199)) (lf 92484965266054652776169490) (lf 62129454243941) (lf 117656804573214)) (node (node (lf 10134659219) (lf 1153009475872096282) (lf 10134659219) (lf 10134659219)) (lf 55531042086981) (lf 132507191877809) (lf 126452763508820)) (node (node (lf 18144022454295) (lf 17181409340) (lf 18144022454295) (lf 18144022454295)) (lf 999913480043151502) (lf 3211529) (lf 123156980039726)) (node (lf 15637749925) (lf 14899962058) (lf 3539285) (lf 126458199326806))) (node (node (node (lf 1646761) (lf 1153035863346249742) (lf 1646761) (lf 1646761)) (lf 855785096552431766) (lf 909387) (lf 102263507337268)) (node (node (lf 819738705199775878) (lf 103364830920736) (lf 819738705199775878) (lf 819738705199775878)) (lf 5436416069) (lf 8523800679) (lf 123154363023456)) (node (node (lf 34636696838159) (lf 127557308317776) (lf 34636696838159) (lf 34636696838159)) (lf 15101206673) (lf 3162391) (lf 16107044916)) (node (lf 12685025451) (lf 12913288357932668993566) (lf 3375457) (lf 1015908)))) (node (node (node (node (lf 1138821) (lf 140747555495958) (lf 1138821) (lf 1138821)) (lf 91277957943850287122169894) (lf 1585320401054597152) (lf 3473779)) (node (node (lf 9961376916589078724614) (lf 122055723565076) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 104466155389082) (lf 16175177933) (lf 14362001415)) (node (node (lf 12416458905) (lf 96768163708966) (lf 12416458905) (lf 12416458905)) (lf 1663115) (lf 208915598884972) (lf 15033171998)) (node (lf 55528894308389) (lf 103367511432038939215151126) (lf 3424567) (lf 117660227125306))) (node (node (node (lf 303109) (lf 6124994650483552600078) (lf 303109) (lf 303109)) (lf 1369121227842846736) (lf 811075) (lf 3441023)) (node (node (lf 11879456911) (lf 107762206408726) (lf 11879456911) (lf 11879456911)) (lf 140200551833775) (lf 2089199) (lf 1106044)) (node (node (lf 10805797005) (lf 118759604551736) (lf 10805797005) (lf 10805797005)) (lf 14027415695) (lf 140203706269886) (lf 123153624596510)) (node (lf 8486322024707362447494) (lf 14564384969) (lf 3342663) (lf 131955086458956))) (node (node (node (lf 1253511) (lf 91268994875406) (lf 1253511) (lf 1253511)) (lf 33538930286613) (lf 62129454227497) (lf 126452897726494)) (node (node (lf 46732801155093) (lf 8191291202118238208026) (lf 46732801155093) (lf 46732801155093)) (lf 112163609419908) (lf 141303419314353) (lf 139647037456468)) (node (node (lf 18144022421519) (lf 122058542137406) (lf 18144022421519) (lf 18144022421519)) (lf 1071978770662473870) (lf 3178765) (lf 139649654702126)) (node (lf 3154468899) (lf 122060489179290) (lf 3178841) (lf 123159932829786))) (node (node (node (lf 2885787659) (lf 127552879132686) (lf 2885787659) (lf 2885787659)) (lf 12416639145) (lf 614443) (lf 112159112134708)) (node (node (lf 963870385950048390) (lf 107762877497376) (lf 963870385950048390) (lf 963870385950048390)) (lf 13490512069) (lf 7986798647) (lf 131950456045680)) (node (node (lf 1318945) (lf 127558247841886) (lf 1318945) (lf 1318945)) (lf 132506252353737) (lf 3244315) (lf 139646433132596)) (node (lf 12685025421) (lf 15101321431) (lf 3375461) (lf 139653412798566)))) (node (node (node (node (lf 1204359) (lf 7674485122781442850828) (lf 1204359) (lf 1204359)) (lf 97318524510351) (lf 123710025113761) (lf 3187075)) (node (node (lf 1140973581) (lf 7674539171474529533974) (lf 1140973581) (lf 1140973581)) (lf 1564735) (lf 8523751535) (lf 14630838362)) (node (node (lf 50031738740763) (lf 17181229094) (lf 50031738740763) (lf 50031738740763)) (lf 12249124497688531386436) (lf 208915598770236) (lf 1015838)) (node (lf 30239724216359) (lf 122060287959238) (lf 3391803) (lf 126456320278586))) (node (node (node (lf 1351813) (lf 1153003977508569102) (lf 1351813) (lf 1351813)) (lf 16174686383) (lf 13134568226422340206628) (lf 1089543)) (node (node (lf 11879587985) (lf 8191327228716233981974) (lf 11879587985) (lf 11879587985)) (lf 139650796011694) (lf 62129856913489) (lf 17046757502)) (node (node (lf 12684845197) (lf 17181376568) (lf 12684845197) (lf 12684845197)) (lf 14966988943) (lf 141304291786976) (lf 11677368366)) (node (lf 3825606697) (lf 1008925627905540248) (lf 3178833) (lf 14630469716))) (node (node (node (lf 1253509) (lf 103363622961166) (lf 1253509) (lf 1253509)) (lf 11363464594523139899412) (lf 15638257833) (lf 837765197128482862)) (node (node (lf 1237015) (lf 1153043560733065242) (lf 1237015) (lf 1237015)) (lf 14430052551) (lf 8892402629997261095088) (lf 1035947769988956250)) (node (node (lf 52229017165839) (lf 114362363281476) (lf 52229017165839) (lf 52229017165839)) (lf 62128917192777) (lf 3162383) (lf 12482723892)) (node (lf 1433771) (lf 53332690034719) (lf 3359067) (lf 14630748250))) (node (node (node (lf 11476787339) (lf 6789077440436839301140) (lf 11476787339) (lf 11476787339)) (lf 94905178124558541550665770) (lf 1941675) (lf 12482723845)) (node (node (lf 2214797333) (lf 118757993938976) (lf 2214797333) (lf 2214797333)) (lf 15638012101) (lf 2105529) (lf 1008901980485435422)) (node (lf 1297089471455625232) (lf 6107603027) (lf 3244321) (lf 102266795671606)) (node (lf 846773498378748044) (lf 140202699612375) (lf 3506533) (lf 1144026463994871884)))) (node (node (node (node (lf 1597579) (lf 7674638245168773726220) (lf 1597579) (lf 1597579)) (lf 131404458762415) (lf 141302345441441) (lf 3416479)) (node (node (lf 2214731789) (lf 7010483406417541988374) (lf 2214731789) (lf 2214731789)) (lf 69823216705583) (lf 8523735087) (lf 1089636)) (node (node (lf 10404368998033136959498) (lf 107763951239216) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 1062963875027697860) (lf 14093884496544902398014) (lf 112158508154910)) (node (lf 100617059377319) (lf 122060220711062) (lf 3350935) (lf 963872580610719802))) (node (node (node (lf 319495) (lf 84671925010446) (lf 319495) (lf 319495)) (lf 3691421747) (lf 130857454854342) (lf 245767)) (node (node (lf 1812111379) (lf 1153043560464629782) (lf 1812111379) (lf 1812111379)) (lf 13356277955) (lf 13577312605488510795824) (lf 112159246745676)) (node (node (lf 87971266199692) (lf 114361826410556) (lf 87971266199692) (lf 87971266199692)) (lf 14966939791) (lf 3416479) (lf 112161863598126)) (node (lf 11879653543) (lf 12765696389844702937114) (lf 3375445) (lf 1015892))) (node (node (node (lf 1384593) (lf 107761669537806) (lf 1384593) (lf 1384593)) (lf 93696104730988573316399126) (lf 909421) (lf 963865986695086126)) (node (node (lf 84023517438318590189256710) (lf 96767761055776) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 15503909063) (lf 974931) (lf 123154228609120)) (node (node (lf 52228882915351) (lf 17181491270) (lf 52228882915351) (lf 52228882915351)) (lf 14027432081) (lf 3326223) (lf 14630469684)) (node (lf 11745452195) (lf 69825364451415) (lf 3490139) (lf 15033401440))) (node (node (node (lf 1155085) (lf 90169885884436) (lf 1155085) (lf 1155085)) (lf 94905178124557991190806554) (lf 130857723052202) (lf 13690830853)) (node (node (lf 5972959257) (lf 1153043561135718432) (lf 5972959257) (lf 5972959257)) (lf 8560262142083443769540) (lf 17248886969) (lf 12214255646)) (node (lf 2617548835) (lf 1531272257522515988) (lf 3457327) (lf 123157516910646)) (node (lf 1062952877562298508) (lf 1843297) (lf 3457387) (lf 1144031961553010774))))) (node (node (node (node (node (lf 548875) (lf 1144040757646032998) (lf 548875) (lf 548875)) (lf 26941189316623) (lf 1585320401457315920) (lf 3359091)) (node (node (lf 13758505101) (lf 103364025614356) (lf 13758505101) (lf 13758505101)) (lf 104466222637210) (lf 8389501029) (lf 1106004)) (node (node (lf 14563877015) (lf 127554355527716) (lf 14563877015) (lf 14563877015)) (lf 14698520779) (lf 1040507) (lf 688158)) (node (lf 93469629776035) (lf 48934106488855) (lf 3195187) (lf 1144014369366966326))) (node (node (node (lf 1089541) (lf 81373390077966) (lf 1089541) (lf 1089541)) (lf 8781505959233624260750) (lf 1153045214162190496) (lf 3359103)) (node (node (lf 5436219409) (lf 1153022669743390742) (lf 5436219409) (lf 5436219409)) (lf 105015911309487) (lf 17114718439) (lf 1015813)) (node (node (lf 14698373275) (lf 103366441533496) (lf 14698373275) (lf 14698373275)) (lf 1062963875027648652) (lf 140203773386943) (lf 1008926169741606942)) (node (lf 6715398561535624495238) (lf 53332287332377) (lf 3211591) (lf 123158993305676))) (node (node (node (lf 1630343) (lf 7969714093854136991758) (lf 1630343) (lf 1630343)) (lf 33538661834773) (lf 62129454243913) (lf 119855827861534)) (node (node (lf 10403094675) (lf 1153018271965249562) (lf 10403094675) (lf 10403094675)) (lf 918844288368394372) (lf 141303419347153) (lf 126452897726548)) (node (node (lf 18144022454287) (lf 114361960628286) (lf 18144022454287) (lf 18144022454287)) (lf 1071971074081079438) (lf 3227913) (lf 126455514972206)) (node (lf 12416589993) (lf 14899962010) (lf 3408215) (lf 131955757547606))) (node (node (node (lf 7379454317793767374980) (lf 8191327224318187470862) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 104465886920854) (lf 909355) (lf 425989)) (node (node (lf 963853893275631750) (lf 7969849211738563002400) (lf 963853893275631750) (lf 963853893275631750)) (lf 5973352521) (lf 8523800663) (lf 131950455947364)) (node (node (lf 52228882882575) (lf 17181573200) (lf 52228882882575) (lf 52228882882575)) (lf 16174948497) (lf 3227927) (lf 1015860)) (node (lf 11879669901) (lf 123710025195735) (lf 3408225) (lf 17046683748)))) (node (node (node (node (lf 1204357) (lf 140750239850558) (lf 1204357) (lf 1204357)) (lf 91277957943850287122137102) (lf 123710025179345) (lf 3506547)) (node (node (lf 11745239183) (lf 17181081620) (lf 11745239183) (lf 11745239183)) (lf 1548349) (lf 1974509) (lf 14362402902)) (node (node (lf 14563942553) (lf 101166210285606) (lf 14563942553) (lf 14563942553)) (lf 14698504387) (lf 1711436586065690684) (lf 819230)) (node (lf 10773132748219717271556) (lf 122610110881991) (lf 3227961) (lf 119859250413626))) (node (node (node (lf 565253) (lf 7010438366023221690382) (lf 565253) (lf 565253)) (lf 1369155862660448272) (lf 59930430971941) (lf 3473791)) (node (node (lf 14026940559) (lf 114359276273686) (lf 14026940559) (lf 14026940559)) (lf 105015844192430) (lf 17114718383) (lf 17046683653)) (node (node (lf 12684894363) (lf 8191327247407931654200) (lf 12684894363) (lf 12684894363)) (lf 14966988999) (lf 17249067249) (lf 1144037459110920222)) (node (lf 3825541159) (lf 14564384921) (lf 3375437) (lf 13691224140))) (node (node (node (lf 1384583) (lf 1153012773601722382) (lf 1384583) (lf 1384583)) (lf 31339638464533) (lf 16175145191) (lf 131950455947294)) (node (node (lf 10182836929063844724740) (lf 1153035864151556122) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 1630279) (lf 141303419117745) (lf 1008923973335646294)) (node (node (lf 34636831121431) (lf 17181425726) (lf 34636831121431) (lf 34636831121431)) (lf 1712209) (lf 3195149) (lf 963865986091106350)) (node (lf 3959808043) (lf 1826911) (lf 3211609) (lf 14630551642))) (node (node (node (lf 1812062219) (lf 17181032462) (lf 1812062219) (lf 1812062219)) (lf 12416639129) (lf 109412288176133264657432618) (lf 139646432870405)) (node (node (lf 1677910037) (lf 108862389141536) (lf 1677910037) (lf 1677910037)) (lf 14564270279) (lf 7986667575) (lf 139646433460231)) (node (node (lf 53328528793625) (lf 17181687902) (lf 53328528793625) (lf 53328528793625)) (lf 132506252353681) (lf 3277083) (lf 1144037459110920244)) (node (lf 15906349233) (lf 140202833862871) (lf 3391845) (lf 16107143280)))) (node (node (node (node (lf 1597575) (lf 7231790286609372577804) (lf 1597575) (lf 1597575)) (lf 105015240155303) (lf 141302345490593) (lf 3219847)) (node (node (lf 2214731791) (lf 84672461881366) (lf 2214731791) (lf 2214731791)) (lf 34638576148511) (lf 7584210991) (lf 15033475168)) (node (node (lf 50031738707987) (lf 101166881374256) (lf 50031738707987) (lf 50031738707987)) (lf 12249124497688531386380) (lf 2089087) (lf 17046683678)) (node (lf 56628540203047) (lf 122060287959190) (lf 3440955) (lf 131953878499386))) (node (node (node (lf 1613957) (lf 5903651735997144842254) (lf 1613957) (lf 1613957)) (lf 16174686377) (lf 13134568224772871192612) (lf 95666437472286)) (node (node (lf 14027071633) (lf 1153040261929697302) (lf 14027071633) (lf 14027071633)) (lf 4765294659) (lf 62129454063665) (lf 112159246417996)) (node (node (lf 10805747853) (lf 104466221613116) (lf 10805747853) (lf 10805747853)) (lf 16040730767) (lf 3162371) (lf 7527091332868290822190)) (node (lf 7046832169) (lf 1794139) (lf 3211601) (lf 15033172052))) (node (node (node (lf 1384581) (lf 7969849201842958352398) (lf 1384581) (lf 1384581)) (lf 1499191) (lf 16175145161) (lf 11678031918)) (node (node (lf 47832447000599) (lf 1153049058291286042) (lf 47832447000599) (lf 47832447000599)) (lf 14430036163) (lf 9445818464107209818288) (lf 1035947770123173978)) (node (node (lf 52231030448159) (lf 122058944790596) (lf 52231030448159) (lf 52231030448159)) (lf 12396716473473078722576) (lf 3211535) (lf 13690830900)) (node (lf 1400995) (lf 69825498701911) (lf 3391835) (lf 139652607492186))) (node (node (node (lf 13624270987) (lf 6789122476433113088020) (lf 13624270987) (lf 13624270987)) (lf 94905178124558541550665754) (lf 1958091) (lf 12483338298)) (node (node (lf 3825410069) (lf 8191327234213792120864) (lf 3825410069) (lf 3825410069)) (lf 14564335817) (lf 1908953) (lf 426014)) (node (lf 15100813465) (lf 6107619411) (lf 3277089) (lf 112162400469046)) (node (lf 1062952877965000868) (lf 17114587355) (lf 3424615) (lf 1144046255204073556)))) (node (node (node (node (lf 1335443) (lf 96766418878476) (lf 1335443) (lf 1335443)) (lf 131403519221903) (lf 141302345375905) (lf 3441021)) (node (node (lf 3288473613) (lf 7969714098252183502870) (lf 3288473613) (lf 3288473613)) (lf 69823216705567) (lf 16175194343) (lf 15436128358)) (node (node (lf 12550627475) (lf 114361021104176) (lf 12550627475) (lf 12550627475)) (lf 936861435992506508) (lf 14093884496544365527102) (lf 1144026463994478622)) (node (lf 127005338443943) (lf 1777753) (lf 3547567) (lf 9372026955618059157562))) (node (node (node (lf 581639) (lf 1153006176531857422) (lf 581639) (lf 581639)) (lf 3959857203) (lf 130857454854310) (lf 1105950)) (node (node (lf 3422724115) (lf 7010483408616565243930) (lf 3422724115) (lf 3422724115)) (lf 13624713411) (lf 132507192074417) (lf 1144026464598868044)) (node (node (lf 103364831690900) (lf 118759872987196) (lf 103364831690900) (lf 103364831690900)) (lf 16040648847) (lf 3514795) (lf 11677630510)) (node (lf 15637749927) (lf 12765696388194831515674) (lf 3424597) (lf 17046683732))) (node (node (node (lf 1646737) (lf 108861181181966) (lf 1646737) (lf 1646737)) (lf 105015777091735) (lf 893003) (lf 1008901983103090734)) (node (node (lf 84023517546404981246148614) (lf 8191147090228696973344) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 8486466154191170060422) (lf 974899) (lf 123154362826848)) (node (node (lf 34636696870927) (lf 118761215164496) (lf 34636696870927) (lf 34636696870927)) (lf 15101206729) (lf 3195157) (lf 15033172020)) (node (lf 12550791339) (lf 52232909938719) (lf 3539291) (lf 139653010145376))) (node (node (node (lf 1206973497100812292) (lf 6494001592850987663380) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 105016045559963) (lf 1941613) (lf 13691297868)) (node (node (lf 5973155865) (lf 1153049058693939232) (lf 5973155865) (lf 5973155865)) (lf 1663051) (lf 17248755897) (lf 12482723870)) (node (lf 2885984291) (lf 1531270608053633044) (lf 3211569) (lf 131953610063926)) (node (lf 1062952877964951692) (lf 53332690018385) (lf 3285391) (lf 1008926171620704346))))) (node (node (node (node (node (lf 548883) (lf 1144046255204171888) (lf 548883) (lf 548883)) (lf 34637904994319) (lf 1585320401457315872) (lf 3391859)) (node (node (lf 1679501) (lf 114359142055956) (lf 1679501) (lf 1679501)) (lf 855787295844155546) (lf 7315693645) (lf 14362001413)) (node (node (lf 12416393365) (lf 17181212708) (lf 12416393365) (lf 12416393365)) (lf 1663171) (lf 1007707) (lf 14362001438)) (node (lf 1351717) (lf 65427317907527) (lf 3424565) (lf 112162668904506))) (node (node (node (lf 106501) (lf 5682272792713718054926) (lf 106501) (lf 106501)) (lf 1450033) (lf 827491) (lf 3383707)) (node (node (lf 9731956877) (lf 104463671476246) (lf 9731956877) (lf 9731956877)) (lf 140200551866551) (lf 1958119) (lf 1089660)) (node (node (lf 981886983751221386) (lf 107764488110136) (lf 981886983751221386) (lf 981886983751221386)) (lf 14027415751) (lf 140754603065566) (lf 119855089664030)) (node (lf 8486285992611741450374) (lf 12691792317210438467608) (lf 3227975) (lf 13691027532))) (node (node (node (lf 79791760605869320014184452) (lf 87970459942926) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 29140480991253) (lf 62129454243881) (lf 8926298142)) (node (node (lf 10403111059) (lf 7969849208440028119066) (lf 10403111059) (lf 10403111059)) (lf 109964384813188) (lf 132507057660081) (lf 131950321729620)) (node (node (lf 34636831121435) (lf 8191291221909447508030) (lf 34636831121435) (lf 34636831121435)) (lf 1071978771065159822) (lf 3260681) (lf 131953073193006)) (node (lf 15637815465) (lf 122060489179290) (lf 3424599) (lf 14362312790))) (node (node (node (lf 1006739467) (lf 1153040261392826382) (lf 1006739467) (lf 1006739467)) (lf 1405154423445192728) (lf 811083) (lf 1089588)) (node (node (lf 7896026202252887867526) (lf 104464342564896) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 7047094345) (lf 8523800631) (lf 9060712548)) (node (node (lf 52231030431767) (lf 122060286967896) (lf 52231030431767) (lf 52231030431767)) (lf 123709085556937) (lf 3277079) (lf 17046683700)) (node (lf 12685025445) (lf 15101321435) (lf 3490145) (lf 131956831289446)))) (node (node (node (node (lf 1335429) (lf 5903597691702104670220) (lf 1335429) (lf 1335429)) (lf 97318524510375) (lf 141302345490649) (lf 3252619)) (node (node (lf 783705509597364358) (lf 5903651740395191353366) (lf 783705509597364358) (lf 783705509597364358)) (lf 68723570860085) (lf 1941709) (lf 14630469637)) (node (node (lf 7969822190145161576596) (lf 103365233573926) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1679437) (lf 208915598884924) (lf 15435874334)) (node (lf 11342749859) (lf 122610110881943) (lf 3309881) (lf 123157785346106))) (node (node (node (lf 1155205) (lf 7969669057857863204878) (lf 1155205) (lf 1155205)) (lf 11879702697) (lf 57731139018789) (lf 3506559)) (node (node (lf 11879456909) (lf 8191291199919214952470) (lf 11879456909) (lf 11879456909)) (lf 139650796044470) (lf 1958063) (lf 17046741118)) (node (node (lf 10403094669) (lf 122058139484216) (lf 10403094669) (lf 10403094669)) (lf 14027382927) (lf 17249067233) (lf 1144040757645852702)) (node (lf 3825541157) (lf 15101272265) (lf 3457357) (lf 139651667968076))) (node (node (node (lf 1646727) (lf 96766553096206) (lf 1646727) (lf 1646727)) (lf 33538661720085) (lf 132506789404873) (lf 139646903238686)) (node (node (lf 10182981044251920580612) (lf 122056126218266) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 12027664485213765386246) (lf 9445818464107210014928) (lf 119855693725786)) (node (node (lf 52229017165847) (lf 1153043563148984382) (lf 52229017165847) (lf 52229017165847)) (lf 62128917192781) (lf 3244301) (lf 1035923580129165358)) (node (lf 3154468875) (lf 53332690034775) (lf 3227993) (lf 126458467762266))) (node (node (node (lf 9597722763) (lf 1153043559927758862) (lf 9597722763) (lf 9597722763)) (lf 101717040758936) (lf 1958125) (lf 139646432870407)) (node (node (lf 2214797335) (lf 114359947362336) (lf 2214797335) (lf 2214797335)) (lf 14027399365) (lf 2105577) (lf 11677319198)) (node (node (lf 1297054836638023696) (lf 17181769832) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 8855446076609772716176) (lf 3178785) (lf 1144046255204073524)) (node (lf 15906250893) (lf 17114603743) (lf 3424613) (lf 139654083887216)))) (node (node (node (node (lf 1204363) (lf 6493974566855176880140) (lf 1204363) (lf 1204363)) (lf 97318524477583) (lf 141302345441489) (lf 3375485)) (node (node (lf 3288473615) (lf 1153006177068728342) (lf 3288473615) (lf 3288473615)) (lf 69823216705591) (lf 8523735143) (lf 15033491552)) (node (node (lf 50031738707979) (lf 103365904662576) (lf 50031738707979) (lf 50031738707979)) (lf 12249124496039062568972) (lf 14093884496544902529118) (lf 981896874993221662)) (node (lf 88858040197222780681601030) (lf 118761685827734) (lf 3506491) (lf 12483264570))) (node (node (node (lf 122887) (lf 7010456380421731205134) (lf 122887) (lf 122887)) (lf 16174686353) (lf 65427989127239) (lf 245765)) (node (node (lf 14027202705) (lf 122055857782806) (lf 14027202705) (lf 14027202705)) (lf 5570601027) (lf 13577312605488510992464) (lf 981896878013235276)) (node (node (lf 12684894357) (lf 107764756545596) (lf 12684894357) (lf 12684894357)) (lf 14966939847) (lf 3227907) (lf 8264961095818015064110)) (node (lf 7046897705) (lf 12765696389844703002698) (lf 3244369) (lf 15435874388))) (node (node (node (lf 1646725) (lf 104463134605326) (lf 1646725) (lf 1646725)) (lf 31339772698647) (lf 16175145129) (lf 11678048302)) (node (node (lf 47832447049751) (lf 1153012774809681952) (lf 47832447049751) (lf 47832447049751)) (lf 15503777987) (lf 9445818464106941382832) (lf 119855828140122)) (node (node (lf 17044242358287) (lf 17181474884) (lf 17044242358287) (lf 17044242358287)) (lf 15101206733) (lf 3244303) (lf 688180)) (node (lf 1532075) (lf 53332690001951) (lf 3440987) (lf 126458870415456))) (node (node (node (lf 11476885643) (lf 87970862596116) (lf 11476885643) (lf 11476885643)) (lf 94905178124558541550600218) (lf 1958059) (lf 12483354682)) (node (node (lf 5972893717) (lf 122056528871456) (lf 5972893717) (lf 5972893717)) (lf 15638077641) (lf 1777849) (lf 112155286732830)) (node (lf 15100813457) (lf 48933972254741) (lf 3227941) (lf 117659958689846)) (node (lf 1062946280492531852) (lf 17114587351) (lf 3457383) (lf 9371927891819419615318)))) (node (node (node (node (lf 1597587) (lf 114358605185036) (lf 1597587) (lf 1597587)) (lf 8781505959783715651750) (lf 1153045214564909264) (lf 3473789)) (node (node (lf 5435957261) (lf 87970996813846) (lf 5435957261) (lf 5435957261)) (lf 69823216672815) (lf 17114734831) (lf 15436144742)) (node (node (lf 14698111123) (lf 118759067680816) (lf 14698111123) (lf 14698111123)) (lf 8707800064226900869260) (lf 115457101795695841518534718) (lf 123151745450014)) (node (lf 127005338427555) (lf 53332287348821) (lf 3359043) (lf 13690896460))) (node (node (node (lf 1171591) (lf 6493974567954688507918) (lf 1171591) (lf 1171591)) (lf 3557187619) (lf 130857387475110) (lf 112159246352414)) (node (node (lf 5570207763) (lf 7969714100451206758426) (lf 5570207763) (lf 5570207763)) (lf 111063963566275) (lf 141303419363537) (lf 117656804573268)) (node (node (lf 103364831690892) (lf 122058407919676) (lf 103364831690892) (lf 103364831690892)) (lf 16040845455) (lf 3383707) (lf 117659421818926)) (node (lf 11879653541) (lf 104576584825607806998102042) (lf 3473749) (lf 119861129461846))) (node (node (node (lf 1384601) (lf 114358739402766) (lf 1384601) (lf 1384601)) (lf 104465954168998) (lf 892971) (lf 1035923580733145134)) (node (node (lf 118209782161559) (lf 1153018272367902752) (lf 118209782161559) (lf 118209782161559)) (lf 5436416071) (lf 679987) (lf 1035951068523839584)) (node (node (lf 52228882915343) (lf 8191327260602071187536) (lf 52228882915343) (lf 52228882915343)) (lf 16174948553) (lf 3277077) (lf 819252)) (node (lf 11745452171) (lf 69825364451359) (lf 3162463) (lf 15435874404))) (node (node (node (lf 9887797105876965343236) (lf 91269397528596) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 103916399583387) (lf 7584194661) (lf 13691314252)) (node (node (lf 10268893333) (lf 101166076067876) (lf 10268893333) (lf 10268893333)) (lf 6107537483) (lf 15638143161) (lf 918836583665713182)) (node (lf 3422855203) (lf 1761367) (lf 3244337) (lf 12214829110)) (node (lf 1433647) (lf 53332690018337) (lf 3408241) (lf 1144034160576266330))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 972859989528608790) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 34637770711055) (lf 1585320401457250336) (lf 3424627)) (node (node (lf 81604190059559036492267526) (lf 8191327227616722354196) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 103366643761306) (lf 8389501005) (lf 14362386518)) (node (node (lf 14563877013) (lf 7231916401692590342182) (lf 14563877013) (lf 14563877013)) (lf 1794251) (lf 1007675) (lf 14630469662)) (node (lf 55528894275619) (lf 103367511432038939215151174) (lf 3522869) (lf 12482936890))) (node (node (node (lf 172037) (lf 5903633721598635327502) (lf 172037) (lf 172037)) (lf 62125695688745) (lf 843875) (lf 3408255)) (node (node (lf 10805715087) (lf 1153025968278323222) (lf 10805715087) (lf 10805715087)) (lf 140200551866543) (lf 16040911023) (lf 1015815)) (node (node (lf 10805797013) (lf 114361557975096) (lf 10805797013) (lf 10805797013)) (lf 14966989003) (lf 140754603065534) (lf 1144034160575987742)) (node (lf 8486322021408760414342) (lf 15101272279) (lf 3260743) (lf 126457528238156))) (node (node (node (lf 1187975) (lf 1153009475066789902) (lf 1187975) (lf 1187975)) (lf 33538930286629) (lf 62129454227529) (lf 126452763508766)) (node (node (lf 46732801122323) (lf 104463939911706) (lf 46732801122323) (lf 46732801122323)) (lf 112163408068740) (lf 141303419314385) (lf 9060712532)) (node (node (lf 52229017165851) (lf 1153035866567475262) (lf 52229017165851) (lf 52229017165851)) (lf 1071978771065127054) (lf 3293449) (lf 11677958190)) (node (lf 1400875) (lf 14698496154) (lf 3490135) (lf 139652339056726))) (node (node (node (lf 1812045835) (lf 122055320911886) (lf 1812045835) (lf 1812045835)) (lf 1405154423310975000) (lf 811051) (lf 1105972)) (node (node (lf 963870386017198214) (lf 1153025968949411872) (lf 963870386017198214) (lf 963870386017198214)) (lf 7047159881) (lf 7986798679) (lf 139647037456484)) (node (node (lf 52231030431759) (lf 17181638744) (lf 52231030431759) (lf 52231030431759)) (lf 132506252353741) (lf 3326231) (lf 1144026463994478644)) (node (lf 11879620749) (lf 140202833862875) (lf 3514795) (lf 15436054630)))) (node (node (node (node (lf 1138823) (lf 6493893502061884063756) (lf 1138823) (lf 1138823)) (lf 105015240155307) (lf 141302345490641) (lf 3449251)) (node (node (lf 1187857) (lf 7010456384819777716246) (lf 1187857) (lf 1187857)) (lf 1548475) (lf 7584211047) (lf 14630821978)) (node (node (lf 1269787) (lf 104464745218086) (lf 1269787) (lf 1269787)) (lf 44535388872717) (lf 1711436586065690684) (lf 16107044894)) (node (lf 92370051022980) (lf 119311441649815) (lf 3359035) (lf 12483067962))) (node (node (node (lf 1220741) (lf 82472901722126) (lf 1220741) (lf 1220741)) (lf 11879702673) (lf 13134568226422340206660) (lf 3539327)) (node (node (lf 14026940557) (lf 1153035863883120662) (lf 14026940557) (lf 14026940557)) (lf 139650796044462) (lf 1974385) (lf 17046683655)) (node (node (lf 12684845205) (lf 127555697705016) (lf 12684845205) (lf 12684845205)) (lf 16040845521) (lf 17248952545) (lf 139646433460254)) (node (lf 7046766629) (lf 15101272217) (lf 3490125) (lf 14362001492))) (node (node (node (lf 1187973) (lf 101164599672846) (lf 1187973) (lf 1187973)) (lf 11363464596172608782356) (lf 132506789404841) (lf 139647037456414)) (node (node (lf 83572884127876) (lf 17181130778) (lf 83572884127876) (lf 83572884127876)) (lf 12027736550504451858438) (lf 9445818464107210014896) (lf 119855827943514)) (node (node (lf 34636831121423) (lf 8560181070686570725444) (lf 34636831121423) (lf 34636831121423)) (lf 62127843418129) (lf 3260685) (lf 1080959576402952238)) (node (lf 3959775243) (lf 69825498701915) (lf 3277145) (lf 131956025983066))) (node (node (node (lf 10403045515) (lf 5903633724897170210836) (lf 10403045515) (lf 10403045515)) (lf 1531963) (lf 1941707) (lf 12214902838)) (node (node (lf 3825410071) (lf 1153035864554209312) (lf 3825410071) (lf 3825410071)) (lf 14564270277) (lf 2105561) (lf 918829986595848222)) (node (lf 10625756950164884619280) (lf 5839167571) (lf 3211553) (lf 139646433460276)) (node (lf 15906349197) (lf 14967070935) (lf 3457381) (lf 17046683772)))) (node (node (node (node (lf 1335435) (lf 7674566187574735667212) (lf 1335435) (lf 1335435)) (lf 105015240155279) (lf 123709622460577) (lf 3391869)) (node (node (lf 5435957263) (lf 6789122477532624715798) (lf 5435957263) (lf 5435957263)) (lf 34638576082975) (lf 7449927727) (lf 819205)) (node (node (lf 10404224882845061103626) (lf 104465416306736) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 12249124497688531337228) (lf 14093884496544902529086) (lf 1008918473160097822)) (node (lf 100616656707747) (lf 999917878962077846) (lf 3522875) (lf 139650460008506))) (node (node (node (lf 188423) (lf 7969687072256372719630) (lf 188423) (lf 188423)) (lf 1080961229026295952) (lf 108203214782563847118798918) (lf 1089566)) (node (node (lf 1543675923) (lf 17181098006) (lf 1543675923) (lf 1543675923)) (lf 97322144410151951708749891) (lf 13577312605488510992432) (lf 1035940073541779532)) (node (node (lf 12684796045) (lf 108864268189756) (lf 12684796045) (lf 12684796045)) (lf 13624729743) (lf 3260675) (lf 102266258800686)) (node (lf 11342766245) (lf 12765696389844703002650) (lf 3260753) (lf 16107044948))) (node (node (node (lf 1253521) (lf 1153025967741452302) (lf 1253521) (lf 1253521)) (lf 34638307581975) (lf 1080992019110232232) (lf 918829990421299246)) (node (node (lf 84022336846697872777953286) (lf 7674638256163890004000) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 127008023044291) (lf 9445818463007429755056) (lf 1144034161180262490)) (node (node (lf 34636696870935) (lf 122059079008326) (lf 34636696870935) (lf 34636696870935)) (lf 16174948557) (lf 3260687) (lf 14362001460)) (node (lf 1400971) (lf 69825498701855) (lf 3473755) (lf 131956428636256))) (node (node (node (lf 13624369291) (lf 7231862348601457147924) (lf 13624369291) (lf 13624369291)) (lf 94905178115550791936065562) (lf 1663147) (lf 918836587491065914)) (node (node (lf 3825475609) (lf 17181179936) (lf 3825475609) (lf 3825475609)) (lf 15638143177) (lf 17248887001) (lf 123151745187870)) (node (lf 123156108083344) (lf 1531272257522516036) (lf 3162407) (lf 119858981978166)) (node (lf 1062952877965000844) (lf 1144037465621479638) (lf 3359083) (lf 1008923972597448790)))) (node (node (node (node (lf 1597603) (lf 122055186694156) (lf 1597603) (lf 1597603)) (lf 8781442908838841073806) (lf 1013431976446263456) (lf 3506557)) (node (node (lf 3288604689) (lf 1153009475603660822) (lf 3288604689) (lf 3288604689)) (lf 69823216672799) (lf 1974511) (lf 16107217008)) (node (node (lf 12550627467) (lf 122057602613296) (lf 12550627467) (lf 12550627467)) (lf 1062963875027697804) (lf 141304358887615) (lf 981902372551442462)) (node (lf 127005875298467) (lf 48934106603545) (lf 3457347) (lf 117661435084876))) (node (node (node (lf 1237127) (lf 7010483402019495477262) (lf 1237127) (lf 1237127)) (lf 3959873587) (lf 1908841) (lf 8926167070)) (node (node (lf 1812127763) (lf 87971265249306) (lf 1812127763) (lf 1812127763)) (lf 1613893) (lf 141303419363505) (lf 119855827861588)) (node (node (lf 103364831641740) (lf 127555966140476) (lf 103364831641740) (lf 103364831641740)) (lf 1071978771065159878) (lf 3178761) (lf 119858445107246)) (node (lf 12416524453) (lf 122610245001371) (lf 3490133) (lf 123159664394326))) (node (node (node (lf 1646745) (lf 8191291195521168441358) (lf 1646745) (lf 1646745)) (lf 101167352037526) (lf 909411) (lf 1080959577141149742)) (node (node (lf 118209782145171) (lf 101165807632416) (lf 118209782145171) (lf 118209782145171)) (lf 5973286983) (lf 13651140118577370775602) (lf 1035951068658057312)) (node (node (lf 52231030431771) (lf 122059750096976) (lf 52231030431771) (lf 52231030431771)) (lf 16175079633) (lf 3293461) (lf 15435874356)) (node (lf 12550758563) (lf 69825364418591) (lf 3318163) (lf 16107044964))) (node (node (node (lf 1187981) (lf 96766955749396) (lf 1187981) (lf 1187981)) (lf 105015911211163) (lf 8389533805) (lf 688133)) (node (node (lf 10805780631) (lf 103365099356196) (lf 10805780631) (lf 10805780631)) (lf 1679563) (lf 140753059381432) (lf 1008908577555300382)) (node (lf 11208532131) (lf 52232775721031) (lf 3260721) (lf 139650191573046)) (node (lf 26941189349391) (lf 53332689952801) (lf 3457393) (lf 1144037459111149664))))))
set_option maxRecDepth 524288 in
private def p16293 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x168630785ba8b3316642d445818bbe1602120c613048101ce30880728b3f18442ee45778c2215da26fc60b09bd167630484de8b07180c26f42b78b3e0ada2a3c5a1056d15062ce82b68483160c12040458a8e011229fc541008914de29f8044800f14dc00345358a6a001a03cc2c1090a0c5403c81f9030a10ca2e9c3dd0536044413984dd0a0609d423484db08c6147431386190ba60ef2138c50704e109e6283827884e7141c13942778a0e09da284c5010a111476281851c877314141dc43bd8a0a0ef21dac50507690ede28283b6877714141dd4431884a10c2219c4250865287e2458a1e944b00fc5124a45891229124f9c48d13e508860e8822094ab0fcc50b49b3805e26ca4f3c03f13cd068e02081a2834b01040d242db80860b6a071c03f01c5039601f80e481d300fc07440e7807e039a046c03d0119033e01780ce81c300fc070418f8062063a161c03305850b1e01982c6858b00cc16242c980660b22529c50114a528de2458a368a670a841ef849680e714cc0034071811a01c403984788ff7068451847258ff60f5c1e787248ff71fec1ee872894a7141428187fc94a3127c2258622949f010c1cb4497892e138428e4a1f846a287a134c26b04d11d3624c84950e9929360ea828f025207da525c423143b0eb450e426984d2018a524c03f0082098a523c8bf113a05544224a45893e0d5c2694a1f893e287a521c49f08a60d74266458f8a02163a520c1cb0532126428bc5010a2d143e24185010a1d28fe241850b8a02142a4d1ca3713461992286c5010a1925f60e5897c9463112c5184a3d83c211e24d1c9a30d3128e624f84ce936b112c24d84ce93471a942418501147228cc3568653137a19cc14681cb04760a644d145178a1626d428b49bd83aa26f251dc3d90a2928e63528291090614043298a2f0ce60a340e5823b134709c42c7c9a30b1d28be0168031145d28de0168031046207440fa499d933a137a51ac49f06be1332517c1d5145d28ce24e85269463126c21d45d18ba218942f08402945f0a3c0fc45ef8c0217ba516c6fb053e1dc221bc495086d150e3068543008916d61a985b5008928ae0a78a298dda0a6437d45ed8bda183c30d45618c22158250ec3af00c502c608480b08c0b186430284de82df05bc50e85628ab7184c2ad45718ae205c2513c7db0f920f643df4a25820603822c5c58b0af9288e1b580629443138427487828b13183c2c44a1f86c6134a303c60f0c0e137a2e6c60d0b9915463088550943b18342b8454b8c26152a058c0b100c51b6e03f81f68db31b6436d80628b6b150c30685b48aeb18342ba4a1b8156018a110c231094208824f4c9e912e5286613a859707790976131825d018a04040714a17895214a2142c28f0509276625589d88b2f165c2cd85da942b141c14a85e484b313ac12c4a13816205da2e2c60f0b89284605a8062941f166c2cb45f58c0217d24dcc507052a26e2311c2d90871145e311858f0a06145c26d8270941b264c30a4a0b896e089410e4a0986e60f341da4a078a0e04441e883b8940b138424a851484b3035412c49d18a7a2742501c3570685280650082868a8b15cc2a28044940311dc1e3458b8c1a162a2c6c5df0b1927fe1b9838893fb122426645f989221452235c5f908d527ee24e852493f3122c30bc30713c114e629c8616938f141424389c693ef076c23c49c58a0a14f44e289d093eb0a9c255852893e312344f849f383aa0a3c4f8c08503ed27164e285d093df18942e849d18a0a0ee41db846113a1146e281851a93db0b644b749eb893e26aa2f2c4e50a3114f628086230c4e14f429c86150ba627aa29dc53b0bc927ae1dc89e988b614224f3c0c501d127961ce838893c7126428184e5053a145a4f0c49f08f10c2618483050041277e2818509137e277628184e1092a145a4edc4a505b210f24e5c2ff13951446243851093b30a9c29349d78552149a2fbc53d0bee11aa2ecc53b0bb1275630c85d293a714544c8c9910ba517ce2f9862893a3136428a45ad8c0216b24e7c4b7139b185c30c85fc939712344d549c98a06271e31189c58a7a185428449c3892227062818516937f26d431145f38c1e17ca4dec28f050102b60568236937702140fc49b9847e09c228ac5030a2926de2e889b58c4a18522bcc6010af126ce06080ce8a8b17ec2a249b1806206dc0bf818e935f02640b649ad837206dc0f949ab83aa11e24d4c1d1091a0c0c23c48fb91f612cc47748db91b6148446e41a7836e069a4d3c10902ed069e020817f034d06a61098041037206a21b2c421083a05cc0ba836500c5269628083b90ba2268e29e850f8c2a143a4d0c5010b1e165429e853b0c2a17641dc845b0a1d267e28184e5053e14724cec6070c1e164a4cdc3e51309266602b83b0932f0dbc1ce8386932b12b41a449938c4a163a4c4c9890805264629c8626931f0e74201498d86060f1a4c5c11104f126264b885e0930f0fbc4c2c307078125fe1f7897492f7140c4c245918a0625fc29e861512f6164429c8627130b146c22c850a9307189c4c0c6190b2125fe281858f0c4609cc26d851892fb08ec138497b84ea117428549798a0617442e9853d0a721854313850908b21452142c1d5050925de08881cb076e137413c4975860e0f224b9c50506e20ed24b8c6250c4525be25381a10879) (ReplayFast.packedGroup 6 0x2c008806296af0024007806296ab0aec1614b53894a10ea5a8c38d169d2cee2458b3a969f040c578433386520ccc23c406d895a01b219dc3f513e90cde1fa861084370cdc19d84788423084410d8478803f007c0c740d781da02fc0a0816f01ad28b60628a249333016c4cc406b812601aa3bfca2d0f2e1dfc1498712945b28b414a829b0df12d3614d86f29697092407980ca96930294036c06d01192d1e033807a968b085c11b4b438eaa1d7416087528ac315b42b080d6968303b406c4a59890a0b0452c4b3f879a2cf61b983b6967708d42694b398a9601ea59bc45309992cd611884ce9667048408e802096630ae41624b2f860e0d124d9c0fd1365077e0ef8280965b12340fc4b2b814e01ba262c4c5098211e2594c30307892c9e1b983bc964b0b042174b2389ca2702590c01b031d2c7e24d844b09992b06271837312f1272656089c889af2a0c28a44d589ae11b426a4b1d847213ac2c14b1b85b20e4251dc4e3147515c62a18570963325c450243e387c625d258bc3e3153115ee04d822900f6152c2bd4b158bde175a217c42f06222c4e2d785f087cf0f9c29242f185e20b22588c49109020d3425a4b0f879e2812586c43f044a12da585c17f034516de2db85fc9613042c583c0b302ed2c16220842e8ab325c428a4347851a142a191c36d01560d22002c2ff095a1552000c0050002022416685990ab10c6e191846f06350d061a083468ac701942b1808695eb02d41b64ad380ba2bd20e2c2370386071427f460988da11cc18f4555891a2b4a105c47f0aa90736030823683930b942598209041607240e680970c112c0e25381a108751636237847703e5157e17f831e819b02dc06642678abe163413345758aea153403d456980ca15a22a9c54b0aa515a604485639606154a08cc0bf023203642b185689607152c03e4b019382260c13849cf837a063a2aac9cf0a1101ae0a480ed00d602fc2aa856301b12bfe17f8a8e95fb136c138406b80d6022243bc027005600a443b45f389c227742f984368c1b0ba43064ae386de2b8a1bcc36f06f12bee252819f08792be624c851c907f055441f4aeb847213a2574c2a515d22baa566c48515992bde19a839495eb015c11b42898546076c1444241848214fa579c2fd0629098e0d0826295e303140714aef89b20ed623083b495db146c22c850895d70a942934ae988ea0a22573c29b0f252b7e2ed85d9141e18b456f4623894a188a572c29f0b8d2b8e11c860695c311a413c4adf8536146c28c846309b609e256ec2a115b12b6e14685e495b3126428d49d78956275a56bc2970396179a56ac1d103ed2b4e0e8847895a3044413b4acf86e20eda566c2c108652b2e17e8a0695930c2423c4ac78a1226fc28c4ac586aa0bfc54bc4a5152d2b0e23283b49583121c5344abf81fa03824cfc4e50baa1764303862d08be267a274c42709d2181a55ec53d0a312aee088827908d2281a141c9e705052ae62c18614956f02842a2c54502d9137e26f8388956b035427589e586de2792559c47703ed2ac606a84eb13fd2abe08180e68b17162c1154aad80ae0db2458c28f14e5218e458814910c52aae07f80e0955328644db86029403048c5004aa786062a3a552c12313192a8e2568478954307541404a9f8c4e2a7629c85089537120c2844a8786e22a1a54cc30307812a5e16c833e952b129416c843909e60e42549c4e3073a2a342024a9185820c42547c48d010a0c7a4bcc979076a116c2308509137e1452543c5fb12f20ed43138a86951b178c2f0853912e22a2e28484590a292a264b883b5150f118428a4a858bb20eda541c9bf0a152a062dd861e84e70a342858a0d04e529fe1608377062229f62d685bc89bf16fc26f4a7b8c3e142253cc10504d929de165833e92bb0e744ae4a7580e20d0a302c503053608ec28e86050c4d25de160897680df01bc0464a7383aa0a1a538c1c304d929be0ed828094db08ec1394619890a18624bbc9770c0529ae31389d50c0529a64db850a8bf7275429c85fa94cf0b04532c39d14c70dbc1bb4a6186aa0bfc19f4a5f85fa177a52ec4ab0a49296e11d827894b310bc52bc377149316ec2f84a19890e1422504c487139227a64db850893930dcc4ddc2fd0769262e25483ed0a4925f6423814b106125de1bb85a10ba9160617e83b8808b01142c0822a92e7121c4ef462587c60f0230cc2c1085d184e0e582788c2312a4292460f8b8a0e1a1a0c4730681183615c82da8c1717641da460980e614da301c2fd12e518062838a188bff0a5c4bb4071807a01c212eca4904b917ee28089e88bd711fc4e445e78a0e262a299c5030a65125e28184968bcb141c4be4437884e10da058c1c30161177e2828a088bbb12344dd45c78a06179213ac50704e910be212842e8197009c065418b8052062a03dc02500f501f6012807c81b700dc06d40d9806e036206bc03701ad021e01a8086811300d4044419580720652066c02701990b3601d82cc859f00ec16745198a0614622dbc6190bd5160e31285828a8318942a040078bf6001a2a7c5fb0a9d15fe2fd857e8aaf17ec2ab45a78bf616da2d2c5fb0b4d14d630685348ac718342b1459b8c1a16922c3c59b0b0d151e2f385468b7f179c2e345bb8bce16fa2d7c5e70b5d11ae300846a856f180415b45a98c0217fa2c2c60f0b09)) (q (ReplayFast.packedGroup 6 0xc5c04d84b888bf139422f4bdb89c62f6a26fc4910a3508fe1b7839d0a0e08fc06a84eb09bd30de5698a12986b04446164be997d21422619c6190bda142a618c441180530be2728bd8937313944dc45ff93de264c2ff4c2d877626dc50c4c2b8a120f445f44c29937e1432613c34d131129ee3018b15159927a60a7886a937712a419f42eb89220f7c271851485b70bac16d44d9890e13644f489ba8db7122c36d44598a7a274428d85d908b229ea612c86d029222e2611c3d31843138c2fc4a87879e2a1a60fc3cf183b146c2fd8626983726fc50c4b7b85a20d02106c3f7067d06060dc8181041a068a043c065010d2da60548b7b16d1306630c82c11625305e17f8c1586ae0c62003c0070ad6045a609c1230789304615889bc981f0f6c5044aa3812e21124fec357093e27f20edc1db154530365c685ed153511ae17e846a98170a343b245d38536174a5c2c35f17092b061e78ac080030b740004bcd89122f320e4c493039130261ab833e94fb0fcc4c245b1813e16c218aca7d0629301e4ea85de980b178c2014c03891e12d2600c1cb04e12ffe1188b7297fb0c1c1e34ae1930227545704b358916128459a4bfb893e0d0a5fcc34d090212e25fbc49109692b2624f8ac895c32b841de445f847e141c1e7837108bd29ae535851c8c030fa420e45d38ba6260c3004595941e18bc2ca85d906e60f6428e846107792fd616c8398937308fc14a8b010a1626e45f84bf383a2087a061c0c317292b161f48ac497e32c0454149b98c2a118c4c989b88b1f072c2c7499f8472267a267c48b099d163e2c7827085270f6c1494b1b88e6087a561c9e713192ae62448033005a2f3216bc2d7087928b623f8508933f0f744cf4a15884a2ae454d499f933e0eda4cec2d3057906760ec819c8bcf124454f4467860e2cc222fca15158618a422f860688cb0b6458d8a2d07310a4e149823f0a0e0dc40888467077a11a4232899d0bcd119e149823f0222119a561c5050a2a18a4561862684a308ec12849c185422702307c60f0c512fbe23a81f697db122c0fb45e5851a17925f5c4a90a4d2fa64db8ace97cf264c5684be5852e2c8a176c2f105920bb42684be382ee2ef25f0c12312fd274e4e9860297bf04441ee8adf076d2f76445896706ea2552561c60713aa2b0a5edc3d9150d2ca60918b288c4312844d445e58c4217924fbc4a113ed2f661ee8a869663128459848b38606096a0e6c3f3173d016e02d81cc90cb21940a488b297af0fcc3084bd587e214925e9c48906ae157a5e8c597159d2f3e42a88a5029223925e6c35705fe0c724f8c23103a227c25e5c35715fd2f2617682c8978f04441dd432197420c825e2c10b02ed2e060ea8b8097870bbc1644bc1887e188a4bbc37112ed2efe2448303063d297625082b08a93129421c407380e615220cec19d14b92ef6016802f02712eee2568344977305544334bb78082010c21e431385fa0c4a5dac28f14012ece0bf81a49763048c1f145b1869e026425c846106250f0e09183c2817302e4065459f804e00ac1bd43e187c2167c2d843c5860e0f941e24a49949210ca5d7c2c1084a0bf424085ef0b5a11ac30c84b106212eb61ba88f096272c4c5794bab8b3e0f825d4c46904e92e9e256830708f12e9615f834b06312df65be83ba8947128c21d4ba38186033a233c5070baa176c3038a0f08ce09e25d0c46f08ee07e25cfc4ab055214a200ec01d0249226e44d8163108504060628100973b211444e816311e92e661608b9907770dc41dd40798bde16b403c43bb85fa0eea5cdc5830bd12e6658a843285770aec1634b9785de0b12537c2a314dd2e5608380ce85af010c16b8020900711044014a7586960c6a494c47508ee29d2071c10301c52496494888106ea24925c9c37107752e465128398971f247443f837512312c3624584d294bb129c10e8b0d08750fae1f58a5c971b120c2184b8b86162ccc1e1430b86160f025c4c303010a2e1e2468320970b127c1f283449707122c0ea81f29417129c58181a1087e282a5bfc61508c62dfa4d6c1d5091626b2598c1d1091611e2300c3dd0222146c28c846308c213643004b2d86aa2bfa4f5c48b060e27aa4e7c48d165a273c0fb4a8395062702511c36914452c8e1a38a0d15b52a7e23f8a9e933f140c4cf45ff8a0e17fa06cc0bf01b1000604b80008c9f1244591454187ae2b92214c4290a810ade21482b68a8f10a42a340fd81fa193a082c105019d10de270843680db02940364b0b836e2c2a174c2e916612e061528280953f2a7c5914ad584622b52310ca0f0c4214325bfc99304e12df62cb82769603116422e8b0096f7127c11b4b79893e13445bbc46f06892dd6256834296e7122c268457f815201ba2b9c46d08ea07ca03bc57f0ae501d603b807508f12dc6059836c96df02cc09f4b6d893e0bfc244847896d7121c17e831093f714ac4fd421184222da6054807096cf273425c4b658c5e146a5b1c61d0bde10ca582c47d1609096e1f883c0819b03ac06641018202096c07042b385862d8415d833e83f710440bb407d80ca024403e416f856605ba0f8c1f108e207ea2b0c56102d92d8615c82e905852d7e17783b096bb0fd450b416f85ba0b3206cc0ed028205bc06c4b5b8216029c0bb4569812215a2519c52b1465193e06080e28c9b193c326806296b3) (ReplayFast.packedGroup 6 0x52447b42cd916e055443542b5807a00fc0a0820b828620ba102c141116d0806236846f068507d63748a9b0dc5072601e803f115621740a48406834f00f401f88e910b20524454419390ba0524455406d86aa29841a0806d0c1106063018b150c3105ae51689bf184504160d3844b166902f619e833908f1029e05389a680a7122451889b5163e060417f84c480a308dc0fe85628007155c2d2808900060b32027c1bf16420412019c2e105ca253a018c2050406243a017c84d1092080442a402d94d22e4a006c44d0999002e155852680130c84356800b0ca6002400682250cca00b401886a50c6e11fc0f88be5051e19ca011c47f17c90036319869e801318cc34f86a50cca07d444c84930c8a11fc14884a90c66002c028804f001200340298b23046e19cc34982a5011a18dc0bb81a30cde08e4011868f07e62cbc1a584b9153a17f2011c631092611fc1488501005e008c01983d10a12082c46d861d0c3610fc0b585790b52128c25c869b032613a4222890710f60ad405e81c883eb2d7435284a90a5229541e586650c66002c34f86530d0e18dc347847f17ca282433981f50cf51916296898a8c6718cc295848b134518ce35683218d4a1944257863303ea194423f88990642191433943218c66123444c865108fe00b401880330cc2290414583208c8b0a3452041f58016013c016803100a612340ea823703e918ce32b86330c7f0a444de46338cf6306c32884df1386277427186870c6618fc3238623087e3104322463387960f743198a950d8118ce31986d10c4610fc62086cc8c6718cc54a899b0db9195e00586530cae286430a8993140d195e328847f0cee0a6459186688c671944281865108fe12440058c23107e195c32c834d143218742d484b5087e18cc00583d7140a188c32e483f987a18da403c34d12c51b1617f8b868ca3194441f86c48ca3201c2438651113228bc5918664945f28dc33946518016194414c86528ca3122c0058a3f145e194251fc2a10c6d270624d8ba8900f201c34f483f8d3e002c4e0883f0c2a264c3298a078ce6276433249c1801620fc30a89710ca627045034a37891628ba503c68717b627ac34749c1940e13844e08636940f0024005804f011a18dc56e83d707ba281c5288b850db9281e52886d093b30a6456d48998016194a41fca19100f2ae433d469984720732303c48714d2180a281c9bf145912de248829f153d0fae4c9897107ae0a6c57e43e78c5616a45fb4375892212da005c665001600b4006803103a228dc34f869906ea19ec24689cf03ea0a2c11286a508fa12440168033147e18742d48a7509710dd651b869f0d4a1094636800b0a062864620861b087e110434d8b030c4619bc34384e515c50a4e1ba895284bb0a244f681a104b90736212860681cb281c2348ad080ab22ec41f889880171ab4636829300160fcc4fa8672801712ac14983eb039a0fcc1f3826f00a20154072805100160384277839287d709bc02884ab05260f9c02a89d717aa03961d880e485270144027800b0012201c4ec812505260fe45f14293900e27644eb869307d618dc347866f0ce60a4c34348078a5a1a4c295869f00a2013c29681770c6e1a3c35283d108fe2fa40878bbc847f23a45d6887481cb014400580e50ce619bc34386370d2603541ea839d100e08fa636c05500a2014c02786808adb0194048856d010d09ce11d848704e52fc614d823b051a2fc2111c041007a11dc2398222964b1d242b0c29b0e6d08a60a080ed0ac106ae2428b2482e302a40d5407782e201dc1144c6b88821f9a20cc10b083205da2a7c54f00f531a61b7837a8adb154c03d4551807e010c1ca442f8a962d1a12ac485085d06ae10b806e832b06ac12a819482db15442b6816c98cf017c030826c96c7120c5b18a9a98cb1fbc631cc0b0f2d30ce2418c32834b06ec0d24c6180b201740bb4803882e2c22400c803100123fe11d85828497092412588fe94370bcc50d4c5f91ee258c1ff896a98bb23dc4b3840112c52dde2368b7698b70f441dc43e78a5a0f9a62cc45308aa018a231c30708c5315e25482ff069130166298c0498ab28143c84c538a722862501c49f008600f417f8a0298a3127c237832709992ea62258438963300fc0218398957f048c4bf87c28d031a0434180628183030455f4935926a220c1ba893a95c32ea44d2459596321852231c4a9069109e61ec83730b2a2b8413c862708c614725ddc2ff177530fe61f862a989f138c1ef851c989b138428e4c4b86e2181a4f1caf10275193e4f186148bdb28642f68acc852b0a543274c4988fe142a623c4850a15135e27084d696ff0dcc1ec84e312f12c065808bf116fe142a604c2ff18112b460888ad109ba0eda622c8f70a4223d256ac48b15a90c661818318982f122460b4c419882186260ac30709123052621c29f0eed298e1608a191502298a620c5ed1431278e4b889e2938312644e04a8993de2a222acc6150932156261fc5ef0c312e161838b848f0325240a788668e971d2c5818780987b0f5c56e4afb937e146a1bcc39d06f1243648a88510406243254bcbf505b22a5c57d80df06112bf628d851908c62bf25b5ca9b0c36168430e85ad06e20b045548b6b07f60dda149c4eb052530ee02f817698730dc4160837a96270b045898acc97232e441c84317869e))) (q (q (ReplayFast.packedGroup 6 0x1ba65e2813e8dc7085c4ca46e185de2d522b6c0d11125064e0c9856c8dbb26645e246d983d628f22b6c81d0ada2172368c637027100c6018802e8d9b1c34220870a8d9726c412f46c183c607b423c468788de2aca33fc46d17dd028e34380a2863f123418f430996b22d5c09240ef8e660d3439a40eb8f2211043c7409981e21512015c13903d204ea013c7ab069a1f6200bc0170d810096013802b004a204a00ec0990039028e075886f01de21ca04cc09f0131007604c80a30136205a00cc01900390b760c1830880670b7401940558cfe0152360c01b0249055e0ab87170dee1bfc378872909022c8a0abc34d0dde1bf437a85e50e3100e60ab8141028e22b201bc0370071055e464814d1121015602a815710660584446469b80860d0203bc09f00ed1a1e078869a8adf01940a489af167215ba03ac075004102be05786868d2f092449c4247848e1d742168950807300e401a8828835b06b447e81af125d06b60d681b51205128e4408879048e220a0cac4a310ae239c0a488a681d703cc07880eb112d05e60bc81948cff055c33f814f02962092085c10b1425026634b80990142206234bc815013a235a048c697107a024440a46ad8d5a1b0404e809710191b0640b809110811ab604c80a1012620420aac8c1108e055444f46a58d4a20bc0a588548d4b053c0a488a48d3f21840a488ae8d3703dc07688708d2f0264049880e8d270fdc337896a8d1f05cc0ba8062801712a4005468d919623bc0a088ae82db1eac60687a4812b025404d880c811305b40444687810a0db2340c92d0a4224c2327c3710c9d19fe44788bb029220d20abc67f02b605140ab88268cff01540a18141105519ee4b18821061e25521dbc37307b60eda1dac3dd0cf60dc42fd850d0c4e185428d89ef076919ee1ee8291053e0a6c5ec8bdb0a1a138430a89ef13a2043c33d828508c919ee33d82890f2227b43c4467b850a1dc228cc4e307a61462004c03d001119e6382871307b21c1a33bc10b076119ce1ce8c2307a62622338c39d18460f4c613420d895a0832068c0d1148e05040a488388cdf198451346698bc210120ddc0410376018a332c98909bd0d861b0835b00c5198e46188cb0966234a330c66107ae0f541e887f48cc3198439383cd0e4119861e983cf0e3d197e030805d076119761eb84de88b30a6c1eb811108b109ce08782728ae306c42b8465b86e20bf41608acd14f619642f883fb0b5e0c4232cc2c114ae2b3232bc05f1559080610084d28ca712041a68c028387121c5348a5e837f070c0df81f0816f02dc5a540db851a036a231c97f07de040c231465187ea1cf2327c5c7079e2a12323c3cf0b8e146428d85d915dd18de0838b5e8c630a6457c45c7879e18b428c83cf0c5a146c1e7862d09be18c42e384e50ef60f3c31b862d0866137c31885c70fca138c4f687c28c6f0f3c31684df0c62171c24c874e8c6318b430f83cf15d9171e318862d079e171a318c3cf0c5a10cc3f345c78a32146c2e384e30932112c528874a886712546264243884a09341218b9b0865168e5b08bc3072106de0db8bb28207188c4ed81bb033e0b642528bb70b460e445fa80df02060c24004834888d7141423546078a560cda2c2c6970c621a8a128c6a304a2161459686788b0b181c33f42518d461a343318251182619c2128c28d04a2161430d850c862b009401582fd09020c542cf4633891614bc50f85a5146918c6014802b16c509460148027051a09422cfc3710b3d181e1b8859f0b7a16b4012802b090e2bca2d8c785051a1d4a004c009143516960048c588b47002454b459980122b2216bc00905ad159e0048b8a8ac70024511456180122cca2adc009149509a600482688aaf002450e40b1801202c2184c00906110d9600483648043002401040638012018a299c81b12360c3c48c4529893a2972274cafb1891131600482f31421128e4be8161029e227a24bc4810b6108a62828c4a820b041458540bf817e08a213cc4e304f11196150856088c70fbc232444d890a3062218c48516250ee61ed8ab086eb12145cc42a387a62a4a12ec2a304b90ad61f98462810f024404342718a0228520fac471125107262828bae834f0f3c4bc416f82de239c47c8167108d05be0b7894d029e21b20b7c15302a2215a06dc539130208ec1a3845d04e103363278a18819700f4021834107961ac406583f7060e0d0c5ba849f094a18ec066865f0fca0a8424b86270a7207d2066c6b10196010c01e834107ee18ec1838343094a2dd402480470096013406686cb0cb61b7c299862b0c4e17bc2d485390dc211fc285828b0db211042188375030a08942b940cd808600f41a080cb07ee2a9c01e80430d620d0406583f70c76036c1e58a050c4e14e40b7862d0a76033435c416f94322a9c33e40db808600f41a080cb07ee0c1c1a184a50d3903361a681c8819718ec06589870d21032e57f86950d62012402380cd02ee032a066c6b3019a2a1c35c40cd808213844ed86b68197004c02682c3034e0df401e804306820f2c0248047007e012c17e844d01960ad41dc85d90c3e128a065c8ed148e23ac44e810f025a05bc43a85a30b3202dc075855b0ace033406580db06e2267a226c03d00860d041e5804900221134067813e89471a041608a190dc9113614586830c0e1aa2190c8b710d6) (ReplayFast.packedGroup 6 0x3c61f889fa81af08441a140ad941e2d9204bc03d0d3502560cf8020810f219c0a188cc80fb08cc11a806280d712542708a6a80a30a6c3ca4033879e1254028400995121782001c07d0aa6021a000c009000200cc19e83390db10006019838b071a000c5ae84af0a62002408580ad06fa000401984af00062d74298838d0012042c0ca80ad00b607a409b81ef059219ea019c00316ba12bc2988009021602b4019806b026215fc1168987095a08bc47b894b12d619ec0a982b280d700cc0018b5d095e14c4004810b015a01ac04a821518be258c47b8911119e252c45b80a104ae035a04ac0090152042c5a480f1011901ae004810b136600aa019c00316ba002408584af0a6202b414781370065000e004810b015a12bc1be806b071a0e2c1fa853102ae085c000cb75040e1b844358963116e23dc4aa8959012e05241708003000215945a0406b815a13bc004810b05160df419b8157095a085c597834506822eec17d838f012a317c43588b711ee046438e87230e5201ac240802c826f02b40048a8f03d20c045cb831a8067261c19b828b06820e3c0198c5f12c6046439587290e3a1c8c37f834f11ee22dc4dc80d7185904d623f89c481cb083c10c8478815b2c242578009015a2d74298816f06960a2c07283cb06620654112839b026e1c42072c4af00120bcc57a8b09015a05bc1a5813916ba12bc29882ff00120a2c0ca80e5026a08940cc871081cb0b642528348815b12bc00482f315ea0394056800515a50396257800905e62bd417f81b90a6100de5ce8037116a052443340ad82de2c24257800905e60cdc4c380b501ca276c148834b044a0a2c1cd80ad03c20cc4068827b0612012c0a341e182720252056c135033202b439786650e51066623f8b67189105be58484af00120bcc57a838d03322d74298830d03d602140f0833302dd06661c7838d095e00241798af505fe06640dcc3370a3e1b620ccc6e302af0a3c157414783ca0aba09cc32d073104de23f850b0c3a187c2d4853b0972100c248872a826b1244247872c815b1c943974095815a025208ccc5f0e2d02b60568c24820f252c45b816110d503c609c8015172903b624884e881cb06e410940d9893e3022057c3051339026e2408316811f0f44072403380662e740a9814d1149022646a88a10292212a01bc14d02a220ba019c78111e9002627a84ef006e002409b84ef066e026c00484ef026a04bc0448033011d026e4d98008811f022400484ef026a04bc1be89b3104223dc467896b124222dc04d806701da036412381188113002409a84ef071a0cc40834065828e054441c4009801213bc01b405189c2274a01bc4f302ad00261d484af015e13bc1d58b07075212bc004836d011e02ac410888b11ee21ac078805100ca02241c6815112d500261d58b07027213bc4c38359006e046c08f827d04f60ae40048331065a0ccc0468b91033207b215cc30d057205be0b781ee85730e3408342b38e2a1c6c1e7871684db2c9423282970f2d091e1e78712806b00ec01a885a845f0bbc159422d8c120ae210ec47705b907be0f7886a8417257c40f830f12a507b6236847104390796117822d00c506b6078888083271e9422087a682f305e419f8147029a224a0bcc8bf113a056447a40338066230444f815911f10506055806e806700cc0a081471171041e048805111ed02b60a8814d1061025644f88f902c6211a048c0950121014610588b6806722540a688d0804b00942778610804b00940618050804b0fb40198025095e0bcc057403389de12bc012899909520fcc2b68051006600de00c8b970d8900ce293827b16de1ba2012c4f30066021401240338dba0094056852309de2f0c02889990262197c5a884af02ae05c411b81e70426083c0f681fd10ee11e427a8335014600cc49c89271202091c4b04033806e00cc0508aa2815b13bc32f84af0a4e12ac0568156804b009417f831e804b09b4083805109de2f0c01289990cbe148c36e8b51095e13d40ab80a303c205c411b81e503d6084c35681fd08f200dc19a8033032623b2019c1ad079600cc29b85770d0222dc488817912090bde34f88ee84db1b7409f420580b209b2083c4ef17d501461f68051010a081417983b1020e19dc09c42cd8dda1bec38885e50de50226044886a840b01440428204840f0bfc5ba420593322f1402886d10635025604f809483ef12340fb40ed81da03dc451405187da01441e584af133215b45e284ef17d604ec07e8205040d07be2b4882081a30b34467405187da13bc06881ef020e18dc377865f1332131409a8137136612bc5f58b450d5a00c4410867b00a221aa0f7c0d103de102c08382f30761082e07688210ade21aa0f7c3ed01a2041c27783b105ee055e4b18921096625b2068c3ed01a105560aa820b1076052444a40d1933203445e2802a81a313bc25789990ada2fac5e2813903de258c27780d1155e13cc4eb8ae90dea198c49081570966050c43441ef969207bc0e880bc81a300c4068456d85e60db2105c143028220c20abc29102ad081e0688962840b311410288ce81a31c041a68708806315b4068820b148d00be018802f040e245a37ac8fb11b90cfe466814111690b1644e816110890ae618d82ff05de0b1415c833e840f081c48446f18b1a0d12377c04d00920ec2109c213046d)) (q (ReplayFast.packedGroup 6 0x99e3b081a10eb21d8c133875707e22a642d88a190c3a17bc231875f0eba2d0c582426783a6099c0a9876103421d643b1847f0eaa142430d85a1060e12a45328479091a2d0a133c1a10eb214b45eb41dd8a6225aa0d0c7630342054c3a881dd181611640ca41dd8ec606840a981dd0ec228b430a89ef0ea2099c2d88acb0329099e0ee81a10ec6054c3b08a2d0c2a1d440028731032a098e1e885fe83bb14ac3b181a102a60cdc3ab83cd14122f2c3a941a18ea21d8c59681950b620444616875481ef0dc417e8a7e813f03dc04f8570833b1ff415c860281bf282c0d084a7033a077416b80df04c502de1248267016d0bde4958249110d08660b482f70802219205ac9cb08e60a3c1cc81df151e27cc10c828f03aa17740de80b5098208da08dc11b11610e66042828f03aa273a19fc291067d0dae1b58b3a872b180c2ea85a114f6093461c421f856214a410f430981ba0e5213fc3a70a5e0d7c30040318062055c13f8308871b1b3c36986bf187e10ca1c5c6e50d8e1b540c086b886cf1aec36486d703021b9a040c0810716114c22a83670a5e0e34211438f89761b02040c38f0716115450180810aad0e3e1b384890abd0e36501868e871714bc4fe4359874e0092123c231166214ac4fd849d048d0d3e01f8a4e8693281421b83cb14ed02861ce80a0812b15240218094867f043c327433d87ae0a6c14683eb01b61854313897a84270f3c109413b827a04ec5a480c1006101ae14d83dd00d502862ec853b0b7e2cfc2028403014227fa0ebc4e314760f641b9860e8043075c010432f865e19e219cc7f30f3600b43b6433395ba1cf2197c32f0fa60f7c3de432f87ba0f6c3e3432b891626aa110c1e916620ca4110432585421cfa14ac2950df10c5e1ee83170c0500b6088823b051a142c016861508d22f9a18fc2a10e710c5e2ec862d09bd0c3e3a28a6f0ef509961b78204837703543be41b18362162c132410d84be04340dd430582222692180c1cb14b50bce06f839285e3122458f42ef98421ef2170c3e106a50b76238847509990b162508bfe85731fe41ed87fc85670f74107413587ba04d20a6c2b3113605440a6882c8567218c479429d98360baa149c29b0f0d02b624c80ac839b07341a0427d87aa2ad20cdc4a7033501de07b807684f319d4333828d0d510226101808884c30134023836c836f06dc130418f831e07c212bc61707ed095624f8479048f0c9c269422f864e0062116c4bf0db106b65e682ff0c1a035a079c0f301ee06b2079c8df01e621d2115c88905262592112c5730de1085e1d583a900c5085617183a484272a2433440ad853202b460041f583ea1fba108c5e50e7d083e2f584d90bf1081e1b983710f5d08162758698812b15245a982d5012907d63a3829d0ef9066e0cd8451087507be2e683a483db12842458231166a134c21f834b04a907ae11d827883d312841188b0c808b18c44c1804483cb1e343ed82990e8107862378473099907366288bfa8373195c58341a58fd62d8c3ef419f98ce195c102836c8307221434b892682b71f143c4828d0ead050e0a188e3028622f40ad884281cb0394157414f899614c20a2c18d0305050e0a288c50286214a0a2c145029e20da0cac6f30e220a3437d4077836201da0abc6a5058a2f3a030c2f109fd007e16482c700c2007a05fc967116e0e0c4ac40a1814202fa041c91f123a0ff446c40458532184a01ac3e709bd00be01a8a01008a00bc3df878d0fb61f643eb870909c612445f8875a808b00d4500802f0a62055c01a896718ba0cac198832f12b201144d4865701060c8445b83830e09020e07e89e2805f00d4500802f006a054c3ed878d0e120a6c04189328127024c0ca83fd07fe256a049c8f111ea0fec476402f806a2804017408388ce0aba017c035005e0c1c50f8b3101260f1a017c035005e0c0c310814706ae2f4c60b808305d207d2017c035005e2612010c1d3004106564af840112c900be01a83071662067c183848b093e0f1c59882af028e074c2b08195027e2d240f182ed057a0b2c19582d516e610fc0d2802f0e6e1d243768743053617ca0cfc2af11e223941368703073a1c120cac0fd166206542bf86a50e061c0438887050e1606661ce8a62832b127c245819509da2dca0cac49f06560bb415e415791ee259c1fe896a812701bc022c2af10d623dc4a5826d14561c4a01ac0350a620114298809281f32b4c5384093944e0652022c8f712ce0ff40ca4035808a00d4550829103aa0a1c087866f0f7e1f243ed87d909c62af201ac661008a0fdc4b288f512d603e4200895f0996131c25e84c3123e25a404f81b305ce12bc0ea89ab04560ccc192857d006a16142a14045808a1e540ab80450fa2294c3e287ef0ec6024c298896702df0e743dc40938476024c5e587aa81270dcc2718a5f0baa07343f0404582ae01143c4878b15821e5a022c16f1276238420083fd01f224e449e894106560cc42988937006a214425784c709960b7c2c28093127e24540d9804482df302c146816f0eb106561fb896a82df0a345bf875682af1efc3e487db16fe1f620a9c7d90f1a0a343ad4019897a00620a3c48b13c1035e24f835701ae291203ac8b51772233200cc4c308f1005e00b8019018a01d209cc8ad0296251209bc49f069104663db87df05821ea2085c3ef0781) (ReplayFast.packedGroup 6 0x1a42ba817a83931da416084850b5a2bcc17e8311013a0fe4335866d03920d4c2da85b30a9603d42dc89ef168e2e4a07ac371058230e407a837683172a6c3b7417b82f6062a0edc7670ed21dac5b5876e839b0bfc0ed4197879e0f7438441778f2a07343c681970a5605dc3c481f30f26118c3c88a190c3a16a413341f38df61e2c1e88aa90f0d05de0e6878d032e14ac3c9834d0f0e28641ce861f0a7605dc20141cd8a5a065e19b8789095614941f9878b095614941e58196833f0e743c3419794121e520bbc3d50df505160cb814482b709bc09b41038796040c337415594920dda0a6c3710f75050630585c6827b10bc2e5413784da28a438940ff81fe284a006c49b06d20032092cbdf09ba0a6c55d41219466122c12382aa820f127419540f787d22a52010c47508e202ac038400f801e008205fc00f042d00be007802e802f003c00b407d801e01f2058c00f04390226007868e80c7003c1b04055801e18ca026c00f0b49012e00785988093003c2b34047801e158a022c00f0ab5010e00782688083003c2ab403f801e02c201ec00f06c900c6007806280072084001886a8033297c1a685d08027188c16c84f70721004623e8c3080130f3c0048402801f010401e803f0022004c007868b00322c6420881550c75006620a840f069d003e00c800f0d521a0c5ed86908033004c00883c480271aa40098011116219d2009c121001e199c009849509c22fc431d40138dbe0cf432440118c7600440208049008e07ec00883cb001e144c020834b008600f401f80130246055c1568291055e25bc00c86950d3a10cc316853b08060e6c01885510d1500c61ce8682803300f401f801100320102009c0110026010401e803f0033103c19040138096011c01f8049007a0134018800f0a2601041938321003214c2008c03d007e18ec01b863b001e010402480470086004c01f804d024e200c0bb8397083600441aa82c317ba1af2008c043007e0f7c45a895707062592007c6b1017e0224296852b0092011c0218011001e00f401f8045056a1484092817700a902fe04480bf0a56011c020804d06da032e25489ca817f14b4044c0890c8a1ac202ac0550c75025e24280f681131ac419b80970112190204bc37d0dde010c01f80be811300f40208049007e2c1c1904041820e010404486a10d521ac409e80968113032c020c107026e18ec0248047028205dc0208011001e00f401f809707e604940aa404197d60a9c32a804700960a9c11b80490c8a05dc020803d007e21ac49080890c7505061f68096820f04dc0a0815b146601240238043007a00fc025804d17f6088c0a681070c9905360a6863a82b7050409b894a829b0a8432a4141808600f40a083cb0681050609b8141007a010c5fd8307039a10fc5018367007a010c09b86a917f60c1c24f8201012e12bc024803f07da0fd45098321029a190450486428283280c02189c1052204dc01e81cd17f610fc183838b02821adc35a86b3092a30720a0c38d138e2aa450286c2826f04dc06580970a4204dc024804702ee00f401f81570c7504de04b8141026d05363258a030c79050629786a10d5204f61e583e50d22083c596867c826f025c1f686b08243010c02084a50879030e09e80c3027d04762798622806b0bfc01a40cf891a074c23c40af810a1b12022c03d0086025c62b8260806b123423c4027804e266c0a9402783e609e41fc80450fd61d8c0138987000a056c3a381950f720a5c24983d506de00d41f98a98806b06546328531055e138c4058604804f261c0f980450fd600d463283f9004e056c33987b8806b0c1c1f983c903e61ee41fc80450fd61d8c01a80af02b60e7401283f30cae047457881950372033c1ea814d05ee05045cf819e815f0c1c12d4035930e07cc01a83f30f720fe402287eb004e056c05783d5032902be012895d02b501160f982790ec608ec022819517fa043c090830717960d8c598808d0e8e0a5c30985930b421ee405782bf16c2299409b83ef02b50a7624c8c4e815f07cc13c81950ec608ec354810f023a0c1c4fc8b3100421d1c15e82970c260b5c05782d5141e31940ad874d0c5e313a022c03503e61aa41f983a8806b07cc13c8aa707f231941838035004e1fac0d08b3104761d1c0ca83d717fa043c02284e309c2056c23187e6806b07cc6328279060e065402883d7006a0684598823b055e1d1c4a283ef02b6138c022810f078d00d60f98c65032a01441fc8531128e0abc0e88ba708f61fac1fc853118ca065402883d7128e00d415682af087e2c0c63587e084f31e540f9c1f314fa318a133c0eb0ca507ce0d0828d03e616c44c38b2d1796056c0a9816b0f2507ce18381a1051a09e424381f30f262cc41d483cb07de056c0ca84e308ca2b1a0f9c1a1051a07cc0a9816b1432056c30a846312e21e440ca83d7140907ce1838625032a0a740ad417f891608c45f9817f03e5068633387630ea206843ac8267060e2cc4398839918160a6424c83a90796146c3138539179628642d843a993f2074c2b3439983421d6413382d787e627ea133c7630ea2099c605876103421d6416b8987165a1d5c0b5815285af06843ac83070ec616c450c861512e21d443b1826718161d840d08759032a2d34175865d0eae18940a9426784ce06843ac866707e6159a15cc3d5131d)))) (q (q (q (ReplayFast.packedGroup 6 0xd2436680810e1d01b658b83e500da0d544ba830b05d20c645bb831b02522d24052841f0082066c16d414d8c3618a454541458b7216844b8861b1515044e297811309fd046638987110e1e140c610410982ce059441740f59072058c44940c39292058c42a40b385421fb2053c1130a5e13f426a407b83be063a03cc24b11fa0934491406390fe21f41018822809f07541438129003d00ee03d8940803f0f0c0ea81f7003e013c5e183a700760e6c09e8063082a082c07a879f0f3a1e845ed87aa80c700ec4b5404f807607545f6813d03b900ee09e801f0d0e19fc01d80c310062d6c1a2403b874e0cba00fc6870cfe00ec00f804f00c6029c1a24063803e00ec278841c809f07c4027801f83aa2fb401d8aa1003e107c539810f027a048c298841f18be1f6c3eb87d90e1204d43e4401f83aa07c40c281f7003e1d543ae87630bda1d4a00fc1f103aa07dc33f8bed003e26c4148803b027a06145da806300f210fc21d8287024e060c08c84b30a66064a03cc14502da303410587e307ba1f2a031c7ef0fd61f443dc87ab062e1c4201dc13d03aa2fb403c803b00c613fc20d853080c707540fb8bed007602cc0df810900620d6c0dc403b80760e4c4d9813e807701e40f880631362075427f813d17da14c403181f100760554365403b8cfe09440ea80630d0e0f041fc813d05020ac45f9832d065e255c47a8965123e00ec4964063827a07545f681bf05020a1c080817f0a6205341358062809f013c09f417f88420e4c0174079827a07545f681f70d0e19fc0f881c105ea115c03c817f06460b64017417f83e207545f681f700f213b4210415581fa04fa03cc2f5038201e208cc119034905360df8a79027d04f633f85250a5a075434381f717da0a1c4fa813d165606e41a2413d8cfe07540fb8bed027905163858c0d0e2104f6292852d03aa0a1c4fa8b81027e03045d184ef00ae195c0378093006e1c22092c4890639047e33d879c8227044c0848054822f122c0fc41138a5e044a08ac1290cf501f61d683af00f9044e1af842281f701f426740f58fc61f4c3dd89770f59023e4d0861513de023a064c6470c4e26042e385d90249031e1ce84e3079e265c0eb85c308c2301a05cc7070eee03543de409f86ae2f22038c49f00e10276250817e812f144c09b409583a6051203dc88b049224c203cc08916e100ee01d82df013d01ce3df83df0fb501a63ed82a105360a7c3a0878d05121de2014c61d1459001e0038bcb0052001c05a879680cf0e9c095841e80531c4c13787bb005211f43b2802d0fdd00a640284830671001e3dd807302360a3c0ea87ad05fa0dc408b843f0172001c458810f023e0eec2eb806900f2122c04a88011009001e04e80b906e21eb4160811700e6025c1bd80c70b3e121417e8029087e109428283b30fd201ec3758783094a188c11c84390ff20b2c58e820509d617a42d585d50b3a2b3457983bb033a0adc0c38067000d01ee03987ad01720dc4034807a813b0dc43d680b90582045c039809706f60a3c0ea848505fa10942828441013a090c06485ef00f22b342458245100a08a430d8c468193109430e859d0a2208e43c1409d80e60a3c3d683710172288403483bb021e29ca04bc5b913de01ee1dd810f116101ce014879680d30b042eb85d50bb217bc2d0861f159a0dec12685108053045c05c813d085601cc30a8029068e1fc2014c0730c2a16e42d58117027a10b405c8189085600a411d82fd03561eec1b88af3187203d41bb8311013a093417386eb0a7e152c5a3807b00d22df2039c7bb0172045c09e87ad05fa27bc2168187085600a411d84250a0a0dc430183bb0b06044c08a80c9070a0e04214809706ee16f42d085ad0c362bcc0d5809d168e1bac03940c98172045c09e87ad13de0eec08a81130476109428283710b060bf42168187085600a4064809706ee0b942de85a10b5a186c57981ab013a2d1c375854d0b3614d42148435059d032605c8117027a10ac21687ad13de180c5e382fd01920c442d6861d03561fba064c11705ce02e411d826f029a032407a80fb0b82161c632824e829b0fec1d28bab0b9104f63d6818b029a11a422e80b904761eec212850506e20b0432d8375159a10c453d858302aa17c41c085af0b760c4407a809d027a08520a6c14d017208ec2128505031606042c1418b817217a40c58acd0f7506ae146851083171fc4146850e83031eb44f78117084a141417e84850bee1eec160865b159a10c453d8bc70cb217c417383810b5e0c4404e84b105c1045e3d681170172109428282fd0f760dc418a82c1089a060430c81ab14b202742f485f1069a0b8c4f785bb077630e407a8067018e062c0d783db06fe0e042a38583047608f43758006835f045c3dd8371089a296417e81ab013a0d3417186190bd227bc1dd85f10b7603d403383a51672172a0c5c2c108fa30cc5a382430a9a0e040f7417b851e2e0a0a8c15110a1045e3dd87ad06e202e4212850505fa11340c0861914b206ac2f485f105c60fec4f785bb077630e407a8067018e05ec2e7856b074a0f6c1c088ff022d05ee04e85a706a502e63b3876905fa05ec2268619035602742f485f113de16ec1dd8c3901ea019c05c854f0ab905ee3b381db02f618740c5417b8ed2121416082fd0bde16b4566831115e606bc04e82e50392) (ReplayFast.packedGroup 6 0x1ef43e28171136e28b2012cbeb04f62cac5a4806f00ae2e8c09f400397d60a9456980f900b600a405a8af507ea00940e2806100fe2e8c001414d82220532064c29b0191059e1d5830881af0bfc06b409d83b202720b1c2a1053905364d0827508ba2b82050c3cd0141052e2438304828b12240d640d78912035a014c0290f6d02ce1ee853d1879025e6148540805300a43f580970f2602cc0a687ce816705144c387c2812f052c3a281450f8602cc3f5833b0fda2f843e78371012e069c3f284e502cd052e059814b0f9e0f443f585fb0c4e2b743f68aa901961ea20a5cabf028b0514059839d07aa1fac3f6814b0f9e17ec2e183b90ef605b43c9814d805a1d820a5c1450fd602cc3f683d50296143430d85a10b8a299413e82bf0ef605b43c98b8901660e743f5850d0c3e14ec201834b0c3617143d4848707e60c1c50b89bb173e0a441658745132e136c2c7414b8516058a0a2c0b3073a0f541b787eb0a260a8c2718ac1151a05344c787cf0b8a0d2c1c4814b158e121c55381828167062c3f680b309c600a40a287eb17b21f3a0a2cbb50f26062c3f680b300520f7c014818b0fda0a6c3f5817f0ec102ce05987c2805b0444016828d0476117422d82770b2e2e4a059c14500521f5c3f587ed0ec202cc3e78bb1162e0f8c3c98ae704e61ea2059c761028a1fb40c7825300521fac1da83dd05160a343c9830f016a02cc24c815e831f051401487eb0ef6261c3e78c2f0fd9062e32287d6828b05143eb40f5851e03d20b8c581167a1e7a046c17106621a3200ac0150119001e00387d283130dc4271839d0425018e48680630492213c48582031225061e1e583c30cdd060e3d487ab02d61eb2048c7b90f8a19c43ec401d803a0cc4048418188ee2c6a0bcc12b1265029609380a48187030c452416784ba1dea0afc51b183a271c3ce415d86ba2dea09cc2350db502ee4fa8037017605e207acc37009d033609c896280db14bc0364065806e04040324087810e20e40af8854810f059c0ae88c680eb01d406680f480cb019445f884502ba23d2032c065010d05fe06d8627051a2bf4506897a82fb0bf462d4151927a23845a4815082ef14e4286416d854a26f20b2c4410ca6273450c406d84fe108c036842082c72804013415997ba1eca0aac789033e1e320a4c3f906da024a0a2c52d066d01e603c84a280330e741e68018806b12a401a400f85a6003a09cc95f0a42250a07dc49b0062113c07d411f87a20f5c3e9407380e60f541eb87c68023110430c85b70021001e00387e282330a6c08881ea81e3264462740df82ee0aaa06cc9870f1503360ac815d105d02ee5a4801f8afe007a055c231169100e601c88ad027205240b8885e814b04bc017409b83761f12040c329015627dc038406d86be0fda001cbdd0636047a000c0010e021c44001802900da1c34040870501361c1c16b871314320f4c2ca409b8e06000c0408705073a000438083cd12ee1c2a040c06d0e1a00a400187030e2202043838371012e181c389409789c2069a040c06d0e1a00a400087010e220c1c4bf80f10e26048c4b98b31026d01f62ca8a1880db00a4000870b0896000c38187110e02188c0cc87048053000c38880010e021c0c036839d0e0a00a43858b6b08c61c1a036c7030e22000c000870100521c2c5b58a630e0e118c38240298e22000c3878a2d0c3a16a400087010e1a1b34329400380021c04381870b0e12000c13f852f0e0a0dbc1af8029087e114c22a8a590736022421140298e12000c1af852f022601f426a400380061bb4387849300021c04381870b05821c2438886390c6a19143898a19019a31042f6861d0c36185421f844708921b342d685a90b4225c4311809b0e0a0dbc2718a6318d209c44e1839f02fa02ec12282990481000e00087010e061c2c16087090e22140437980290e1e19140018a1918821bec30d843f0d9a097431186f904ca1c12014c1d1094214bc24581ed05f611e2001c7130e161c4400087010e061c3c50c8c410c2a10fc366897116060a52000c00300022ca4036870900521c4c388870300060f2c1f787050232138c0a28a65057e3052014c0cb0001000e000806d0e06032c38387130e121c4454384e10e1a12944e5400180021c3c001852b00062f5c381806d000200a438887050e1e12243848707079a17ec2e185e3131e0d2c17f80d70596265c58f84e70e1900a600180010c0e1c3a001c0010e1e1bec03687090e061c4c0018711130e1c1c0cb8a870bf6117c27086270df21c3432387fb012d000e381806d0e121c141ce871307a6138c000870f0912000c1818711151a05145328ba50805000e38287130e121c1c1fb80c705960362000c06d0e12020438980010e0a05ac388400181021c4c03687090e06000438380290e21000603680810e2612bc37d8709061a1c44298819508fe25045208a99131a04ac098800118ba0cc4001402989221bec23f8029183e2a1c22f85a90522025c27086f901be1c32040c06d0e06020445987070e2228b430d837107ea2d741488a950e1a1bcc37d850715d60b345cf86f881031c243828711145a186c2d08a65057e0bfc30f853b091a02145c4831d0e0e0d2c1e6898e80db01b4322871280db1c44036870716fe1c1438584831536187430a8ac50bea25c417f83550e1a277c05a8097095a)) (q (ReplayFast.packedGroup 6 0x154193813b0015015603d81b8804b027404d8513176a009405c804b00520ebc02a4025813a026c1478513015602c40128a728163018414781830b1a29bc0ea813903ae072408281e88157026c5da80010f5622c408787a30f4202cc39c409d813a2ed404d409d80021eac24887a107ba02ac3b9809d063e057a055c7ab096e000204ec7ab08fe124404d8a6f04ba0a2c26b87a68137027404d899b00020f743d0409b8f0a000404d811115be2b3c3ce409b813602763c2809d01470a6c000409d813a1eac3c2817f0ea502763d183d70001026e4cd87a0812b12ac2aa40238f1a008c3a0409380021c940f8404b82e605d40258041009a105c02b803880b71e5c3a48b230ec900c602d80cd0292035c17f81d303c61834092400b8176018400580ef00a6041c0d4809300be1e84029815107ea1e7c05d8107034a10fc1e587ab05f60dcc14788b11742043c0c283bd0062175a049c1e7023602c2029c15107ea02ec0298199019a0bfc0ee8144810b09bc0904081891e109c0888481069a05f42eb85ad0b5211ac1898bf9096a072c0e784450af501de14681a080bf0fcc0a8404f80f607b4038404b82e6013408940318bde2e343d24025803e000c065401f851e02ec05c807b03aa046c09c802500ee06bc0968031003e00bc02f8083017a0714025809d009e304427c80630219017e0008397043600da00fc03103aa01dc0d7812d02f6009409c81230236007c05d80b909ee13ec051805f07ee24f445a8969125a22240da80b680bf01ec0ea805f017d00c627781d500ee05ec08d807b0062017e0c6804a806301dc0128085017613b40bd81d5027226c40c08c1101ba00c4041805f027901de01281d5027202ec05c814f00c2026c02b808d1396077c03b8081010a304406e803105760b4417c4085817602e40174081817e2d3a03bc06100ae01ec5b4802503aa04e409180bb0172000403b80bf07ee00da03bc025011a077c030805700f62da405d80b9000200dc57b802e804b075409c80bb017201ec5268129134e018407f81170d96304200fc0bb017201ec0ea83cb003e04ac09c8a4d030e106407f8392803f0a3c1e580bb017201ec04a8081003e2d240558187010a04b40fe81ed0b4613dc27c8093004a1ecc11f80771249007e0ce801e812b02ec05c80fb018a0f2c03d81d50272061c025815d013a304404a80dd006103ee1e580fa8303060c0308181065207b20e4c07b00e202040e441f780e202f44fa41f3864200020b0c5210195042659680ca81f700dc000400d80f6003407d40c3818604244338161116907c63ff83d10ff907be3c6816b0f1100261b883a106a200220e6ca2d15020de2037c1d515420cfc143406d80de0732001c4af000500a6036802882bb05740144139827200a2083c107005107b6162802881f703ec01441eb947200a2055c0ab0051029e0538028824b049401441e9843e00a2089c1130051045e08b802881030204014409f813e00a2038c0710051078616e8028801b0034014417b82f600a2090c1210051077e1958028813b027401441dd871e00a20edc27f005107661b5802883af088401441d385e200a20e4c1e900510716117802883832efc0144145828a00a20dfc257005106ee11680288373095401441af97da00a20d6c1e10051035e06b8028835727e40144147828e00a202ac05500510416082802880a7014c014404d809a00a20d3c9c1005106966288028833f2cd4014419d95aa00a20ccc9fd0051012e0258028832b0bb4014419393e200a20c7cbcb0051062e4d6802883072cc4014416993d600a2023c047005105464fd802882932db4014413f96f200a209ecb73005104ee58f802882032cdc01440f98ff600a207aca51005103be519802881c3290c01440d5946200a2066ca450051032e2578530817714ac01440b98a5e00a204dc4c90051023625f80288107127c014407f893a00a203dc48b005101be244802880cb1154014406388a600a2030c2310051017e1ae802880b70d5c014405986be00a202bc2330051013e26880288073135401440038c8a015c02c800301961ce4000873f0e8e26f4152804f00b62b4c0148c3715ea1d041e8834d18a6301408d85e30736038420380390a42023410c405987e60f0a027cbb5009e015e15389bc809f00041478aa10c8a013c4a08521027a03d40a8404f851e2a84001864502da015c02783cb01ea02ec09d81010182237c43a82490e61013e1478aa10522046c001864502da032c0148c45009e06e45558521019a22dc07780d50ca1015e00180cb051e05b40b4813b0e7e1d1c39c810f185a1cea001c9bd03fa015c00185210a5a30dc569816d0236038414780bb0001015e02b80030a5a07f463080f5051e148403d81290509015e147800300ae147c4e581d500020a94290852d03fa04f41438b49023604b403f803700ca13bc070805f0cae0524112875b1616018a02bc057051e05b45ae828280af00040ab828503fa2d240378059051e01ea012c083171e1eca00ac0e701d2015c00a40038c8a18444588beb07960a940fe80290002000c4908123004a02d419b810f0522279c03087630eb21d5c607875280c3124c03080b9145a1f6404d87ab0fa22cfc41888090902175c0ff846a8173186c30a858913de0edc05c8777106208e4101825880c3) (ReplayFast.packedGroup 6 0x4440b885db141e004c3b183010e8d004e17e8077029500463e882110eb1003e001800f002219140ed80b900960754001828f0272046c00080e9039202c415881568023000c03d801102a2041c03f80bb1396002c193810116aa004c08a88b080270044001815100fe272c08380bb064e01ec0808b55001e046c0098a25018231740ac40138022000c0ea828f027202ec03d81f703e5004600780031162304400f80b0801f0754001828f0272046c03d8a6f02da22c4038801f001e004c0088bc5003202fc032805703d5006600081bf01c600da008c003027200443494013800601ec0ea828f027222c400f80e10085004627f804d01ba059c1c98335028d003e458801f02da012c01481d5051e04e4004804303b6046c02080e30316097a004c063075a044a002c371079e0502001c019000a000c00780110012000414d8a990796009c0764005800a004c008800908fe056c02d400f8026000c08480130012008c0168503001e1f4c4e189dd09c61f3408e87bc805b004c00787d301460042011c013001e1f4c00880a3001e004c3e9800900460024007801100261f4c016849108fe01dc3ac8a411506145c06d873f09c2071c2fe8a0b0f9900b6007801100261f4c14884910006002423f802d00ee29040768a830e7e0f2c27087cd0206066c01e402d80120a44009800f0fa6008e2f387768027004c002c0050005004e0008011001e29f439f800908fe2f943ac4011801e1e2c53e8011001e1e2c0048797133607ba008c0d9001f004c0088019001e1e3200cc0b50005004e000801100321184248848f0046004c3cb87910c2a27bc2ef878907ea2a5200cc00300320d2c57f40198012015400c402380aa002200cc3d100120fe4008847f0026187430f85a90a7612d4201843f02aa188c07540138022002454d878e8023000c5968001001209bc03b80110026000c17f80090002004413780030ba6008c04a87da8027003c3ad401187a2023a007cb2d0007004400780030f62002400c87c9145a002c1a6861f0a76000415c87bd07ea0cdc00987cd02ca1f2a001c0190022000c0058009000200b45ae8291006a0f443d98c350f1900d60058aa90f0e01dc0a6402d8002006401683db07a21efa016c0190022000c005800915521e1c3d787b300ee070a00cc645002300443dd801100020024007800b05661ec2008c00b001211fc284861d0b5a006400882fd15222aa400083dd0fc50046004847f0a1218544b8800f0fa60124004847f0016142430e8019001e00b43e680110f9500b62d4800908fe003c3e98bc117ed0066004847f0a1218544b88019001e00b43e9803507960fa41774035801e00b43e9800908fe142430a8971003200d407b80498f7a0bac0004035801e00b43e9834b001211fc284861512e200643e689df140a0cbc000829b064a310c3c58a6f00ce0a22016c00b001211fc284861513de0eec087802d00022f1c4588796805b002c0048aa907ba000200cc0090016003c00c87c90fb6065c55440198012003c00c811f00010066065800b100e0d3423f85090c3e14ec30a8971155225ac20387d30662137c4f48000801f003c4cd800b001229f43ed86ab0d5e1eec51683070c3a186c2d485a100321fa43298445088600b408587c6805b28b430f853b0c3a16a42d6834d057207341ce8409092e026200cc7bb0fb6118c3e38a670fc5003e004899b001e1ecc4c3816b0f5d003e4c3800b0a26266c00780730001003e0048a190c3e14ec30a89710c3a16a42d684911842145450287bf0d0a1a2427287c1069a2c445fc8403080e1dd421f81b307460e8424b8b0306661512004c00f0fde006401a80090122002a004c02d0fa200643e2800f0fde00d43ec8c230c4e275431485c50c5615e431683d309c6124435186a70f72031c05085df13ca062433980090596094c13e80d308d20bec1a5820d03ea2adc3a3822703220822016c019006a003c3e287ef0fb2308c313898117fa2a94000810f00a200b201ac0ab000200643e2800f0fde02cc248876302321e5405a800b05fa22c44de810f052203c45934019800200644c387d0805b1e543b1802714d9006600c87d9165a1ee400c87d9001e1fbc1ee800b0c06176431680f70fce01ac219863f0f2900663dc800f0fde03243ca828f00dd003e28980030f2a006402487d10f72003c1ac87d9000204441e88acf0ec6176c11d8a0f15ae00143a3400f8ec6144c0018019005a2d741fa8005006a0aac179800f072100b632280030f2a08ec3dc80490fa2144c00c802d000a00043a3811117a22b5a024c99b0a26000c00c830317ae29540b0851f019e0122059c3d90157266c3e840558002000c458810f026a01543dd409d95361f8a04dc11f013a11640558ae5013603e43b840ab8c4e271c0bb800b0516064a04ec79718ca023e088808f0a19026e22c8c5480db02ec05c87d30f92000404d86270a721d643e8833d0f162864036800a81370f5c5728a050eee03e43e640258fb21f9c58787d080331fbc53e800b004a19143ec87d10f8a00643dc408182de1f12016c02d07b60002016c7f707a20002012c645130e0004005833707ea1e5400987d90fa202043f3400b8f5600043a980250f5a002c3c2879d005a29f43d0405588fe30aa005c0250f5a000c083828f03aa01ec0a88b810176))) (q (q (ReplayFast.packedGroup 5 0x24f4001801d002a0efc0188083005e0ba404f812903820d0c1648b2b011630ea00ec003002a001c03d801d077e06ec041818f0329007654c830b058d005600f801100020f5c00a8253000e13c4010812f003a13bc115401d800604bc09580f30262001c1df803103762e3c492801d0361008609180270062017c49a4015800e13b400a401b8a32007a00acbb5004e019c0288307002a05e41e34015800e13bc183805100ce005400183070106000401381ab030624cc0dd813d0042055a00ac0030306000c073805d01d2006c561800b13ce007c008800107ae014400a81a302860354011403189de001a011c39d0f8a01f43e040118062003c001801f006201ac000804100e60124008802304c61852018c00300fe007c4c38030800f00cc021800302d2001a021c069009a252a019c003000e0c1c0c1400595b2189c29c850d0a1201dc22d878b000a1e1a003c0030066007c000806300de03d400380430016286430a8971140a1f743e68b6b0f69010e00180428097019c028894a8067000c019804381ae0ba405740338006010c02580f50016007c02087d10fce00cc3dc404b8086012c038896a80ff063c005402580060104271801f07a60dcc52f85d50b8a0e1c16585d90c5a069c01240438ec6000c03d8041003e00045da83d7004e1e5411d80ad0e8e07445d34035800602e2018c0310082121c284861b0b42010c53380348023004404e40738022026a038c0110125001e008800680df0044349406b80221f4a034c011026d019e008877e80c7004408f405f8022029202dc01101c900be008802e80ab00443304053802209b2028c0110559013600882ae809700441fb404980221e5a021c0110f8d010600887ee807b00443b2403580221f8a018c0110f7500b6008809b003d00a601b812b00e9008e0088748803f008c00887db0002007c14d806902461e3200fc01f176a00a200fc0110fb6007c00184e509c21de407c87d4805300443ad878d0476054c3ec8b010fb5007e3ad80110e821f6c00080290f7e058c313898105421f6400f8adb176a1e32014c987003f004400f802904de079400887db000600b431389dd01ea1f52016c7d901b61d6a00fc01f0053003c3c6401f803e004413781e50fb21efc3e4874109c60f6424c851d0c4e26044ec875a80471ecc00f8001001e1f241b88bdf0f19007e00887da8033000c0c74011800605441fa80108027000c0b4800e802303bc001801100a6002c009808501bd004e001805f001d0046001805f05220a941548001017605441e580310016004400181510796017c3ca878b0ea21e243c789c9072a1e1a008c00b0022) (ReplayFast.packedGroup 4 0x1400180590006002c054800f009d002e00580070641002e0028019001a002c20980c3002b000c009806100990036002800302e600642088047005201d40de80148017000c00c800b001e0784006812b01a1003600180790266045a005c0050006003c0d6817502e6002c03d8013033e003402d81b680330014001800f0032006c20884130071006e0028003001e00640148075024e00ec20d813e803300dc0028003001e0064206840b007100660028003001e044a005c0050016001400180b90095005609380788023000c02c8004801f000c0028059010602e4004806501120764022400b9336003a003c035000b004c00080050016001c013878a800f000c0058007003e00441eb80970a1a1dc430a8971140a2b743c880f90e6d002e0038005003e00441eb829b00ee16440bf83eb021e1854288800b131a1d62003c0050fa2261c003400580060ecc00f801107ae0054016845900d2001439b4015803e00440648794800f0054008801f0032002c00d8055000e081c26c8978800f000c00f801500aa006c00c800b0022001c3de806d0e7e286427185588037005400f801900161f1404080250fa10056001807f176a007400a801100020a4c013801f0a2218544b883eb00361e6200ec7b9002b2ff4008801f0246009c00083d7003a)) (q (ReplayFast.packedGroup 2 0x1e003800f0012000c002817502e601ec009806100ae00540298047009e010c0018005011a104c4cd8949002e021a004c00f000e000c00281db02260ebc07e8af10055001e002800b001a0044003800909ea108a004c0050006002401f400d800600140058011014d002e001800f000e002c00880388017) (ReplayFast.packedGroup 1 0x28003002606843a8803d0002266c2e987588007000400880050006003c00380b90071)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16293 : (runProg 6 (evenMask 217) (s16293,get4 s16293 0) p16293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h86 h96 h103 h110 h122 h123 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s16293 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5862 u114 114) u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1134,Z2472,Z3830⟩,⟨⟨(R u78 Z269 78),(R (R Z7124 u46 46) u110 110),(R u78 Z269 78),(R u78 Z269 78)⟩,(R (R Z1495 u89 89) u125 125),(R u53 Z2756 53),(R (R (R Z4430 u32 32) u96 96) u106 106)⟩,⟨⟨(R u68 Z580 68),(R (R Z7553 u46 46) u110 110),(R u68 Z580 68),(R u68 Z580 68)⟩,(R u117 Z1903 117),(R u57 (R u53 Z3110 53) 57),(R (R (R Z4979 u32 32) u79 79) u96 96)⟩,⟨(R u65 Z849 65),Z2195,Z3550,(R Z5479 u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z6880 u46 46) u64 64) u110 110),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1179,(R Z2503 u110 110),Z3879⟩,⟨⟨(R u4 Z352 4),(R Z7226 u64 64),(R u4 Z352 4),(R u4 Z352 4)⟩,Z1573,(R u117 Z2836 117),(R (R Z4456 u32 32) u96 96)⟩,⟨⟨(R u78 Z634 78),(R (R (R Z7684 u46 46) u64 64) u110 110),(R u78 Z634 78),(R u78 Z634 78)⟩,(R Z1975 u110 110),Z3247,(R Z5028 u79 79)⟩,⟨Z961,Z2253,Z3629,(R (R Z5590 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z6940,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1256,Z2667,(R Z4088 u79 79)⟩,⟨⟨(R u65 Z415 65),(R Z7306 u64 64),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1729,Z2895,(R Z4570 u106 106)⟩,⟨⟨Z706,(R (R (R Z7765 u46 46) u64 64) u110 110),Z706,Z706⟩,(R u103 Z2025 103),Z3352,(R (R Z5240 u32 32) u96 96)⟩,⟨(R u68 Z1012 68),(R (R (R Z2342 u105 105) u110 110) u125 125),Z3715,(R (R Z5620 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z7026 u64 64),(R u68 Z173 68),(R u68 Z173 68)⟩,(R Z1392 u123 123),(R u53 Z2728 53),(R Z4258 u90 90)⟩,⟨⟨(R Z540 u79 79),(R (R Z7449 u46 46) u110 110),(R Z540 u79 79),(R Z540 u79 79)⟩,(R u4 Z1831 4),(R u57 Z3010 57),(R Z4668 u126 126)⟩,⟨⟨Z722,(R (R Z7838 u46 46) u110 110),Z722,Z722⟩,(R u103 Z2065 103),Z3422,(R (R (R Z5348 u32 32) u90 90) u96 96)⟩,⟨(R u86 Z1104 86),(R Z2426 u39 39),Z3758,(R (R (R (R Z5641 u32 32) u96 96) u114 114) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6229 u64 64),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1151,(R (R Z2480 u46 46) u64 64),Z3839⟩,⟨⟨(R Z303 u39 39),(R (R Z7167 u46 46) u110 110),(R Z303 u39 39),(R Z303 u39 39)⟩,(R (R Z1499 u89 89) u125 125),(R u117 Z2782 117),(R (R Z4435 u32 32) u96 96)⟩,⟨⟨(R u68 Z589 68),(R (R Z7574 u46 46) u110 110),(R u68 Z589 68),(R u68 Z589 68)⟩,(R u117 (R u103 Z1913 103) 117),(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R (R Z4984 u32 32) u79 79) u96 96)⟩,⟨Z879,Z2212,Z3575,(R (R Z5512 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z6904,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R (R Z1203 u22 22) u32 32),(R u57 (R u53 Z2524 53) 57),Z3883⟩,⟨⟨(R u68 Z366 68),(R (R Z7268 u46 46) u110 110),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1597,(R u117 (R u103 Z2846 103) 117),(R (R (R Z4464 u32 32) u96 96) u126 126)⟩,⟨⟨(R u78 Z680 78),(R (R Z7723 u46 46) u110 110),(R u78 Z680 78),(R u78 Z680 78)⟩,(R u103 Z2007 103),(R (R Z3263 u123 123) u125 125),(R (R Z5040 u79 79) u126 126)⟩,⟨Z968,(R u124 Z2276 124),Z3651,(R (R Z5594 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z6967 u46 46) u110 110),(R u68 Z161 68),(R u68 Z161 68)⟩,Z1300,Z2679,(R Z4104 u79 79)⟩,⟨⟨Z456,Z7385,Z456,Z456⟩,(R (R Z1764 u106 106) u114 114),Z2903,(R Z4588 u106 106)⟩,⟨⟨Z710,(R (R Z7791 u46 46) u110 110),Z710,Z710⟩,(R u103 Z2029 103),Z3372,(R (R Z5246 u32 32) u96 96)⟩,⟨(R u53 Z1036 53),(R (R Z2347 u105 105) u125 125),Z3725,(R (R Z5625 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z7032 u46 46) u110 110),(R u1 Z181 1),(R u1 Z181 1)⟩,(R u124 Z1429 124),(R u53 Z2735 53),(R Z4266 u90 90)⟩,⟨⟨(R Z545 u79 79),(R (R Z7464 u46 46) u110 110),(R Z545 u79 79),(R Z545 u79 79)⟩,(R u68 Z1848 68),(R u57 Z3014 57),(R Z4716 u126 126)⟩,⟨⟨Z758,(R (R Z7849 u46 46) u110 110),Z758,Z758⟩,Z2073,Z3445,(R (R Z5381 u90 90) u106 106)⟩,⟨(R u86 Z1116 86),(R u103 Z2432 103),Z3775,(R (R Z5646 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6725,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1158,Z2489,Z3866⟩,⟨⟨(R u4 Z335 4),Z7182,(R u4 Z335 4),(R u4 Z335 4)⟩,Z1553,(R u53 Z2808 53),(R (R Z4440 u32 32) u96 96)⟩,⟨⟨Z615,(R (R (R Z7629 u46 46) u64 64) u110 110),Z615,Z615⟩,(R Z1945 u46 46),(R (R (R Z3184 u46 46) u58 58) u64 64),(R (R (R (R Z4989 u32 32) u79 79) u96 96) u126 126)⟩,⟨Z922,(R (R Z2236 u105 105) u123 123),Z3591,(R (R Z5516 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z6916 u64 64),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R u86 Z1212 86),(R Z2582 u58 58),(R (R Z3923 u32 32) u96 96)⟩,⟨⟨(R u68 Z377 68),Z7284,(R u68 Z377 68),(R u68 Z377 68)⟩,(R (R Z1604 u79 79) u96 96),Z2865,(R (R Z4468 u32 32) u96 96)⟩,⟨⟨(R u78 Z686 78),(R (R (R Z7729 u46 46) u64 64) u110 110),(R u78 Z686 78),(R u78 Z686 78)⟩,(R u103 Z2012 103),(R (R Z3314 u96 96) u126 126),(R (R (R Z5195 u32 32) u90 90) u96 96)⟩,⟨(R u4 Z987 4),(R Z2290 u106 106),Z3689,(R (R (R Z5609 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z6997 u46 46) u110 110),(R u68 Z165 68),(R u68 Z165 68)⟩,(R Z1313 u58 58),(R u124 Z2701 124),Z4198⟩,⟨⟨Z493,(R Z7396 u64 64),Z493,Z493⟩,(R u103 Z1796 103),Z2908,Z4630⟩,⟨⟨Z714,(R (R Z7804 u46 46) u110 110),Z714,Z714⟩,Z2047,Z3382,(R (R (R Z5327 u32 32) u90 90) u96 96)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z2405,Z3733,(R (R (R Z5630 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z7042,(R u65 Z213 65),(R u65 Z213 65)⟩,Z1469,(R u117 Z2741 117),(R (R Z4369 u32 32) u96 96)⟩,⟨⟨(R u4 Z557 4),(R (R Z7479 u46 46) u110 110),(R u4 Z557 4),(R u4 Z557 4)⟩,(R u68 Z1860 68),(R u124 (R u122 Z3091 122) 124),(R Z4930 u79 79)⟩,⟨(R (R Z784 u14 14) u32 32),(R u57 Z2089 57),Z3471,(R (R Z5418 u32 32) u96 96)⟩,⟨(R u86 Z1123 86),Z2439,Z3782,(R Z5707 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6823,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1164,Z2499,Z3875⟩,⟨⟨(R u4 Z345 4),Z7193,(R u4 Z345 4),(R u4 Z345 4)⟩,Z1568,(R u53 Z2821 53),(R (R (R Z4446 u32 32) u96 96) u114 114)⟩,⟨⟨(R Z621 u14 14),(R (R Z7663 u46 46) u110 110),(R Z621 u14 14),(R Z621 u14 14)⟩,(R Z1971 u110 110),(R Z3234 u64 64),(R (R Z5000 u79 79) u126 126)⟩,⟨Z948,(R (R Z2241 u105 105) u123 123),Z3613,(R Z5542 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z6928 u46 46) u110 110),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u57 Z1239 57),(R (R Z2660 u113 113) u123 123),(R (R (R Z4071 u32 32) u79 79) u96 96)⟩,⟨⟨(R u1 Z392 1),(R Z7291 u64 64),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u65 Z1689 65),(R Z2883 u64 64),(R Z4508 u126 126)⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z7755 u46 46) u110 110),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,(R u103 Z2018 103),Z3331,(R (R Z5235 u32 32) u96 96)⟩,⟨(R u68 Z1002 68),(R Z2319 u46 46),Z3707,(R (R (R (R Z5615 u32 32) u96 96) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z7012 u46 46) u110 110),(R u68 Z169 68),(R u68 Z169 68)⟩,Z1367,(R u53 Z2721 53),Z4218⟩,⟨⟨Z515,(R (R Z7430 u46 46) u110 110),Z515,Z515⟩,(R u103 Z1808 103),(R u57 Z2921 57),(R Z4650 u114 114)⟩,⟨⟨Z718,(R (R (R Z7829 u46 46) u64 64) u110 110),Z718,Z718⟩,(R u103 Z2060 103),Z3390,(R (R (R Z5344 u32 32) u90 90) u96 96)⟩,⟨(R u117 Z1062 117),Z2413,Z3739,(R (R (R Z5636 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨Z228,(R (R Z7091 u46 46) u110 110),Z228,Z228⟩,Z1473,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z4421 u32 32) u96 96)⟩,⟨⟨(R u4 Z564 4),(R Z7487 u64 64),(R u4 Z564 4),(R u4 Z564 4)⟩,Z1865,(R u124 Z3096 124),(R (R (R Z4953 u32 32) u79 79) u96 96)⟩,⟨(R u1 Z814 1),(R (R Z2159 u46 46) u58 58),Z3540,(R (R Z5436 u32 32) u96 96)⟩,⟨(R u86 Z1127 86),Z2454,Z3806,(R Z5816 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5868 u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1135,(R (R Z2475 u46 46) u64 64),Z3833⟩,⟨⟨(R u86 Z270 86),(R (R Z7133 u46 46) u110 110),(R u86 Z270 86),(R u86 Z270 86)⟩,(R (R Z1496 u89 89) u125 125),(R u53 Z2758 53),(R (R (R Z4432 u32 32) u96 96) u106 106)⟩,⟨⟨(R u68 Z581 68),(R (R Z7562 u46 46) u110 110),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u117 Z1905 117),(R u57 (R u53 Z3116 53) 57),(R (R (R (R Z4981 u32 32) u79 79) u96 96) u106 106)⟩,⟨(R (R Z859 u89 89) u113 113),Z2198,Z3555,(R Z5508 u126 126)⟩⟩,⟨⟨⟨Z35,(R (R Z6897 u46 46) u110 110),Z35,Z35⟩,Z1181,(R Z2506 u110 110),Z3880⟩,⟨⟨(R u4 Z353 4),(R Z7247 u64 64),(R u4 Z353 4),(R u4 Z353 4)⟩,Z1590,(R u117 Z2843 117),(R (R (R Z4461 u32 32) u96 96) u126 126)⟩,⟨⟨(R u78 Z635 78),(R (R Z7693 u46 46) u110 110),(R u78 Z635 78),(R u78 Z635 78)⟩,(R Z1976 u110 110),Z3257,(R Z5029 u79 79)⟩,⟨Z964,Z2255,Z3644,(R (R Z5591 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z6941,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1294,Z2672,(R Z4092 u79 79)⟩,⟨⟨(R u65 Z418 65),(R Z7342 u64 64),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1760 u106 106),Z2899,(R Z4572 u106 106)⟩,⟨⟨Z707,(R (R Z7783 u46 46) u110 110),Z707,Z707⟩,(R u103 Z2026 103),Z3353,(R (R Z5242 u32 32) u96 96)⟩,⟨(R u68 Z1013 68),(R (R (R Z2344 u105 105) u110 110) u125 125),Z3718,(R (R Z5621 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z7028,(R u68 Z174 68),(R u68 Z174 68)⟩,(R (R Z1393 u89 89) u123 123),(R u53 Z2729 53),(R (R (R Z4261 u32 32) u90 90) u96 96)⟩,⟨⟨(R Z541 u79 79),Z7456,(R Z541 u79 79),(R Z541 u79 79)⟩,(R u4 Z1836 4),(R u57 Z3011 57),(R Z4680 u114 114)⟩,⟨⟨Z723,(R (R (R Z7839 u46 46) u64 64) u110 110),Z723,Z723⟩,(R u103 Z2066 103),Z3425,(R (R (R (R Z5350 u32 32) u90 90) u96 96) u126 126)⟩,⟨(R u86 Z1105 86),Z2428,Z3759,(R (R (R Z5642 u32 32) u96 96) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6597 u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1154,Z2485,Z3840⟩,⟨⟨(R u103 Z317 103),(R (R (R Z7169 u46 46) u64 64) u110 110),(R u103 Z317 103),(R u103 Z317 103)⟩,Z1500,(R u117 (R u86 Z2783 86) 117),(R (R Z4436 u32 32) u96 96)⟩,⟨⟨(R u68 Z590 68),(R (R Z7584 u46 46) u110 110),(R u68 Z590 68),(R u68 Z590 68)⟩,(R u117 Z1914 117),(R (R Z3180 u58 58) u64 64),(R (R (R (R Z4985 u32 32) u79 79) u96 96) u114 114)⟩,⟨(R Z885 u22 22),Z2220,Z3583,(R (R Z5513 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z6908,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R (R Z1208 u22 22) u32 32),Z2573,Z3884⟩,⟨⟨(R u68 Z367 68),(R (R Z7279 u46 46) u110 110),(R u68 Z367 68),(R u68 Z367 68)⟩,(R (R Z1600 u79 79) u96 96),(R u117 Z2847 117),(R (R Z4465 u32 32) u96 96)⟩,⟨⟨(R u78 Z681 78),Z7724,(R u78 Z681 78),(R u78 Z681 78)⟩,(R u103 Z2008 103),(R u124 Z3295 124),(R Z5041 u79 79)⟩,⟨(R u4 Z978 4),(R u124 Z2278 124),Z3671,(R (R (R Z5596 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z6970 u64 64),(R u68 Z162 68),(R u68 Z162 68)⟩,Z1302,(R u124 Z2697 124),(R Z4108 u79 79)⟩,⟨⟨(R Z461 u14 14),(R Z7387 u64 64),(R Z461 u14 14),(R Z461 u14 14)⟩,Z1765,Z2905,Z4596⟩,⟨⟨Z711,(R (R (R Z7793 u46 46) u64 64) u110 110),Z711,Z711⟩,Z2030,Z3373,(R Z5283 u126 126)⟩,⟨(R u53 Z1038 53),Z2401,Z3726,(R (R (R Z5626 u32 32) u96 96) u114 114)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z7033 u46 46) u64 64) u110 110),(R u1 Z186 1),(R u1 Z186 1)⟩,(R u124 Z1430 124),(R u53 Z2736 53),(R Z4309 u90 90)⟩,⟨⟨(R u4 Z548 4),(R (R Z7470 u46 46) u110 110),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u68 Z1853 68),(R u57 Z3015 57),(R Z4731 u126 126)⟩,⟨⟨Z765,(R (R (R Z7850 u46 46) u64 64) u110 110),Z765,Z765⟩,Z2076,Z3446,(R Z5402 u90 90)⟩,⟨(R u86 Z1117 86),Z2433,Z3776,(R (R (R Z5648 u32 32) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6740,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1160,Z2490,Z3868⟩,⟨⟨(R u4 Z339 4),(R (R Z7184 u46 46) u110 110),(R u4 Z339 4),(R u4 Z339 4)⟩,Z1565,(R u53 Z2810 53),(R (R Z4442 u32 32) u96 96)⟩,⟨⟨Z618,(R (R Z7639 u46 46) u110 110),Z618,Z618⟩,(R Z1948 u46 46),Z3211,(R (R (R Z4990 u32 32) u79 79) u96 96)⟩,⟨Z935,(R (R Z2238 u105 105) u123 123),Z3593,(R (R Z5517 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z6917,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u86 Z1221 86),(R Z2585 u58 58),(R Z4054 u79 79)⟩,⟨⟨(R u68 Z378 68),(R Z7286 u64 64),(R u68 Z378 68),(R u68 Z378 68)⟩,(R u1 Z1663 1),Z2878,(R Z4476 u106 106)⟩,⟨⟨(R u78 Z689 78),(R (R Z7737 u46 46) u110 110),(R u78 Z689 78),(R u78 Z689 78)⟩,(R u103 Z2013 103),Z3317,Z5210⟩,⟨(R u4 Z989 4),Z2295,Z3690,(R (R (R Z5610 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z7004,(R u68 Z166 68),(R u68 Z166 68)⟩,Z1341,(R u124 Z2709 124),(R (R Z4202 u32 32) u96 96)⟩,⟨⟨Z503,(R Z7397 u64 64),Z503,Z503⟩,(R u103 Z1802 103),Z2909,Z4632⟩,⟨⟨Z715,(R (R Z7812 u46 46) u110 110),Z715,Z715⟩,(R Z2055 u39 39),Z3384,(R (R (R Z5340 u32 32) u90 90) u96 96)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z2407,Z3735,(R (R Z5631 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z7071,(R u65 Z214 65),(R u65 Z214 65)⟩,Z1470,(R u117 Z2744 117),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨(R u4 Z560 4),Z7480,(R u4 Z560 4),(R u4 Z560 4)⟩,(R u68 Z1862 68),(R u124 (R u122 Z3092 122) 124),(R (R (R (R Z4939 u32 32) u79 79) u90 90) u96 96)⟩,⟨(R u78 Z797 78),(R u57 Z2095 57),Z3472,(R (R Z5431 u32 32) u96 96)⟩,⟨(R u86 Z1124 86),(R u103 Z2441 103),Z3787,(R Z5785 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6825 u46 46) u110 110),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1165,Z2500,Z3876⟩,⟨⟨(R u4 Z346 4),Z7197,(R u4 Z346 4),(R u4 Z346 4)⟩,Z1569,(R u117 Z2833 117),(R (R Z4450 u32 32) u96 96)⟩,⟨⟨(R u78 Z631 78),(R (R Z7674 u46 46) u110 110),(R u78 Z631 78),(R u78 Z631 78)⟩,(R Z1972 u110 110),(R Z3235 u64 64),(R Z5001 u79 79)⟩,⟨Z950,Z2242,Z3620,Z5583⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z6931 u64 64),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u57 Z1242 57),(R (R Z2661 u113 113) u123 123),(R (R (R Z4072 u32 32) u79 79) u96 96)⟩,⟨⟨(R u1 Z395 1),Z7298,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u65 Z1692 65),Z2892,Z4512⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z7759 u46 46) u110 110),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,(R u103 Z2022 103),Z3337,(R (R (R Z5237 u32 32) u96 96) u106 106)⟩,⟨(R u68 Z1006 68),(R Z2320 u46 46),Z3710,(R (R (R Z5616 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z7018 u46 46) u110 110),(R u68 Z170 68),(R u68 Z170 68)⟩,Z1373,(R u53 Z2724 53),Z4228⟩,⟨⟨Z517,Z7431,Z517,Z517⟩,Z1815,(R u57 Z2922 57),(R Z4652 u114 114)⟩,⟨⟨Z719,(R (R Z7833 u46 46) u110 110),Z719,Z719⟩,(R u103 Z2061 103),Z3413,(R (R (R Z5345 u32 32) u90 90) u96 96)⟩,⟨(R u117 Z1064 117),Z2414,Z3741,(R (R Z5637 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z249 u14 14) u22 22),Z7095,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,Z1476,Z2753,(R (R Z4422 u32 32) u96 96)⟩,⟨⟨(R u4 Z566 4),(R Z7488 u64 64),(R u4 Z566 4),(R u4 Z566 4)⟩,Z1871,(R u124 Z3097 124),(R (R (R Z4966 u32 32) u79 79) u96 96)⟩,⟨(R u1 Z817 1),(R (R Z2161 u46 46) u58 58),Z3546,(R (R Z5439 u32 32) u96 96)⟩,⟨(R u86 Z1128 86),Z2459,Z3823,(R Z5821 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5871 u126 126),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1137,(R (R Z2477 u46 46) u64 64),Z3835⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R (R Z7159 u46 46) u110 110),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,(R Z1497 u125 125),(R u53 Z2759 53),(R (R Z4433 u32 32) u96 96)⟩,⟨⟨(R u68 Z586 68),(R (R (R Z7563 u46 46) u64 64) u110 110),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u117 (R u103 Z1909 103) 117),(R u57 (R u53 Z3122 53) 57),(R (R (R Z4982 u32 32) u79 79) u96 96)⟩,⟨Z864,Z2206,Z3566,(R (R Z5509 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z6901,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1182,(R u57 (R u53 Z2512 53) 57),Z3881⟩,⟨⟨(R u68 Z361 68),(R (R Z7261 u46 46) u110 110),(R u68 Z361 68),(R u68 Z361 68)⟩,Z1592,(R u117 (R u103 Z2844 103) 117),(R (R (R Z4462 u32 32) u96 96) u126 126)⟩,⟨⟨(R Z651 u79 79),(R (R Z7708 u46 46) u110 110),(R Z651 u79 79),(R Z651 u79 79)⟩,(R u103 Z2004 103),(R (R Z3258 u123 123) u125 125),(R (R Z5034 u79 79) u126 126)⟩,⟨Z966,(R Z2267 u60 60),Z3645,(R (R (R Z5592 u32 32) u96 96) u114 114)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z6942 u46 46) u110 110),(R u4 Z158 4),(R u4 Z158 4)⟩,Z1296,Z2673,(R (R Z4098 u79 79) u114 114)⟩,⟨⟨(R u65 Z424 65),Z7365,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1762 u106 106) u114 114),Z2901,(R Z4574 u106 106)⟩,⟨⟨Z708,Z7784,Z708,Z708⟩,(R u103 Z2027 103),Z3355,(R (R Z5243 u32 32) u96 96)⟩,⟨(R u68 Z1015 68),(R (R Z2345 u110 110) u125 125),Z3719,(R (R (R Z5623 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z7030 u64 64),(R u1 Z176 1),(R u1 Z176 1)⟩,(R (R Z1419 u32 32) u60 60),(R u53 Z2731 53),(R (R (R Z4262 u32 32) u90 90) u96 96)⟩,⟨⟨Z543,(R (R Z7457 u46 46) u110 110),Z543,Z543⟩,(R u4 Z1837 4),(R u57 Z3012 57),(R (R Z4688 u114 114) u126 126)⟩,⟨⟨Z724,(R (R Z7843 u46 46) u110 110),Z724,Z724⟩,Z2067,Z3427,(R (R (R Z5351 u32 32) u90 90) u96 96)⟩,⟨(R u86 Z1113 86),(R u103 Z2429 103),Z3762,(R (R Z5643 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6716,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1156,Z2486,Z3854⟩,⟨⟨(R Z328 u79 79),Z7173,(R Z328 u79 79),(R Z328 u79 79)⟩,Z1507,(R u117 (R u86 Z2789 86) 117),(R (R Z4437 u32 32) u96 96)⟩,⟨⟨Z595,(R (R Z7593 u46 46) u110 110),Z595,Z595⟩,Z1924,(R (R (R Z3181 u46 46) u58 58) u64 64),(R (R (R Z4986 u32 32) u79 79) u96 96)⟩,⟨(R u86 Z891 86),Z2222,Z3586,(R (R Z5514 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z6912,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R u86 Z1209 86),Z2576,Z3885⟩,⟨⟨(R u68 Z372 68),Z7280,(R u68 Z372 68),(R u68 Z372 68)⟩,(R (R Z1602 u79 79) u96 96),(R u117 (R u103 Z2848 103) 117),(R (R Z4466 u32 32) u96 96)⟩,⟨⟨(R u78 Z683 78),(R (R Z7727 u46 46) u110 110),(R u78 Z683 78),(R u78 Z683 78)⟩,(R u103 Z2010 103),(R u124 Z3296 124),(R Z5050 u79 79)⟩,⟨(R u4 Z984 4),(R u124 Z2285 124),Z3675,(R (R Z5597 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z6978 u46 46) u110 110),(R u68 Z163 68),(R u68 Z163 68)⟩,Z1305,Z2698,(R Z4118 u79 79)⟩,⟨⟨(R Z462 u14 14),(R (R Z7392 u46 46) u110 110),(R Z462 u14 14),(R Z462 u14 14)⟩,(R Z1787 u39 39),Z2906,(R Z4626 u114 114)⟩,⟨⟨Z712,(R Z7795 u64 64),Z712,Z712⟩,Z2044,Z3375,(R Z5305 u126 126)⟩,⟨(R u53 Z1039 53),Z2402,Z3727,(R (R Z5627 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z7035 u64 64),(R u65 Z202 65),(R u65 Z202 65)⟩,(R (R Z1441 u90 90) u96 96),(R u117 Z2737 117),(R Z4311 u90 90)⟩,⟨⟨(R u4 Z551 4),(R (R Z7475 u46 46) u110 110),(R u4 Z551 4),(R u4 Z551 4)⟩,(R u68 Z1857 68),(R u124 (R u122 Z3089 122) 124),(R (R (R Z4924 u32 32) u79 79) u96 96)⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R (R Z7851 u46 46) u64 64) u110 110),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,Z2082,Z3469,(R Z5414 u90 90)⟩,⟨(R u86 Z1118 86),(R u103 Z2435 103),Z3778,(R (R Z5649 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6781,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1161,Z2497,Z3873⟩,⟨⟨(R u4 Z340 4),(R Z7187 u64 64),(R u4 Z340 4),(R u4 Z340 4)⟩,Z1566,(R u53 Z2817 53),(R (R Z4444 u32 32) u96 96)⟩,⟨⟨Z619,(R (R Z7648 u46 46) u110 110),Z619,Z619⟩,(R Z1949 u46 46),(R Z3232 u64 64),(R Z4994 u79 79)⟩,⟨Z938,(R (R Z2239 u105 105) u123 123),Z3595,(R (R (R Z5519 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z6923,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R u86 Z1224 86),Z2621,(R (R (R Z4069 u32 32) u79 79) u96 96)⟩,⟨⟨(R u68 Z379 68),(R (R Z7287 u46 46) u110 110),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u1 Z1668 1),(R Z2880 u64 64),Z4484⟩,⟨⟨(R u78 Z690 78),(R (R Z7744 u46 46) u110 110),(R u78 Z690 78),(R u78 Z690 78)⟩,(R u103 Z2014 103),Z3321,Z5215⟩,⟨(R u4 Z990 4),(R Z2316 u46 46),Z3691,(R (R (R Z5612 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z7005 u46 46) u110 110),(R u68 Z167 68),(R u68 Z167 68)⟩,Z1349,(R u124 Z2710 124),(R (R Z4204 u32 32) u96 96)⟩,⟨⟨Z512,(R Z7422 u64 64),Z512,Z512⟩,(R u103 Z1803 103),Z2910,(R Z4644 u126 126)⟩,⟨⟨Z716,(R (R (R Z7814 u46 46) u64 64) u110 110),Z716,Z716⟩,(R u103 Z2058 103),Z3385,(R (R (R (R Z5342 u32 32) u90 90) u96 96) u106 106)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z2408,Z3737,(R (R Z5633 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z7078 u46 46) u110 110),(R u65 Z218 65),(R u65 Z218 65)⟩,Z1471,(R u117 Z2745 117),(R (R Z4372 u32 32) u96 96)⟩,⟨⟨(R u4 Z561 4),(R (R Z7483 u46 46) u110 110),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u68 Z1863 68),(R u124 (R u122 Z3094 122) 124),(R (R Z4940 u79 79) u90 90)⟩,⟨(R u78 Z799 78),Z2151,Z3491,(R (R Z5434 u32 32) u96 96)⟩,⟨(R u86 Z1125 86),(R u103 Z2444 103),Z3789,Z5795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6870 u46 46) u110 110),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1177,(R Z2501 u110 110),Z3877⟩,⟨⟨(R u4 Z347 4),(R (R Z7198 u46 46) u110 110),(R u4 Z347 4),(R u4 Z347 4)⟩,Z1571,(R u117 Z2834 117),(R (R Z4452 u32 32) u96 96)⟩,⟨⟨(R u78 Z632 78),(R (R Z7678 u46 46) u110 110),(R u78 Z632 78),(R u78 Z632 78)⟩,Z1973,Z3237,(R (R Z5014 u79 79) u106 106)⟩,⟨Z956,Z2243,Z3621,(R (R (R Z5588 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z6934,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u57 Z1244 57),(R (R Z2665 u113 113) u123 123),(R Z4076 u79 79)⟩,⟨⟨(R u1 Z396 1),Z7302,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R Z1706 u105 105) u113 113),Z2893,(R Z4556 u106 106)⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z7763 u46 46) u110 110),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,(R u103 Z2023 103),Z3341,(R (R Z5238 u32 32) u96 96)⟩,⟨(R u68 Z1008 68),Z2321,Z3712,(R (R Z5617 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z7023 u46 46) u110 110),(R u68 Z171 68),(R u68 Z171 68)⟩,(R (R Z1389 u89 89) u123 123),(R u53 Z2725 53),Z4234⟩,⟨⟨Z529,(R Z7433 u64 64),Z529,Z529⟩,(R u4 Z1825 4),(R u57 Z2928 57),Z4654⟩,⟨⟨Z720,Z7834,Z720,Z720⟩,(R u103 Z2062 103),Z3417,(R (R (R (R Z5346 u32 32) u90 90) u96 96) u114 114)⟩,⟨(R u117 Z1065 117),Z2417,Z3750,(R (R (R Z5638 u32 32) u96 96) u114 114)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R Z7103 u46 46) u110 110),(R Z250 u14 14),(R Z250 u14 14)⟩,Z1481,(R u53 Z2754 53),(R (R Z4424 u32 32) u96 96)⟩,⟨⟨(R u68 Z574 68),(R (R Z7518 u46 46) u110 110),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u53 Z1879 53),(R u124 Z3098 124),(R Z4967 u79 79)⟩,⟨(R u1 Z819 1),Z2189,Z3547,(R (R (R Z5441 u32 32) u96 96) u126 126)⟩,⟨Z1129,Z2461,Z3827,(R Z5837 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z6213,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1146,(R (R Z2478 u46 46) u64 64),Z3837⟩,⟨⟨Z302,Z7164,Z302,Z302⟩,(R (R Z1498 u89 89) u125 125),(R u53 Z2761 53),(R (R Z4434 u32 32) u96 96)⟩,⟨⟨(R u68 Z587 68),Z7570,(R u68 Z587 68),(R u68 Z587 68)⟩,(R u117 (R u103 Z1911 103) 117),(R u57 (R u53 Z3123 53) 57),(R (R (R Z4983 u32 32) u79 79) u96 96)⟩,⟨Z873,Z2210,Z3570,(R (R (R Z5511 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z6902,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1189,(R u57 (R u53 Z2518 53) 57),Z3882⟩,⟨⟨(R u68 Z365 68),(R Z7264 u64 64),(R u68 Z365 68),(R u68 Z365 68)⟩,Z1594,(R u117 Z2845 117),(R (R (R Z4463 u32 32) u96 96) u126 126)⟩,⟨⟨(R u78 Z679 78),(R (R Z7719 u46 46) u110 110),(R u78 Z679 78),(R u78 Z679 78)⟩,(R u103 Z2005 103),(R (R Z3259 u123 123) u125 125),(R Z5035 u79 79)⟩,⟨Z967,(R u124 Z2274 124),Z3647,(R (R Z5593 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z6945 u64 64),(R u68 Z160 68),(R u68 Z160 68)⟩,Z1299,Z2678,(R Z4102 u79 79)⟩,⟨⟨Z450,(R (R Z7366 u46 46) u110 110),Z450,Z450⟩,(R (R Z1763 u106 106) u114 114),Z2902,(R (R Z4584 u106 106) u126 126)⟩,⟨⟨Z709,(R Z7786 u64 64),Z709,Z709⟩,(R u103 Z2028 103),Z3357,(R (R (R Z5245 u32 32) u96 96) u126 126)⟩,⟨Z1023,(R (R (R Z2346 u105 105) u110 110) u125 125),Z3722,(R (R Z5624 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z7031 u46 46) u110 110),(R u1 Z180 1),(R u1 Z180 1)⟩,(R (R Z1420 u32 32) u60 60),(R u53 Z2732 53),(R (R (R Z4264 u32 32) u90 90) u96 96)⟩,⟨⟨(R Z544 u79 79),(R Z7460 u64 64),(R Z544 u79 79),(R Z544 u79 79)⟩,(R u4 Z1838 4),(R u57 Z3013 57),(R Z4692 u114 114)⟩,⟨⟨Z725,(R (R (R Z7845 u46 46) u64 64) u110 110),Z725,Z725⟩,Z2070,Z3430,(R Z5362 u90 90)⟩,⟨(R u86 Z1114 86),Z2430,Z3763,(R (R (R Z5645 u32 32) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6719,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1157,Z2488,Z3861⟩,⟨⟨Z334,Z7179,Z334,Z334⟩,(R u86 (R u78 Z1534 78) 86),(R u53 Z2807 53),(R (R Z4438 u32 32) u96 96)⟩,⟨⟨Z599,(R (R Z7601 u46 46) u110 110),Z599,Z599⟩,Z1937,(R (R Z3183 u46 46) u58 58),(R (R (R Z4987 u32 32) u79 79) u96 96)⟩,⟨(R (R Z914 u90 90) u114 114),Z2224,Z3589,(R (R (R Z5515 u32 32) u96 96) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z6913 u46 46) u110 110),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R u86 Z1211 86),(R Z2581 u58 58),Z3886⟩,⟨⟨(R u68 Z373 68),(R Z7282 u64 64),(R u68 Z373 68),(R u68 Z373 68)⟩,(R (R Z1603 u79 79) u96 96),Z2859,(R (R Z4467 u32 32) u96 96)⟩,⟨⟨(R u78 Z684 78),(R (R Z7728 u46 46) u110 110),(R u78 Z684 78),(R u78 Z684 78)⟩,(R u103 Z2011 103),(R u124 Z3307 124),(R (R Z5056 u79 79) u126 126)⟩,⟨(R u4 Z986 4),(R u124 Z2287 124),Z3677,(R (R (R Z5608 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z6988 u46 46) u110 110),(R u68 Z164 68),(R u68 Z164 68)⟩,(R Z1311 u58 58),Z2699,(R Z4120 u79 79)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R (R Z7394 u46 46) u64 64) u110 110),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,(R Z1790 u39 39),Z2907,(R Z4628 u114 114)⟩,⟨⟨Z713,Z7801,Z713,Z713⟩,Z2046,Z3376,(R Z5308 u126 126)⟩,⟨(R u53 Z1043 53),Z2404,Z3729,(R (R Z5628 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z7038,(R u65 Z212 65),(R u65 Z212 65)⟩,Z1447,(R u117 Z2740 117),(R (R Z4318 u32 32) u96 96)⟩,⟨⟨(R u4 Z554 4),(R Z7478 u64 64),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u68 Z1859 68),(R u124 (R u122 Z3090 122) 124),(R Z4925 u79 79)⟩,⟨(R Z780 u14 14),(R u57 Z2086 57),Z3470,(R (R Z5417 u90 90) u126 126)⟩,⟨(R u86 Z1122 86),(R u103 Z2438 103),Z3780,(R (R (R Z5652 u32 32) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6787,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1163,Z2498,Z3874⟩,⟨⟨(R u4 Z341 4),Z7191,(R u4 Z341 4),(R u4 Z341 4)⟩,Z1567,(R u53 Z2819 53),(R (R (R Z4445 u32 32) u96 96) u114 114)⟩,⟨⟨(R Z620 u14 14),(R (R Z7656 u46 46) u110 110),(R Z620 u14 14),(R Z620 u14 14)⟩,(R Z1950 u46 46),(R Z3233 u64 64),(R Z4995 u79 79)⟩,⟨Z945,(R Z2240 u123 123),Z3596,(R (R Z5520 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z6927,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R Z1233 u96 96),Z2634,(R (R (R Z4070 u32 32) u79 79) u96 96)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z7289 u46 46) u64 64) u110 110),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1680,(R Z2881 u64 64),Z4496⟩,⟨⟨(R u78 Z695 78),(R (R Z7750 u46 46) u110 110),(R u78 Z695 78),(R u78 Z695 78)⟩,(R u103 Z2016 103),Z3323,(R (R Z5222 u32 32) u96 96)⟩,⟨(R u68 Z999 68),(R Z2318 u46 46),Z3692,(R (R (R Z5613 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z7008 u64 64),(R u68 Z168 68),(R u68 Z168 68)⟩,Z1358,(R Z2715 u114 114),Z4206⟩,⟨⟨Z514,Z7428,Z514,Z514⟩,Z1805,Z2911,Z4648⟩,⟨⟨Z717,(R (R Z7827 u46 46) u110 110),Z717,Z717⟩,(R u103 Z2059 103),Z3386,(R (R (R Z5343 u32 32) u90 90) u96 96)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z2411,Z3738,(R (R Z5634 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z7087,(R u65 Z219 65),(R u65 Z219 65)⟩,Z1472,(R u117 Z2751 117),Z4374⟩,⟨⟨(R u4 Z563 4),(R (R (R Z7485 u46 46) u64 64) u110 110),(R u4 Z563 4),(R u4 Z563 4)⟩,(R u68 Z1864 68),(R u124 Z3095 124),(R (R Z4945 u79 79) u90 90)⟩,⟨(R (R Z809 u79 79) u96 96),(R (R Z2157 u46 46) u58 58),Z3498,(R (R Z5435 u32 32) u96 96)⟩,⟨(R u86 Z1126 86),(R Z2450 u79 79),Z3801,(R Z5800 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z6878 u46 46) u110 110),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1178,(R Z2502 u110 110),Z3878⟩,⟨⟨(R u4 Z351 4),(R Z7201 u64 64),(R u4 Z351 4),(R u4 Z351 4)⟩,Z1572,(R u117 (R u103 Z2835 103) 117),(R (R Z4454 u32 32) u96 96)⟩,⟨⟨(R u78 Z633 78),(R (R Z7682 u46 46) u110 110),(R u78 Z633 78),(R u78 Z633 78)⟩,(R Z1974 u110 110),Z3246,(R Z5021 u79 79)⟩,⟨Z958,Z2246,Z3627,(R (R Z5589 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z6937,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u57 Z1248 57),Z2666,(R (R Z4082 u79 79) u106 106)⟩,⟨⟨(R u1 Z398 1),(R (R Z7303 u46 46) u110 110),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1712,Z2894,(R Z4560 u106 106)⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z7764 u46 46) u110 110),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,(R u103 Z2024 103),Z3351,(R (R Z5239 u32 32) u96 96)⟩,⟨(R u68 Z1010 68),Z2336,Z3713,(R (R Z5618 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z7024,(R u68 Z172 68),(R u68 Z172 68)⟩,(R (R Z1391 u89 89) u123 123),(R u53 Z2726 53),Z4240⟩,⟨⟨Z535,(R (R Z7440 u46 46) u110 110),Z535,Z535⟩,(R u4 Z1827 4),(R (R u57 Z2929 57) u58 58),Z4656⟩,⟨⟨Z721,(R (R Z7837 u46 46) u110 110),Z721,Z721⟩,(R u103 Z2064 103),Z3418,(R (R (R Z5347 u32 32) u90 90) u96 96)⟩,⟨(R u117 Z1067 117),Z2420,Z3756,(R (R (R Z5639 u32 32) u96 96) u114 114)⟩⟩,⟨⟨⟨(R u86 (R u78 Z268 78) 86),(R (R Z7114 u46 46) u110 110),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,Z1487,(R u53 Z2755 53),(R (R (R Z4429 u32 32) u96 96) u106 106)⟩,⟨⟨(R u68 Z577 68),(R (R Z7527 u46 46) u110 110),(R u68 Z577 68),(R u68 Z577 68)⟩,(R u117 (R u103 Z1900 103) 117),(R u124 (R Z3103 u123 123) 124),(R Z4972 u79 79)⟩,⟨(R u65 Z840 65),Z2194,Z3548,(R (R Z5442 u32 32) u96 96)⟩,⟨Z1132,Z2463,Z3829,(R Z5852 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16293 ok16293)
