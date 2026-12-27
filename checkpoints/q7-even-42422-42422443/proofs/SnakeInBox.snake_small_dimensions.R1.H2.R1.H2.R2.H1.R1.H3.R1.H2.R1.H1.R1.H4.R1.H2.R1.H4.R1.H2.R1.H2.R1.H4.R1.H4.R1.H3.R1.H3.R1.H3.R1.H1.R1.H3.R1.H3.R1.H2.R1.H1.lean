import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s28004 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408241) (lf 155653) (lf 155653)) (node (lf 8412526037914533249156) (lf 7600977391653600460852) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953832472922519257092) (lf 1022438072430329888) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 811083) (lf 747682205907861530) (lf 811083) (lf 811083))) (node (node (lf 1812062219) (lf 981884783385329718) (lf 1812062219) (lf 1812062219)) (node (lf 90673421238059478307651620) (lf 125358150811726) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793800333) (lf 1022438076188426328) (lf 121509793800333) (lf 121509793800333)) (node (lf 137454121795762) (lf 6936768496512700645414) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 14161240211) (lf 963865983540641820) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 8486466157483194499150) (lf 12148170899) (lf 12148170899)) (node (lf 16711885015) (lf 8117423153333391573004) (lf 16711885015) (lf 16711885015)) (lf 3293449)) (node (node (lf 18143888187405) (lf 100067101294636) (lf 18143888187405) (lf 18143888187405)) (node (lf 1116994424628641944) (lf 1022401787338113038) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 15101304993) (lf 738671708118220820) (lf 15101304993) (lf 15101304993)) (lf 3440955))) (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 8486322021408760414342) (lf 119858981978166) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7896134315035445444742) (lf 1022421580158320678) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501029) (lf 882790194729222170) (lf 8389501029) (lf 8389501029))) (node (node (lf 112709673787531) (lf 15301910628) (lf 112709673787531) (lf 112709673787531)) (node (lf 846771849111306380) (lf 136354072559706) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535523155985) (lf 7010429357724455305228) (lf 44535523155985) (lf 44535523155985)) (node (lf 8121032761) (lf 8560118009296671146032) (lf 8121032761) (lf 8121032761))) (node (node (lf 84023517546404981246148614) (lf 12482723868) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973740197) (lf 1008923971792142422) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332555817037) (lf 7305586271203111387150) (lf 53332555817037) (lf 53332555817037)) (lf 3211543)) (node (node (lf 1319067) (lf 8265060173910305767468) (lf 1319067) (lf 1319067)) (node (lf 9224218816401005428890) (lf 1022407285298987028) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 127558718603460) (lf 846758099175309332) (lf 127558718603460) (lf 127558718603460)) (lf 3457357))) (node (node (node (lf 122887) (lf 98959536390151) (lf 122887) (lf 122887)) (node (lf 12416524455) (lf 119859250413626) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 1022420481854636088) (lf 13490512069) (lf 13490512069)) (node (lf 7449731119) (lf 7010555469509138186272) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892968591) (lf 17046683655) (lf 13892968591) (lf 13892968591)) (node (lf 131404458762415) (lf 138553901154406) (lf 131404458762415) (lf 131404458762415)) (node (lf 14564352197) (lf 7010456379322219577356) (lf 14564352197) (lf 14564352197)) (node (lf 2056379) (lf 7969849227131725791292) (lf 2056379) (lf 2056379))) (node (node (lf 3825475609) (lf 1026932871938015260) (lf 3825475609) (lf 3825475609)) (node (lf 34638441930775) (lf 1117015860944175200) (lf 34638441930775) (lf 34638441930775)) (node (lf 1135030266232520908) (lf 828740402130911246) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3195173)) (node (node (lf 1564815) (lf 123156980039726) (lf 1564815) (lf 1564815)) (node (lf 139100905971885) (lf 1022418280549646358) (lf 139100905971885) (lf 139100905971885)) (node (lf 62129454243941) (lf 6789095455934860443670) (lf 62129454243941) (lf 62129454243941)) (lf 3211609))) (node (node (node (lf 1384583) (lf 136348502523932) (lf 1384583) (lf 1384583)) (node (lf 12550774955) (lf 1008908578629353530) (lf 12550774955) (lf 12550774955)) (node (lf 13893198019) (lf 1022424880303865918) (lf 13893198019) (lf 13893198019)) (node (lf 111225344864161882050265136) (lf 8117450185926272122912) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10805715085) (lf 1117018059967332357) (lf 10805715085) (lf 10805715085)) (node (lf 97318524526737) (lf 9298140910026889052236) (lf 97318524526737) (lf 97318524526737)) (node (lf 47834326425623) (lf 6494001588452941152268) (lf 47834326425623) (lf 47834326425623)) (lf 8523817057)) (node (node (lf 10404368996933625331722) (lf 1026943867054456860) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1515577) (lf 1022399588180606988) (lf 1515577) (lf 1515577)) (node (lf 2089175) (lf 693635711844433940) (lf 2089175) (lf 2089175)) (lf 3211569)) (node (node (lf 12013838499) (lf 6863008549512073887796) (lf 12013838499) (lf 12013838499)) (node (lf 140200551866543) (lf 1022424877887946778) (lf 140200551866543) (lf 140200551866543)) (node (lf 136904835916005) (lf 882787995705966614) (lf 136904835916005) (lf 136904835916005)) (lf 3457381)))) (node (node (node (node (lf 155659) (lf 3359091) (lf 155659) (lf 155659)) (node (lf 30239724216359) (lf 8486511179185817124916) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907840311491) (lf 1022418281489170468) (lf 125907840311491) (lf 125907840311491)) (node (lf 1958115) (lf 7231916395095520575514) (lf 1958115) (lf 1958115))) (node (node (lf 13624254603) (lf 13690830853) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511147) (lf 139651802185806) (lf 103915728511147) (lf 103915728511147)) (node (lf 990904631520952460) (lf 5903597691702104670220) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8389566517) (lf 8560081975002093977638) (lf 8389566517) (lf 8389566517))) (node (node (lf 83417800140907063963435012) (lf 95665028186140) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550824099) (lf 8486484171881704013902) (lf 12550824099) (lf 12550824099)) (node (lf 16711885001) (lf 972854491232206860) (lf 16711885001) (lf 16711885001)) (lf 3260685)) (node (node (lf 51129505521677) (lf 112161729380396) (lf 51129505521677) (lf 51129505521677)) (node (lf 94905178124558541550665770) (lf 1022413881966198798) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1859683) (lf 7010510426915794632724) (lf 1859683) (lf 1859683)) (lf 3350935))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 136351656640566) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489704943750) (lf 1022435873809694758) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389500973) (lf 1044919782925271066) (lf 8389500973) (lf 8389500973))) (node (node (lf 918813498284261508) (lf 15436128358) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34637904994343) (lf 126458870415456) (lf 34637904994343) (lf 34637904994343)) (node (lf 101553901283135817486237712) (lf 7969660049559096819724) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712007896) (lf 855780691592855600) (lf 16712007896) (lf 16712007896))) (node (node (lf 12282159251) (lf 14362001436) (lf 12282159251) (lf 12282159251)) (node (lf 99517816152213) (lf 9150621006130030886998) (lf 99517816152213) (lf 99517816152213)) (node (lf 51133398229021) (lf 693632413309550606) (lf 51133398229021) (lf 51133398229021)) (lf 3162395)) (node (node (lf 12819112079) (lf 9298167914032467279916) (lf 12819112079) (lf 12819112079)) (node (lf 33539064504349) (lf 1022420479438716948) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892455) (lf 855765298430066708) (lf 1892455) (lf 1892455)) (lf 3408207))) (node (node (node (lf 1171591) (lf 1089564) (lf 1171591) (lf 1171591)) (node (lf 15637749925) (lf 12483166266) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 1022435875017654328) (lf 15638012101) (lf 15638012101)) (node (lf 17114718415) (lf 8560081971703559094304) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214731791) (lf 1117004866834595916) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959783715651750) (lf 17046683760) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832836805) (lf 8559982881516640485388) (lf 14832836805) (lf 14832836805)) (node (lf 114852565098911132447113276) (lf 972881979022901310) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10805780631) (lf 981897974504865820) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730988573316399126) (lf 9150621013826612281444) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101255887) (lf 8117423154432903200782) (lf 15101255887) (lf 15101255887)) (lf 3211559)) (node (node (lf 53328528777233) (lf 138550143057966) (lf 53328528777233) (lf 53328528777233)) (node (lf 138551150198956) (lf 1022425977131155478) (lf 138551150198956) (lf 138551150198956)) (node (lf 66528037642343) (lf 720658409120333846) (lf 66528037642343) (lf 66528037642343)) (lf 3342681))) (node (node (node (lf 1384581) (lf 11543830572) (lf 1384581) (lf 1384581)) (node (lf 11745452171) (lf 113263388508236) (lf 11745452171) (lf 11745452171)) (node (lf 44535388921925) (lf 1022425980218163268) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 1044923081460154400) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 1117019159478976519) (lf 1204243) (lf 1204243)) (node (lf 97318457376912) (lf 9298167931624653324364) (lf 97318457376912) (lf 97318457376912)) (node (lf 14564384967) (lf 6936768482219049484300) (lf 14564384967) (lf 14564384967)) (lf 8389533793)) (node (node (lf 14698111115) (lf 1135030259721961500) (lf 14698111115) (lf 14698111115)) (node (lf 94300641405253634983526424) (lf 1022408384273760268) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 53332555800657) (lf 6493974571253223391252) (lf 53332555800657) (lf 53332555800657)) (lf 3375413)) (node (node (lf 55528894275619) (lf 102266661453876) (lf 55528894275619) (lf 55528894275619)) (node (lf 17114325175) (lf 1022438072027676698) (lf 17114325175) (lf 17114325175)) (node (lf 1117020816129425608) (lf 6789122479731647971354) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3457383)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506547) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 9372062981116543303732) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 1022425978070679588) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859755) (lf 8117360110635189665818) (lf 1859755) (lf 1859755))) (node (node (lf 13624369291) (lf 14362001413) (lf 13624369291) (lf 13624369291)) (node (lf 103915460059277) (lf 14362214486) (lf 103915460059277) (lf 103915460059277)) (node (lf 43435743043599) (lf 639588118269378572) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523800679) (lf 855775194034716710) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268876947) (lf 837769590141796380) (lf 10268876947) (lf 10268876947)) (node (lf 33538930286629) (lf 1008919573745631310) (lf 33538930286629) (lf 33538930286629)) (node (lf 12765696388745191374922) (lf 5903624714399380570126) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3260687)) (node (node (lf 51131384569877) (lf 123156845821996) (lf 51131384569877) (lf 51131384569877)) (node (lf 94905178124557991190806554) (lf 1022425976594284558) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892579) (lf 7010555462912068419604) (lf 1892579) (lf 1892579)) (lf 3260741))) (node (node (node (lf 172037) (lf 3506559) (lf 172037) (lf 172037)) (node (lf 3288670245) (lf 8265123229802647207990) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 846773493613166640) (lf 5973286983) (lf 5973286983)) (node (lf 8523751535) (lf 738678305187987488) (lf 8523751535) (lf 8523751535))) (node (node (lf 1171471) (lf 1106032) (lf 1171471) (lf 1171471)) (node (lf 34637770743823) (lf 139653010145376) (lf 34637770743823) (lf 34637770743823)) (node (lf 6107619411) (lf 6124994649384040972300) (lf 6107619411) (lf 6107619411)) (node (lf 136904768684216) (lf 8117459201921619902512) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 1253401) (lf 15435874332) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 9298167939321234718810) (lf 103915996881045) (lf 103915996881045)) (node (lf 68725987057693) (lf 6789140487533087719438) (lf 68725987057693) (lf 68725987057693)) (lf 3522845)) (node (node (lf 12819062935) (lf 7600878309163263246382) (lf 12819062935) (lf 12819062935)) (node (lf 68723570860061) (lf 1022435872601735188) (lf 68723570860061) (lf 68723570860061)) (node (lf 108203214782563297027211302) (lf 8117450179329202356244) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211601))) (node (node (node (lf 204817) (lf 117656804573212) (lf 204817) (lf 204817)) (node (lf 1400875) (lf 7600977394952135344186) (lf 1400875) (lf 1400875)) (node (lf 6107537483) (lf 1022424880169648188) (lf 6107537483) (lf 6107537483)) (node (lf 62129856716849) (lf 7969840204539308245024) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288473613) (lf 1035947770123173978) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 8043708269816829296716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120960776290500) (lf 7010483400919983849484) (lf 120960776290500) (lf 120960776290500)) (node (lf 2089087) (lf 990900775847329862) (lf 2089087) (lf 2089087))) (node (node (lf 12416393365) (lf 113257214492700) (lf 12416393365) (lf 12416393365)) (node (lf 105015777091751) (lf 9298276031209849946212) (lf 105015777091751) (lf 105015777091751)) (node (lf 2089185) (lf 6493929535256949604372) (lf 2089185) (lf 2089185)) (lf 3440941)) (node (node (lf 1297089471455658000) (lf 8265069182209072152622) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 34638576148527) (lf 1044959918186889238) (lf 34638576148527) (lf 34638576148527)) (node (lf 66528037642341) (lf 747680006884605974) (lf 66528037642341) (lf 66528037642341)) (lf 3473755))) (node (node (node (lf 1646737) (lf 981880385338818606) (lf 1646737) (lf 1646737)) (node (lf 26941055131661) (lf 126457528238156) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132458639373) (lf 1044959921273897028) (lf 51132458639373) (lf 51132458639373)) (node (lf 811059) (lf 6789194542823244169252) (lf 811059) (lf 811059))) (node (node (lf 10134659219) (lf 1144050653854679160) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 9150611993433217990732) (lf 3959857203) (lf 3959857203)) (node (lf 14430036119) (lf 8117360102938608271372) (lf 14430036119) (lf 14430036119)) (lf 3416479)) (node (node (lf 33537319477275) (lf 126451354222620) (lf 33537319477275) (lf 33537319477275)) (node (lf 136901614297257) (lf 1022424876948422668) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332555735073) (lf 7231844334202947633172) (lf 53332555735073) (lf 53332555735073)) (lf 3522871)) (node (node (lf 88255274378863047984037892) (lf 117659824472116) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5033730115) (lf 1022413883174158368) (lf 5033730115) (lf 5033730115)) (node (lf 1117020816129196200) (lf 7305631313796454940698) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3260777)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 9297996782744185028662) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821732469624815622) (lf 1044959919126413348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194661) (lf 7969840201240773361690) (lf 7584194661) (lf 7584194661))) (node (node (lf 80999653353768227677749252) (lf 15033475168) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 123159932829786) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893165199) (lf 6124985642184786214924) (lf 13893165199) (lf 13893165199)) (node (lf 7986798647) (lf 1044926379995037734) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 981884780365135900) (lf 1237015) (lf 1237015)) (node (lf 93089501971846011145191444) (lf 9371981930616901648462) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12765696388194831515674) (lf 7010429358823966933006) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227925)) (node (node (lf 85837127663780156267462668) (lf 136350985551916) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 103916399648923) (lf 1044959917650018318) (lf 103916399648923) (lf 103916399648923)) (node (lf 107598678076773038304280644) (lf 7969786154746709934100) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260743))) (node (node (node (lf 1220741) (lf 126452897726469) (lf 1220741) (lf 1220741)) (node (lf 7046832169) (lf 9150620988537844842550) (lf 7046832169) (lf 7046832169)) (node (lf 7047028805) (lf 124806381568048) (lf 7047028805) (lf 7047028805)) (node (lf 7449927759) (lf 747685504442744864) (lf 7449927759) (lf 7449927759))) (node (node (lf 9961593105863934074886) (lf 16912523388) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 105015240155307) (lf 138553766936676) (lf 105015240155307) (lf 105015240155307)) (node (lf 1728659) (lf 675616915288408076) (lf 1728659) (lf 1728659)) (node (lf 1007675) (lf 7969849224932702535736) (lf 1007675) (lf 1007675))) (node (node (lf 5972893719) (lf 17046683676) (lf 5972893719) (lf 5972893719)) (node (lf 846776247694688404) (lf 9298185957018279116896) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15101305037) (lf 7010555459613533536270) (lf 15101305037) (lf 15101305037)) (lf 3277089)) (node (node (lf 1564827) (lf 112161863598126) (lf 1564827) (lf 1564827)) (node (lf 68723570745373) (lf 1022405086409916438) (lf 68723570745373) (lf 68723570745373)) (node (lf 1071984270166999206) (lf 1044916484390387732) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3424599))) (node (node (node (lf 598057) (lf 126452897726492) (lf 598057) (lf 598057)) (node (lf 3959808043) (lf 9298086856935755857978) (lf 3959808043) (lf 3959808043)) (node (lf 13893214411) (lf 1022435875286089788) (lf 13893214411) (lf 13893214411)) (node (lf 7584161873) (lf 8117423164328507850784) (lf 7584161873) (lf 7584161873))) (node (node (lf 5436219409) (lf 123152819290119) (lf 5436219409) (lf 5436219409)) (node (lf 91882494582086001678942224) (lf 9298086866831360507980) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 120960776175764) (lf 7969714092754625363980) (lf 120960776175764) (lf 120960776175764)) (lf 8523849849)) (node (node (lf 14564139161) (lf 1008926169741606940) (lf 14564139161) (lf 14564139161)) (node (lf 855785096552530070) (lf 1144050653250650224) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1794255) (lf 6493947549655459119124) (lf 1794255) (lf 1794255)) (lf 3440943)) (node (node (lf 2617548835) (lf 8486511175887282241582) (lf 2617548835) (lf 2617548835)) (node (lf 105015911309487) (lf 1022413882771505178) (lf 105015911309487) (lf 105015911309487)) (node (lf 66528037642313) (lf 828744800177422358) (lf 66528037642313) (lf 66528037642313)) (lf 3375457))) (node (node (node (lf 7379454317793767374980) (lf 927840488345157684) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538393350157) (lf 139651667968076) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939107644646129676) (lf 1044959921408114758) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056371) (lf 8560118002699601379364) (lf 2056371) (lf 2056371))) (node (node (lf 10403111059) (lf 1008900880973791260) (lf 10403111059) (lf 10403111059)) (node (lf 3959840787) (lf 1144026463994773580) (lf 3959840787) (lf 3959840787)) (node (lf 12691792317210438467608) (lf 7969840193544191967244) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3178761)) (node (node (lf 51129237069845) (lf 95669054717996) (lf 51129237069845) (lf 51129237069845)) (node (lf 833265998702641304) (lf 1022438071088152588) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510288929) (lf 8117288049742616723476) (lf 6510288929) (lf 6510288929)) (lf 3277113)) (node (node (lf 125906229436579) (lf 12080513076) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624729795) (lf 1022424878290599968) (lf 13624729795) (lf 13624729795)) (node (lf 893003) (lf 8560009910810986151962) (lf 893003) (lf 893003)) (lf 3457387))))) (node (node (node (node (node (lf 286725) (lf 3441009) (lf 286725) (lf 286725)) (node (lf 8412526040113556504708) (lf 8265060178308352278580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940559313576148996) (lf 1044959918857977888) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 811051) (lf 6789194537325686030362) (lf 811051) (lf 811051))) (node (node (lf 9597722763) (lf 12482723845) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307651596) (lf 13825343566) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 120960038027460) (lf 1044959922616074328) (lf 120960038027460) (lf 120960038027460)) (node (lf 8389599349) (lf 7010555472807673069606) (lf 8389599349) (lf 8389599349))) (node (node (lf 7748434236364146507923) (lf 981880382318559260) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 9150548944137946316878) (lf 12550856883) (lf 12550856883)) (node (lf 136903762043033) (lf 882782498147827724) (lf 136903762043033) (lf 136903762043033)) (lf 3326217)) (node (node (lf 33537319477269) (lf 102266124582956) (lf 33537319477269) (lf 33537319477269)) (node (lf 1116994424494424216) (lf 1022405085873045518) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 15101272225) (lf 8117306064141126238228) (lf 15101272225) (lf 15101272225)) (lf 3473723))) (node (node (node (lf 1335435) (lf 3473789) (lf 1335435) (lf 1335435)) (node (lf 8486322024707362447494) (lf 123157516910646) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8486430125394151096454) (lf 1022424878693253158) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693645) (lf 891797393983979546) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552835723) (lf 15301640199) (lf 112711552835723) (lf 112711552835723)) (node (lf 846773498580074636) (lf 138553095848026) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 62128917192783) (lf 7231790286609372577804) (lf 62128917192783) (lf 62128917192783)) (node (lf 8120901689) (lf 846773492338098224) (lf 8120901689) (lf 8120901689))) (node (node (lf 10256777044238889312262) (lf 1008908577555300380) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 101716973740181) (lf 9298167937122211463254) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725987057755) (lf 6125012664882062114830) (lf 68725987057755) (lf 68725987057755)) (lf 3227927)) (node (node (lf 10805764239) (lf 9298077842039919706156) (lf 10805764239) (lf 10805764239)) (node (lf 9224227823600260169882) (lf 1022408384810631188) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 127558718603428) (lf 7969840197942238478356) (lf 127558718603428) (lf 127558718603428)) (lf 3490125))) (node (node (node (lf 188423) (lf 100064618266652) (lf 188423) (lf 188423)) (node (lf 15637749927) (lf 123157785346106) (lf 15637749927) (lf 15637749927)) (node (lf 14564270279) (lf 1022424879901212728) (lf 14564270279) (lf 14564270279)) (node (lf 17114718439) (lf 792721500716531744) (lf 17114718439) (lf 17114718439))) (node (node (lf 7600842263877932630150) (lf 17046757502) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015105872015) (lf 139653412798566) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564352149) (lf 693631313797922828) (lf 14564352149) (lf 14564352149)) (node (lf 2072701) (lf 8117450201319434911804) (lf 2072701) (lf 2072701))) (node (node (lf 5972959257) (lf 1035940071326973980) (lf 5972959257) (lf 5972959257)) (node (lf 31339772698647) (lf 1135030259722092640) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101288655) (lf 8117414147233648443406) (lf 15101288655) (lf 15101288655)) (lf 3260709)) (node (node (lf 855771900466610318) (lf 126455514972206) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 103916332548268) (lf 1022420479572934678) (lf 103916332548268) (lf 103916332548268)) (node (lf 66527500755045) (lf 693636811356061718) (lf 66527500755045) (lf 66527500755045)) (lf 3227993))) (node (node (node (lf 1646727) (lf 138547525812252) (lf 1646727) (lf 1646727)) (node (lf 11611234443) (lf 9298167921729048674362) (lf 11611234443) (lf 11611234443)) (node (lf 13893197963) (lf 1022425979815510078) (lf 13893197963) (lf 13893197963)) (node (lf 958563) (lf 891800692518862880) (lf 958563) (lf 958563))) (node (node (lf 11879456909) (lf 1117018059967332359) (lf 11879456909) (lf 11879456909)) (node (lf 797232803100295312) (lf 8412724216084984234060) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12618104419557713788998) (lf 7010510422517748121612) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 8523751521)) (node (node (lf 12550627475) (lf 1035951066443415580) (lf 12550627475) (lf 12550627475)) (node (lf 31339772813353) (lf 1022401787203895308) (lf 31339772813353) (lf 31339772813353)) (node (lf 2089167) (lf 7969687075554907602964) (lf 2089167) (lf 2089167)) (lf 3244337)) (node (node (lf 12013854883) (lf 100067638165556) (lf 12013854883) (lf 12013854883)) (node (lf 17114325179) (lf 1022425977399590938) (lf 17114325179) (lf 17114325179)) (node (lf 136904835915945) (lf 891795194960723990) (lf 136904835915945) (lf 136904835915945)) (lf 3506533)))) (node (node (node (node (lf 286731) (lf 3391859) (lf 286731) (lf 286731)) (node (lf 56628003266595) (lf 1008905280094470196) (lf 56628003266595) (lf 56628003266595)) (node (lf 15369543875) (lf 1022420480512458788) (lf 15369543875) (lf 15369543875)) (node (lf 1958091) (lf 7305703371390492999706) (lf 1958091) (lf 1958091))) (node (node (lf 10403045515) (lf 13691297868) (lf 10403045515) (lf 10403045515)) (node (lf 97318390292621) (lf 119861129461846) (lf 97318390292621) (lf 97318390292621)) (node (lf 120960037978252) (lf 6124958620587021942796) (lf 120960037978252) (lf 120960037978252)) (node (lf 7852564533) (lf 828753596270444582) (lf 7852564533) (lf 7852564533))) (node (node (lf 10182728842672787832836) (lf 819754091852234780) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12550824083) (lf 9150566958536455831630) (lf 12550824083) (lf 12550824083)) (node (lf 16711884953) (lf 990868890010124300) (lf 16711884953) (lf 16711884953)) (lf 3162383)) (node (node (lf 51131384602653) (lf 113261241024556) (lf 51131384602653) (lf 51131384602653)) (node (lf 94905178124558541550665754) (lf 1022418280012775438) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 827491) (lf 747678907372978196) (lf 827491) (lf 827491)) (lf 3547567))) (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 138550679928886) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 1022438072832983078) (lf 1646665) (lf 1646665)) (node (lf 7315497005) (lf 8560280126788628873242) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046280383705464964) (lf 15436144742) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189316623) (lf 15033303136) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553901350691461298454544) (lf 8117234002149041668108) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712007864) (lf 7969849220534656024624) (lf 16712007864) (lf 16712007864))) (node (node (lf 14429642899) (lf 14630469660) (lf 14429642899) (lf 14429642899)) (node (lf 103916265447589) (lf 1117010363386036310) (lf 103916265447589) (lf 103916265447589)) (node (lf 68725718605853) (lf 6125039686479826386958) (lf 68725718605853) (lf 68725718605853)) (lf 3277083)) (node (node (lf 1319055) (lf 1144008871808729132) (lf 1319055) (lf 1319055)) (node (lf 68723570860085) (lf 1022424877485293588) (lf 68723570860085) (lf 68723570860085)) (node (lf 57731273252903) (lf 7969849205141493235732) (lf 57731273252903) (lf 57731273252903)) (lf 3440975))) (node (node (node (lf 1237127) (lf 1105948) (lf 1237127) (lf 1237127)) (node (lf 12416589993) (lf 136351925076026) (lf 12416589993) (lf 12416589993)) (node (lf 15638143177) (lf 1022438074040942648) (lf 15638143177) (lf 15638143177)) (node (lf 17114718383) (lf 828750297735561248) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473615) (lf 1135019265344110668) (lf 3288473615) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 138555109113976) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832836757) (lf 6493974566855176880140) (lf 14832836757) (lf 14832836757)) (node (lf 16980590812) (lf 8560181070686570725444) (lf 16980590812) (lf 16980590812))) (node (node (lf 12416393367) (lf 1008919572671741980) (lf 12416393367) (lf 12416393367)) (node (lf 105015777091763) (lf 9298194966416557129828) (lf 105015777091763) (lf 105015777091763)) (node (lf 1843415) (lf 990869989521752078) (lf 1843415) (lf 1843415)) (lf 3227943)) (node (node (lf 1297054836503805968) (lf 139649654702126) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1135011022429913260) (lf 124804636737558) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 62129454243913) (lf 7969714098252183502870) (lf 62129454243913) (lf 62129454243913)) (lf 3359067))) (node (node (node (lf 1646725) (lf 11677319173) (lf 1646725) (lf 1646725)) (node (lf 12550758563) (lf 117661435084876) (lf 12550758563) (lf 12550758563)) (node (lf 51132727140421) (lf 124807723745348) (lf 51132727140421) (lf 51132727140421)) (node (lf 974931) (lf 8117540257918819696672) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 1135033558995271782) (lf 1543675923) (lf 1543675923)) (node (lf 97318323159184) (lf 9371954907919625748556) (lf 97318323159184) (lf 97318323159184)) (node (lf 14564384919) (lf 7010555458514021908492) (lf 14564384919) (lf 14564384919)) (lf 8121098337)) (node (node (lf 981886983751221386) (lf 1035953265466703900) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11511308765289750265880) (lf 1022413881831981068) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510321753) (lf 6789122476433113088020) (lf 6510321753) (lf 6510321753)) (lf 3424565)) (node (node (lf 55528894308389) (lf 9297996781644673400884) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325167) (lf 1044959918455324698) (lf 17114325167) (lf 17114325167)) (node (lf 1117020816129425576) (lf 6936696432321592819738) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3506535)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952419553286) (lf 102266795671606) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1630279) (lf 124805576261668) (lf 1630279) (lf 1630279)) (node (lf 2056395) (lf 8560081968405024210970) (lf 2056395) (lf 2056395))) (node (node (lf 7453250302387237781643) (lf 14630469637) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511141) (lf 136353804124246) (lf 103915728511141) (lf 103915728511141)) (node (lf 12322920481182758551622) (lf 5682263784414951669772) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523800663) (lf 7969849215037097885734) (lf 8523800663) (lf 8523800663))) (node (node (lf 12147925139) (lf 12214255644) (lf 12147925139) (lf 12147925139)) (node (lf 33538930286613) (lf 9150593980134220103758) (lf 33538930286613) (lf 33538930286613)) (node (lf 12765696388745191374874) (lf 6051198666989325418510) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3326223)) (node (node (lf 51131384569869) (lf 125355869110316) (lf 51131384569869) (lf 51131384569869)) (node (lf 105016045559987) (lf 124804099866638) (lf 105016045559987) (lf 105016045559987)) (node (lf 1859779) (lf 7231916391796985692180) (lf 1859779) (lf 1859779)) (lf 3293509))) (node (node (node (lf 303109) (lf 3539327) (lf 303109) (lf 303109)) (node (lf 3825541157) (lf 1008906379606097974) (lf 3825541157) (lf 3825541157)) (node (lf 7047028807) (lf 1022420481317765168) (lf 7047028807) (lf 7047028807)) (node (lf 7584211023) (lf 8117306070738196004896) (lf 7584211023) (lf 7584211023))) (node (node (lf 9961448974183116652550) (lf 16643981317) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 34637770711055) (lf 126459138850916) (lf 34637770711055) (lf 34637770711055)) (node (lf 1761491) (lf 6493929530858903093260) (lf 1761491) (lf 1761491)) (node (lf 1024123) (lf 990888681219424304) (lf 1024123) (lf 1024123))) (node (node (lf 1677910037) (lf 917532) (lf 1677910037) (lf 1677910037)) (node (lf 846777897163571364) (lf 9371954915616207143002) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 68725718491165) (lf 7305658328797149446158) (lf 68725718491165) (lf 68725718491165)) (lf 3178785)) (node (node (lf 1269911) (lf 8264961095818015064110) (lf 1269911) (lf 1269911)) (node (lf 33538661785629) (lf 1022438071625023508) (lf 33538661785629) (lf 33538661785629)) (node (lf 128108608413863) (lf 891794095449096212) (lf 128108608413863) (lf 128108608413863)) (lf 3244369))) (node (node (node (lf 335889) (lf 123151744991239) (lf 335889) (lf 335889)) (node (lf 3154485291) (lf 8265060181606887161914) (lf 3154485291) (lf 3154485291)) (node (lf 6107553867) (lf 1022425979681292348) (lf 6107553867) (lf 6107553867)) (node (lf 62129722695761) (lf 8117414157129253093408) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5435957261) (lf 1026943869403299936) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 8412643151291691417676) (lf 1450033) (lf 1450033)) (node (lf 120960776290452) (lf 7231844329804901122060) (lf 120960776290452) (lf 120960776290452)) (node (lf 14093884496544902529086) (lf 1044943972181082182) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14563877013) (lf 1117005965339246620) (lf 14563877013) (lf 14563877013)) (node (lf 105015777091735) (lf 1135033558256975974) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698602703) (lf 6789077440436839301140) (lf 14698602703) (lf 14698602703)) (lf 3457325)) (node (node (lf 1297089471455625232) (lf 8486430111093989425198) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 69823216705591) (lf 1022405086678351898) (lf 69823216705591) (lf 69823216705591)) (node (lf 62129454227529) (lf 6936768487716607623190) (lf 62129454227529) (lf 62129454227529)) (lf 3490139))) (node (node (node (lf 1384601) (lf 12080021509) (lf 1384601) (lf 1384601)) (node (lf 24741897609229) (lf 13691125836) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 124807857963078) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 679987) (lf 6936768495413189017636) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 1144052852877934716) (lf 10403094675) (lf 10403094675)) (node (lf 3557187619) (lf 1035940071998275660) (lf 3557187619) (lf 3557187619)) (node (lf 972895731106496662) (lf 8560081960708442816524) (lf 972895731106496662) (lf 972895731106496662)) (lf 3514795)) (node (node (lf 51129505521691) (lf 1117019159478976540) (lf 51129505521691) (lf 51129505521691)) (node (lf 136901614297241) (lf 1022425976460066828) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510321697) (lf 7305631310497920057364) (lf 6510321697) (lf 6510321697)) (lf 3178809)) (node (node (lf 88255274414891845003001860) (lf 119858847760436) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5570617411) (lf 1022418281220735008) (lf 5570617411) (lf 5570617411)) (node (lf 1117020815994978472) (lf 720660608143589402) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3359083)))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 112162400469046) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821735768226848774) (lf 1022413883576811558) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8389533805) (lf 8117414153830718210074) (lf 8389533805) (lf 8389533805))) (node (node (lf 81000833945388945089052676) (lf 15033171975) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 846773498580123812) (lf 125358956118106) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1071970524325265550) (lf 6493920523659648335884) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7986667575) (lf 6936804530807277813808) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832447000599) (lf 1008906378532012060) (lf 47832447000599) (lf 47832447000599)) (node (lf 93091568025198314593337380) (lf 9298276019115222040654) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832853147) (lf 666610815545278478) (lf 14832853147) (lf 14832853147)) (lf 3277077)) (node (node (lf 10805797015) (lf 138550008840236) (lf 10805797015) (lf 10805797015)) (node (lf 9224227824150620029098) (lf 1022399588717477908) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076773038304280612) (lf 8117360107336654782484) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3342663))) (node (node (node (lf 1351813) (lf 9060614149) (lf 1351813) (lf 1351813)) (node (lf 7046897705) (lf 112162668904506) (lf 7046897705) (lf 7046897705)) (node (lf 5973352521) (lf 1022435874480783408) (lf 5973352521) (lf 5973352521)) (node (lf 7449927727) (lf 8117315077937450762272) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956875) (lf 16912539772) (lf 9731956875) (lf 9731956875)) (node (lf 105015240155303) (lf 139653278580836) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134467) (lf 5903651734897633214476) (lf 14430134467) (lf 14430134467)) (node (lf 2072827) (lf 8117423177522647384120) (lf 2072827) (lf 2072827))) (node (node (lf 2214797333) (lf 927853678659469340) (lf 2214797333) (lf 2214797333)) (node (lf 846777897163456660) (lf 1035951067114553440) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 16980386013) (lf 792711605111881742) (lf 16980386013) (lf 16980386013)) (lf 3326241)) (node (node (lf 12819030159) (lf 113261375242286) (lf 12819030159) (lf 12819030159)) (node (lf 103916399665325) (lf 1022407285433204758) (lf 103916399665325) (lf 103916399665325)) (node (lf 1044962122311188646) (lf 8560280123490093989908) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3473751))) (node (node (node (lf 79791760605869320014184452) (lf 7516422151) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959775267) (lf 8265105217603160948794) (lf 3959775267) (lf 3959775267)) (node (lf 13758980291) (lf 1130522266342981692) (lf 13758980291) (lf 13758980291)) (node (lf 7584161841) (lf 7305793446681575456800) (lf 7584161841) (lf 7584161841))) (node (node (lf 9731956877) (lf 123154362925152) (lf 9731956877) (lf 9731956877)) (node (lf 11216124826914795094032) (lf 963882477960216652) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1761367) (lf 8117288045344570212364) (lf 1761367) (lf 1761367)) (lf 8523849841)) (node (node (lf 1269787) (lf 1026940568519524380) (lf 1269787) (lf 1269787)) (node (lf 828762948696850582) (lf 124805710831654) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 2089179) (lf 6789095454835348815892) (lf 2089179) (lf 2089179)) (lf 3457327)) (node (node (lf 87650737709102135901454371) (lf 1008901981559586862) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12819325111) (lf 1022418280818081818) (lf 12819325111) (lf 12819325111)) (node (lf 66528037642281) (lf 855766397941694486) (lf 66528037642281) (lf 66528037642281)) (lf 3514795))) (node (node (node (lf 1138699) (lf 1035926879402246196) (lf 1138699) (lf 1138699)) (node (lf 33538124849165) (lf 117661569302606) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114897932) (lf 124809065988176) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1859795) (lf 990882084149657636) (lf 1859795) (lf 1859795))) (node (node (lf 12013723795) (lf 11677319196) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 9298276018015710412876) (lf 12282405043) (lf 12282405043)) (node (lf 103972048137830297584074776) (lf 8117414146134136815628) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3211529)) (node (node (lf 33537051025421) (lf 6862999537914772619308) (lf 33537051025421) (lf 33537051025421)) (node (lf 1116994424628740264) (lf 1044959917515800588) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 6510223393) (lf 8560009907512451268628) (lf 6510223393) (lf 6510223393)) (lf 3309881)) (node (node (lf 125906229502117) (lf 136351522422836) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161600707) (lf 1022425977802244128) (lf 14161600707) (lf 14161600707)) (node (lf 892971) (lf 6494001596149522546714) (lf 892971) (lf 892971)) (lf 3539307))))) (node (node (node (node (node (lf 548869) (lf 3457393) (lf 548869) (lf 548869)) (node (lf 8412526040113757855876) (lf 8265069185507607035956) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11953940561512800755716) (lf 1022408385884373028) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 614443) (lf 6936768489915630878746) (lf 614443) (lf 614443))) (node (node (lf 10403029131) (lf 12483338298) (lf 10403029131) (lf 10403029131)) (node (lf 90673421238057828838834188) (lf 136353267253326) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 112713499443340) (lf 1044959922884509788) (lf 112713499443340) (lf 112713499443340)) (node (lf 8121131061) (lf 792724799251415078) (lf 8121131061) (lf 8121131061))) (node (node (lf 1220629) (lf 1008901980485435420) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 8265123242996786741326) (lf 12282388643) (lf 12282388643)) (node (lf 15101272265) (lf 8117450174931155845132) (lf 15101272265) (lf 15101272265)) (lf 3195149)) (node (node (lf 51129505521685) (lf 8264979109117012951084) (lf 51129505521685) (lf 51129505521685)) (node (lf 1531963) (lf 1022407284896333838) (lf 1531963) (lf 1531963)) (node (lf 123709890961569) (lf 6494001592850987663380) (lf 123709890961569) (lf 123709890961569)) (lf 3506491))) (node (node (node (lf 1597579) (lf 3506557) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 126456051843126) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 1022425978204897318) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693613) (lf 972862187813601306) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552868493) (lf 15301927012) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 139652607492186) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 7305577262904345001996) (lf 62128917192781) (lf 62128917192781)) (node (lf 66527500640313) (lf 8117414165925346115632) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12282175639) (lf 13690830876) (lf 12282175639) (lf 12282175639)) (node (lf 103915996995749) (lf 9371954913417183887446) (lf 103915996995749) (lf 103915996995749)) (node (lf 53332555816989) (lf 6493947546356924235790) (lf 53332555816989) (lf 53332555816989)) (lf 3277079)) (node (node (lf 12819112087) (lf 9298140892434703007788) (lf 12819112087) (lf 12819112087)) (node (lf 1548349) (lf 1022413882368851988) (lf 1548349) (lf 1548349)) (node (lf 1044961022799544484) (lf 8117414150532183326740) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3539277))) (node (node (node (lf 319495) (lf 102263641554972) (lf 319495) (lf 319495)) (node (lf 11879653541) (lf 125356808634426) (lf 11879653541) (lf 11879653541)) (node (lf 15638012103) (lf 1022425979412856888) (lf 15638012103) (lf 15638012103)) (node (lf 16040911055) (lf 7969786161343779700768) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 1026932874287022156) (lf 1187857) (lf 1187857)) (node (lf 131403384938639) (lf 16643981424) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832787653) (lf 7969687071156861091852) (lf 14832787653) (lf 14832787653)) (node (lf 8389500989) (lf 972880879511273532) (lf 8389500989) (lf 8389500989))) (node (node (lf 5973155865) (lf 1117004865827602460) (lf 5973155865) (lf 5973155865)) (node (lf 34638307581975) (lf 1144037459111051360) (lf 34638307581975) (lf 34638307581975)) (node (lf 17114603739) (lf 855761999895183374) (lf 17114603739) (lf 17114603739)) (lf 3309861)) (node (node (lf 1318945) (lf 11677859886) (lf 1318945) (lf 1318945)) (node (lf 1135011022429913260) (lf 1130506870629826582) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 57731273498697) (lf 6125039690877872898070) (lf 57731273498697) (lf 57731273498697)) (lf 3277145))) (node (node (node (lf 1187973) (lf 11543085061) (lf 1187973) (lf 1187973)) (node (lf 11745452195) (lf 9371954898024021098554) (lf 11745452195) (lf 11745452195)) (node (lf 8043708269824413548682) (lf 124807321092158) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 958547) (lf 972865486348484640) (lf 958547) (lf 958547))) (node (node (lf 11879587985) (lf 126452897808486) (lf 11879587985) (lf 11879587985)) (node (lf 97318457409704) (lf 8486511192379956658252) (lf 97318457409704) (lf 97318457409704)) (node (lf 12618104419557713788950) (lf 747674509326467084) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 8389599345)) (node (node (lf 14698111123) (lf 123152819290140) (lf 14698111123) (lf 14698111123)) (node (lf 31339772813337) (lf 1022405085738827788) (lf 31339772813337) (lf 31339772813337)) (node (lf 1144037465285902542) (lf 8117261028144852451348) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3260721)) (node (node (lf 8338730055520019054755) (lf 8264961099116549947444) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819292335) (lf 124804905173018) (lf 12819292335) (lf 12819292335)) (node (lf 136904835899593) (lf 990874387568263190) (lf 136904835899593) (lf 136904835899593)) (lf 3408231)))) (node (node (node (node (lf 286739) (lf 3424627) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 9371972909123995729972) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758963909) (lf 1022421580024102948) (lf 13758963909) (lf 13758963909)) (node (lf 1958059) (lf 792718202181648410) (lf 1958059) (lf 1958059))) (node (node (lf 13624270987) (lf 13825064965) (lf 13624270987) (lf 13624270987)) (node (lf 103915460059301) (lf 123159664394326) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 6493893502061884063756) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 8560118003799113007142) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182836929063844724740) (lf 12080021532) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 6863008549520194945170) (lf 9298140911126400680014) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9150593986187843141784) (lf 1044912086343876620) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3211535)) (node (node (lf 33537050976269) (lf 117659287601196) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550600218) (lf 1022420479036063758) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843875) (lf 6789194534027151147028) (lf 843875) (lf 843875)) (lf 3195205))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 139650191573046) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 1044959919260631078) (lf 4899528773) (lf 4899528773)) (node (lf 1957999) (lf 6125057710773940551712) (lf 1957999) (lf 1957999))) (node (node (lf 918828891447050372) (lf 917509) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34637904994319) (lf 136354475212896) (lf 34637904994319) (lf 34637904994319)) (node (lf 101553901350691461164236816) (lf 8559955859918876213260) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16711876792) (lf 8117423173124600873008) (lf 16711876792) (lf 16711876792))) (node (node (lf 14429905047) (lf 15033171996) (lf 14429905047) (lf 14429905047)) (node (lf 103916265447573) (lf 8486511200076538052698) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725987057741) (lf 6493974567954688507918) (lf 68725987057741) (lf 68725987057741)) (lf 3375389)) (node (node (lf 1564833) (lf 98967723868206) (lf 1564833) (lf 1564833)) (node (lf 33539064438813) (lf 1022425976996937748) (lf 33539064438813) (lf 33539064438813)) (node (lf 108203214782563847118798918) (lf 8117423157731438084116) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457359))) (node (node (node (lf 1368199) (lf 112159246352412) (lf 1368199) (lf 1368199)) (node (lf 15637815465) (lf 138550948364346) (lf 15637815465) (lf 15637815465)) (node (lf 1044953874296258756) (lf 1044959920468590648) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040714415) (lf 8117396142730743578656) (lf 16040714415) (lf 16040714415))) (node (node (lf 5435957263) (lf 963883579015348302) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715651726) (lf 139654620758136) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564237461) (lf 6789122472035066576908) (lf 14564237461) (lf 14564237461)) (node (lf 16980590780) (lf 990899676335702084) (lf 16980590780) (lf 16980590780))) (node (node (lf 14563877015) (lf 1026933971449659420) (lf 14563877015) (lf 14563877015)) (node (lf 101717107957927) (lf 1135032458745348196) (lf 101717107957927) (lf 101717107957927)) (node (lf 17114603727) (lf 5903633724897170210836) (lf 17114603727) (lf 17114603727)) (lf 3260711)) (node (node (lf 10625756950164750401552) (lf 7600977388355065577518) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 138551150149804) (lf 1022435872735952918) (lf 138551150149804) (lf 138551150149804)) (node (lf 62129454243881) (lf 6125057705276382412822) (lf 62129454243881) (lf 62129454243881)) (lf 3391835))) (node (node (node (lf 1253521) (lf 11678031918) (lf 1253521) (lf 1253521)) (node (lf 12550758539) (lf 119860458373196) (lf 12550758539) (lf 12550758539)) (node (lf 44535388872717) (lf 1022435875822960708) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 8560280130087163756576) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 139647037456496) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 8486529206778466173004) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 7305703363693911605260) (lf 119311441649815) (lf 119311441649815)) (lf 3227907)) (node (node (lf 18143888236565) (lf 125351842578460) (lf 18143888236565) (lf 18143888236565)) (node (lf 11511308765289616048152) (lf 1022418279878557708) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332555800609) (lf 6936696429023057936404) (lf 53332555800609) (lf 53332555800609)) (lf 3424567)) (node (node (lf 55528894341157) (lf 112162266251316) (lf 55528894341157) (lf 55528894341157)) (node (lf 1144019321196298414) (lf 1022407286104293408) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1049465172316979368) (lf 7010483408616565243930) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3539303)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 100617059360931) (lf 7896044233139708969014) (lf 100617059360931) (lf 100617059360931)) (node (lf 56630687948871) (lf 1022435873675477028) (lf 56630687948871) (lf 56630687948871)) (node (lf 1663147) (lf 828746999200677914) (lf 1663147) (lf 1663147))) (node (node (lf 1155085) (lf 14630821978) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 138552827412566) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920481182758551566) (lf 5903624713299868942348) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523800631) (lf 8117423167627042734118) (lf 8523800631) (lf 8523800631))) (node (node (lf 12147957909) (lf 927841584031383580) (lf 12147957909) (lf 12147957909)) (node (lf 31339638464533) (lf 9298167932724164952142) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696388745191309338) (lf 6124985643284297842702) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3178773)) (node (node (lf 85837127537679366701088780) (lf 126455380754476) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 105016045559963) (lf 1022435872199081998) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859747) (lf 7305703368091958116372) (lf 1859747) (lf 1859747)) (lf 3342661))) (node (node (node (lf 565253) (lf 113258757996549) (lf 565253) (lf 565253)) (node (lf 7046766629) (lf 9371954895824997842998) (lf 7046766629) (lf 7046766629)) (node (lf 5436416069) (lf 1022424879364341808) (lf 5436416069) (lf 5436416069)) (node (lf 7584210991) (lf 6494001599448057430048) (lf 7584210991) (lf 7584210991))) (node (node (lf 9961593089371192508422) (lf 16644087928) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 91277957943850287122169894) (lf 15301738596) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1794259) (lf 6789077436038792790028) (lf 1794259) (lf 1794259)) (node (lf 1040507) (lf 8560280138883256778800) (lf 1040507) (lf 1040507))) (node (node (lf 2214797335) (lf 16643981340) (lf 2214797335) (lf 2214797335)) (node (lf 846777897163571348) (lf 8486529217773582450784) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14832853197) (lf 747675608838094862) (lf 14832853197) (lf 14832853197)) (lf 3211553)) (node (node (lf 12819062927) (lf 102266258800686) (lf 12819062927) (lf 12819062927)) (node (lf 68723570810925) (lf 1044959918052671508) (lf 68723570810925) (lf 68723570810925)) (node (lf 131407143297191) (lf 972858889278717972) (lf 131407143297191) (lf 131407143297191)) (lf 3260753))) (node (node (node (lf 335897) (lf 123154362794012) (lf 335897) (lf 335897)) (node (lf 3959791659) (lf 7896134307331279798330) (lf 3959791659) (lf 3959791659)) (node (lf 6107521091) (lf 124807186874428) (lf 6107521091) (lf 6107521091)) (node (lf 7584194641) (lf 855771895499833376) (lf 7584194641) (lf 7584194641))) (node (node (lf 3288604689) (lf 1035951068658057312) (lf 3288604689) (lf 3288604689)) (node (lf 62125695688749) (lf 927853680941187148) (lf 62125695688749) (lf 62125695688749)) (node (lf 118761350267028) (lf 7305631306099873546252) (lf 118761350267028) (lf 118761350267028)) (node (lf 17114718399) (lf 990910671452045392) (lf 17114718399) (lf 17114718399))) (node (node (lf 12416458905) (lf 981902372551442460) (lf 12416458905) (lf 12416458905)) (node (lf 101717107859607) (lf 9298276032309361573990) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794263) (lf 675621313334919188) (lf 1794263) (lf 1794263)) (lf 3506477)) (node (node (lf 10625756950164750401552) (lf 9298086850338686091310) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 69823216705583) (lf 1022407285701640218) (lf 69823216705583) (lf 69823216705583)) (node (lf 62129454227497) (lf 7010555464011580047382) (lf 62129454227497) (lf 62129454227497)) (lf 3539291))) (node (node (node (lf 1646745) (lf 12080685108) (lf 1646745) (lf 1646745)) (node (lf 33538393350181) (lf 136353133035596) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344237589254090412032012) (lf 1022435875957178438) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 111830139851395718072385586) (lf 792723699739787300) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013707411) (lf 11543085084) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 9150621000632472748108) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 828739302619283468) (lf 1777753) (lf 1777753)) (lf 3547567)) (node (node (lf 15944730714125) (lf 136347495825436) (lf 15944730714125) (lf 15944730714125)) (node (lf 136901614280873) (lf 124803965648908) (lf 136901614280873) (lf 136901614280873)) (node (lf 6510288977) (lf 720657309608706068) (lf 6510288977) (lf 6510288977)) (lf 3211577)) (node (node (lf 99517413499043) (lf 123157382692916) (lf 99517413499043) (lf 99517413499043)) (node (lf 13356277955) (lf 1022420480244023328) (lf 13356277955) (lf 13356277955)) (node (lf 893027) (lf 7969714100451206758426) (lf 893027) (lf 893027)) (lf 3391851)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 6715398561535624495238) (lf 113261912113206) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127007486173379) (lf 1022418281623388198) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584194637) (lf 855768596964950042) (lf 7584194637) (lf 7584194637))) (node (node (lf 81000834017446539126980612) (lf 15033491552) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 126458467762266) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750412365) (lf 6789068428839538032652) (lf 53331750412365) (lf 53331750412365)) (node (lf 2039929) (lf 7010591507102250238000) (lf 2039929) (lf 2039929))) (node (node (lf 10256632912558071889926) (lf 1035927976698888220) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93091568025198314593337364) (lf 8265123247394833252438) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224362949183415074970) (lf 6051207674188580175886) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293461)) (node (node (lf 10805797007) (lf 139649520484396) (lf 10805797007) (lf 10805797007)) (node (lf 9224227824150620029082) (lf 1022401787740766228) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678076771388835266596) (lf 8560081965106489327636) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375437))) (node (node (node (lf 1613957) (lf 95666437472284) (lf 1613957) (lf 1613957)) (node (lf 11342766245) (lf 113262180548666) (lf 11342766245) (lf 11342766245)) (node (lf 7047094345) (lf 1022438073504071728) (lf 7047094345) (lf 7047094345)) (node (lf 8523735119) (lf 6789194540624220913696) (lf 8523735119) (lf 8523735119))) (node (node (lf 11745222795) (lf 17046683653) (lf 11745222795) (lf 11745222795)) (node (lf 97318524477583) (lf 15435956326) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134419) (lf 6493947545257412608012) (lf 14430134419) (lf 14430134419)) (node (lf 2089211) (lf 990893079265935416) (lf 2089211) (lf 2089211))) (node (node (lf 3825410069) (lf 981896874993221660) (lf 3825410069) (lf 3825410069)) (node (lf 1499191) (lf 9298194964217533874272) (lf 1499191) (lf 1499191)) (node (lf 139103322218701) (lf 8117360104038119899150) (lf 139103322218701) (lf 139103322218701)) (lf 3522851)) (node (node (lf 1237135) (lf 117659421818926) (lf 1237135) (lf 1237135)) (node (lf 139100906021045) (lf 1022408384944848918) (lf 139100906021045) (lf 139100906021045)) (node (lf 1071983720075411622) (lf 5903651740395191353366) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3490135))) (node (node (node (lf 1187975) (lf 9060614172) (lf 1187975) (lf 1187975)) (node (lf 11745468587) (lf 9298122885732774887482) (lf 11745468587) (lf 11745468587)) (node (lf 14698520779) (lf 1022438074309378108) (lf 14698520779) (lf 14698520779)) (node (lf 62129454063665) (lf 882793493264105504) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805715087) (lf 1035953267681312868) (lf 10805715087) (lf 10805715087)) (node (lf 11216124826914660876304) (lf 8265123241897275113548) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48934106587207) (lf 8560009903114404757516) (lf 48934106587207) (lf 48934106587207)) (lf 8523849825)) (node (node (lf 50029725442067) (lf 1035947767908483100) (lf 50029725442067) (lf 50029725442067)) (node (lf 855785096552431766) (lf 1022395190134030348) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 17114521807) (lf 6936669407425293664276) (lf 17114521807) (lf 17114521807)) (lf 3522863)) (node (node (lf 11208532131) (lf 9298167915131978907694) (lf 11208532131) (lf 11208532131)) (node (lf 140200551866551) (lf 1022420479841370138) (lf 140200551866551) (lf 140200551866551)) (node (lf 108807751488355205487591464) (lf 7969849206241004863510) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3375461))) (node (node (node (lf 1006739467) (lf 12214902838) (lf 1006739467) (lf 1006739467)) (node (lf 59926403915789) (lf 119860592590926) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 124809334456400) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 1044925280483409956) (lf 1859763) (lf 1859763))) (node (node (lf 14161207443) (lf 918829986595848220) (lf 14161207443) (lf 14161207443)) (node (lf 12550840499) (lf 9372081008709192351820) (lf 12550840499) (lf 12550840499)) (node (lf 12691900407449987383320) (lf 855760900383555596) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3227913)) (node (node (lf 51129237069837) (lf 98967589650476) (lf 51129237069837) (lf 51129237069837)) (node (lf 1116994424628740248) (lf 1022398488803180558) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 12986944727638820388896) (lf 6493992585651732906004) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3359035)) (node (node (lf 6641602578041397330052) (lf 138550545711156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8338874188302428700867) (lf 124805307826208) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909387) (lf 6789149501329412243482) (lf 909387) (lf 909387)) (lf 3285391))))) (node (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 8486430114392524308532) (lf 1368103) (lf 1368103)) (node (lf 13758931139) (lf 1022413883442593828) (lf 13758931139) (lf 13758931139)) (node (lf 109412288176133264657432618) (lf 7010555466210603302938) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476770955) (lf 12483354682) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238059478307602444) (lf 138552290541646) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 120960038027404) (lf 5534662810227242549260) (lf 120960038027404) (lf 120960038027404)) (node (lf 8389566565) (lf 8117360117232259432486) (lf 8389566565) (lf 8389566565))) (node (node (lf 29139004497941) (lf 1035923578652311580) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388627) (lf 8412697195586731589710) (lf 12282388627) (lf 12282388627)) (node (lf 16711950553) (lf 891789697402585100) (lf 16711950553) (lf 16711950553)) (lf 3244301)) (node (node (lf 33537319477261) (lf 9297996777246626889772) (lf 33537319477261) (lf 33537319477261)) (node (lf 34638710399003) (lf 1022408384407977998) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709823844512) (lf 6789149498030877360148) (lf 123709823844512) (lf 123709823844512)) (lf 3522875))) (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 12214730806) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093574) (lf 124805710479398) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8389501005) (lf 990876586591518746) (lf 8389501005) (lf 8389501005))) (node (node (lf 774698310208405636) (lf 15435874309) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189349391) (lf 125359358771296) (lf 26941189349391) (lf 26941189349391)) (node (lf 101553310987325458780586000) (lf 666609716033650700) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136904835801273) (lf 7305766433879904206896) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14429659287) (lf 13825064988) (lf 14429659287) (lf 14429659287)) (node (lf 103915996995733) (lf 9150611998930776129622) (lf 103915996995733) (lf 103915996995733)) (node (lf 68725718605901) (lf 7010456380421731205134) (lf 68725718605901) (lf 68725718605901)) (lf 3293463)) (node (node (lf 1319063) (lf 1008900882047959084) (lf 1319063) (lf 1319063)) (node (lf 33539064504365) (lf 1022418280415428628) (lf 33539064504365) (lf 33539064504365)) (node (lf 125909249589412) (lf 8560136008302017871892) (lf 125909249589412) (lf 125909249589412)) (lf 3359055))) (node (node (node (lf 581639) (lf 229381) (lf 581639) (lf 581639)) (node (lf 12416524453) (lf 126456320278586) (lf 12416524453) (lf 12416524453)) (node (lf 14564270277) (lf 124806918438968) (lf 14564270277) (lf 14564270277)) (node (lf 16040911023) (lf 8117360113933724549152) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973581) (lf 1035940073541779532) (lf 1140973581) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 16912449648) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832787605) (lf 8117261023746805940236) (lf 14832787605) (lf 14832787605)) (node (lf 8389369917) (lf 8117540273311982485564) (lf 8389369917) (lf 8389369917))) (node (node (lf 10268893333) (lf 1135019264605519900) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730989123407855654) (lf 9372081019704308629600) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843419) (lf 7969849201842958352398) (lf 1843419) (lf 1843419)) (lf 3162407)) (node (node (lf 53328528777241) (lf 136351119769646) (lf 53328528777241) (lf 53328528777241)) (node (lf 138551150198964) (lf 1022424877619511318) (lf 138551150198964) (lf 138551150198964)) (node (lf 57731273498665) (lf 6789122477532624715798) (lf 57731273498665) (lf 57731273498665)) (lf 3293529))) (node (node (node (lf 1253509) (lf 11543814188) (lf 1253509) (lf 1253509)) (node (lf 12550791339) (lf 1135009369001164858) (lf 12550791339) (lf 12550791339)) (node (lf 1679437) (lf 1044959920871243838) (lf 1679437) (lf 1679437)) (node (lf 958515) (lf 990879885126402080) (lf 958515) (lf 958515))) (node (node (lf 792721505079378060) (lf 1117019159478976517) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 97318457409680) (lf 1008918474234003532) (lf 97318457409680) (lf 97318457409680)) (node (lf 12618104419007622332438) (lf 6789194529629104635916) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8389599329)) (node (node (lf 12550627467) (lf 1117015860944044060) (lf 12550627467) (lf 12550627467)) (node (lf 11511025036863824265240) (lf 1022407284762116108) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1843297) (lf 8559982885914686996500) (lf 1843297) (lf 1843297)) (lf 3309873)) (node (node (lf 1351717) (lf 9150404814656219037748) (lf 1351717) (lf 1351717)) (node (lf 140200551833775) (lf 1022435873004388378) (lf 140200551833775) (lf 140200551833775)) (node (lf 136904835899561) (lf 6493974574551758274586) (lf 136904835899561) (lf 136904835899561)) (lf 3424615)))) (node (node (node (node (lf 548883) (lf 3473779) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 9371981916323250487348) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15369609413) (lf 1022424878559035428) (lf 15369609413) (lf 15369609413)) (node (lf 1859787) (lf 7969786158045244817434) (lf 1859787) (lf 1859787))) (node (node (lf 11476885643) (lf 13825515598) (lf 11476885643) (lf 11476885643)) (node (lf 95119232770189) (lf 125358687682646) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523106831) (lf 7010402336126691033100) (lf 44535523106831) (lf 44535523106831)) (node (lf 8121147447) (lf 8117414160427787976742) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182836931263069331460) (lf 1035926877187244060) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1482805) (lf 8412724217184495861838) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 8560280119092047478796) (lf 1794139) (lf 1794139)) (lf 3244303)) (node (node (lf 51129237020685) (lf 119858310889516) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178115550791936065562) (lf 1022424877082640398) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1876195) (lf 6936768486617095995412) (lf 1876195) (lf 1876195)) (lf 3227973))) (node (node (node (lf 106501) (lf 3473791) (lf 106501) (lf 106501)) (node (lf 7046766631) (lf 8265069186607118663734) (lf 7046766631) (lf 7046766631)) (node (lf 5436416071) (lf 1022418282294476848) (lf 5436416071) (lf 5436416071)) (node (lf 7584211047) (lf 6493992592248802672672) (lf 7584211047) (lf 7584211047))) (node (node (lf 918828891648401540) (lf 1089648) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 25841409253391) (lf 138553498501216) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 5903633720499123699724) (lf 1728595) (lf 1728595)) (node (lf 136904768684216) (lf 8560145030894435418160) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 7896026202252887867526) (lf 15301640220) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101716973625493) (lf 1008926170815397978) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332555702301) (lf 720654011073822734) (lf 53332555702301) (lf 53332555702301)) (lf 3490077)) (node (node (lf 10403111055) (lf 100067235512366) (lf 10403111055) (lf 10403111055)) (node (lf 68723570860077) (lf 124804502519828) (lf 68723570860077) (lf 68723570860077)) (node (lf 108203214782563847118798886) (lf 882786896194338836) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178833))) (node (node (node (lf 1630343) (lf 113258757996572) (lf 1630343) (lf 1630343)) (node (lf 15637881001) (lf 139650460008506) (lf 15637881001) (lf 15637881001)) (node (lf 5302231115) (lf 1022421581634715708) (lf 5302231115) (lf 5302231115)) (node (lf 7584210993) (lf 846764696245076000) (lf 7584210993) (lf 7584210993))) (node (node (lf 2214731789) (lf 117656804786262) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715618958) (lf 139654889193596) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832672917) (lf 6936696424625011425292) (lf 14832672917) (lf 14832672917)) (node (lf 139104999932092) (lf 1044942872669454404) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 10805780629) (lf 1035941170838618140) (lf 10805780629) (lf 10805780629)) (node (lf 101717107957911) (lf 1144039658134306916) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843407) (lf 6124994653782087483412) (lf 1843407) (lf 1843407)) (lf 3375405)) (node (node (lf 1297089471455658008) (lf 8265060175009817395246) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 1564735) (lf 1022438071759241238) (lf 1564735) (lf 1564735)) (node (lf 66527500754985) (lf 6493992586751244533782) (lf 66527500754985) (lf 66527500754985)) (lf 3440987))) (node (node (node (lf 1384593) (lf 11678048302) (lf 1384593) (lf 1384593)) (node (lf 1417261) (lf 123158993305676) (lf 1417261) (lf 1417261)) (node (lf 51132727140365) (lf 1022438074846249028) (lf 51132727140365) (lf 51132727140365)) (node (lf 811091) (lf 6494001601647080685604) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 1135043454599921784) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 1026932872743518284) (lf 3691421747) (lf 3691421747)) (node (lf 14430134423) (lf 792710505600253964) (lf 14430134423) (lf 14430134423)) (lf 3260675)) (node (node (lf 18143888236557) (lf 1117018059967332380) (lf 18143888236557) (lf 18143888236557)) (node (lf 136901614297269) (lf 1022420478901846028) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510321745) (lf 7010483405318030360596) (lf 6510321745) (lf 6510321745)) (lf 3473719)) (node (node (lf 88253503491431971867082756) (lf 113261777895476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294659) (lf 1022408385615937568) (lf 4765294659) (lf 4765294659)) (node (lf 9150634525732254580904) (lf 7231844337501482516506) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3211625)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 127005338427555) (lf 8264979114614571089974) (lf 127005338427555) (lf 127005338427555)) (node (lf 98530627489893313900199942) (lf 1022438072698765348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1126030763894587562) (lf 846761397710192666) (lf 1126030763894587562) (lf 1126030763894587562))) (node (node (lf 42334217805837) (lf 15033171973) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511117) (lf 139652339056726) (lf 103915728511117) (lf 103915728511117)) (node (lf 12322920480632667160590) (lf 6051198665889813790732) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7986798679) (lf 990883183661285414) (lf 7986798679) (lf 7986798679))) (node (node (lf 810731505810817156) (lf 963870381587218460) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538661720085) (lf 9371954909019137376334) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584816600607743361050) (lf 6493920524759159963662) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3195157)) (node (node (lf 85837127663781805736280076) (lf 11543642156) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916399648939) (lf 1022438071222370318) (lf 103916399648939) (lf 103916399648939)) (node (lf 57731139018789) (lf 792714903646765076) (lf 57731139018789) (lf 57731139018789)) (lf 3162439))) (node (node (node (lf 1155205) (lf 125353386082309) (lf 1155205) (lf 1155205)) (node (lf 3825606697) (lf 9150611981338590085174) (lf 3825606697) (lf 3825606697)) (node (lf 5973286981) (lf 1022425978875985968) (lf 5973286981) (lf 5973286981)) (node (lf 8523735143) (lf 6789149504627947126816) (lf 8523735143) (lf 8523735143))) (node (node (lf 81605370723237347941498886) (lf 16912449541) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91277957943849737030778894) (lf 136354743648356) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728707) (lf 7305586270103599759372) (lf 1728707) (lf 1728707)) (node (lf 1007707) (lf 855785089639366712) (lf 1007707) (lf 1007707))) (node (node (lf 3825410071) (lf 16912449564) (lf 3825410071) (lf 3825410071)) (node (lf 828761849185206420) (lf 1026943867859796064) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16980353243) (lf 8117315068041846112270) (lf 16980353243) (lf 16980353243)) (lf 3244321)) (node (node (lf 1269903) (lf 8264979110216524578862) (lf 1269903) (lf 1269903)) (node (lf 68723570810909) (lf 1022401787874983958) (lf 68723570810909) (lf 68723570810909)) (node (lf 1071984270166999238) (lf 990873288056635412) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3342673))) (node (node (node (lf 598041) (lf 125353386082332) (lf 598041) (lf 598041)) (node (lf 3154468899) (lf 8265069188806141919290) (lf 3154468899) (lf 3154468899)) (node (lf 6107521035) (lf 138001326407740) (lf 6107521035) (lf 6107521035)) (node (lf 7584194609) (lf 7969849211738563002400) (lf 7584194609) (lf 7584194609))) (node (node (lf 5436088337) (lf 123152819290117) (lf 5436088337) (lf 5436088337)) (node (lf 11215841098488869093392) (lf 9150512914241415659596) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 120960373522580) (lf 720652911562194956) (lf 120960373522580) (lf 120960373522580)) (node (lf 140204511707326) (lf 1044956066809086032) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 14563942553) (lf 1008923970718318620) (lf 14563942553) (lf 14563942553)) (node (lf 855785096552530086) (lf 1135043453861691504) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 17114554575) (lf 5903651739295679725588) (lf 17114554575) (lf 17114554575)) (lf 3522861)) (node (node (lf 123156108083344) (lf 8265123225404600696878) (lf 123156108083344) (lf 123156108083344)) (node (lf 69823216672815) (lf 1022408385213284378) (lf 69823216672815) (lf 69823216672815)) (node (lf 66527500738601) (lf 792716003158392854) (lf 66527500738601) (lf 66527500738601)) (lf 3318163))) (node (node (node (lf 1646761) (lf 12080701492) (lf 1646761) (lf 1646761)) (node (lf 26941055082509) (lf 138552156323916) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 1022438074980466758) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056419) (lf 8560081973902582349860) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 918828887084204060) (lf 14161191059) (lf 14161191059)) (node (lf 3959840803) (lf 1135019264605814860) (lf 3959840803) (lf 3959840803)) (node (lf 66526963769431) (lf 846753701128798220) (lf 66526963769431) (lf 66526963769431)) (lf 3383707)) (node (node (lf 33537051025429) (lf 138546787516444) (lf 33537051025429) (lf 33537051025429)) (node (lf 136901614280857) (lf 1022435872064864268) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332287299617) (lf 7969714097152671875092) (lf 53332287299617) (lf 53332287299617)) (lf 3227961)) (node (node (lf 125905692565667) (lf 126455917625396) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713411) (lf 1022421579755667488) (lf 13624713411) (lf 13624713411)) (node (lf 1007725) (lf 8117288053041151606810) (lf 1007725) (lf 1007725)) (lf 3441003)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 117659958689846) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023044291) (lf 1022420480646676518) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584194605) (lf 7969849208440028119066) (lf 7584194605) (lf 7584194605))) (node (node (lf 95117487743115) (lf 15301640197) (lf 95117487743115) (lf 95117487743115)) (node (lf 846773498580123788) (lf 14630649946) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 62127843434573) (lf 6936642381429482881036) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121032793) (lf 828759093828583472) (lf 8121032793) (lf 8121032793))) (node (node (lf 10256777027746147745798) (lf 100063074762780) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916265447603) (lf 9298140915524447191126) (lf 103916265447603) (lf 103916265447603)) (node (lf 1810525) (lf 6124994650483552600078) (lf 1810525) (lf 1810525)) (lf 3162391)) (node (node (lf 12819112091) (lf 8043699245025388494892) (lf 12819112091) (lf 12819112091)) (node (lf 9224227824150619963546) (lf 1022405086275698708) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 128108474179749) (lf 828743700665794580) (lf 128108474179749) (lf 128108474179749)) (lf 3440973))) (node (node (node (lf 1105927) (lf 95666571690012) (lf 1105927) (lf 1105927)) (node (lf 11879653543) (lf 117660227125306) (lf 11879653543) (lf 11879653543)) (node (lf 7047159881) (lf 1044959919931719728) (lf 7047159881) (lf 7047159881)) (node (lf 8523735087) (lf 6936768493214165762080) (lf 8523735087) (lf 8523735087))) (node (node (lf 113811198697611) (lf 17046741118) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015240155279) (lf 136354877866086) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832836819) (lf 6936669403027247153164) (lf 14832836819) (lf 14832836819)) (node (lf 2056411) (lf 1044936275599687736) (lf 2056411) (lf 2056411))) (node (node (lf 5972893717) (lf 1008918473160097820) (lf 5972893717) (lf 5972893717)) (node (lf 34638441930791) (lf 9371981940512506298464) (lf 34638441930791) (lf 34638441930791)) (node (lf 16980353229) (lf 8560081961807954444302) (lf 16980353229) (lf 16980353229)) (lf 3178789)) (node (node (lf 1564823) (lf 119858445107246) (lf 1564823) (lf 1564823)) (node (lf 139100906021037) (lf 1022413882503069718) (lf 139100906021037) (lf 139100906021037)) (node (lf 1908841) (lf 6493947550754970746902) (lf 1908841) (lf 1908841)) (lf 3178841))) (node (node (node (lf 1253511) (lf 136347495137287) (lf 1253511) (lf 1253511)) (node (lf 11611234467) (lf 9298140900131284402234) (lf 11611234467) (lf 11611234467)) (node (lf 13758980235) (lf 1044959920737026108) (lf 13758980235) (lf 13758980235)) (node (lf 7583965233) (lf 7969876233336327274528) (lf 7583965233) (lf 7583965233))) (node (node (lf 11879456911) (lf 125353386180708) (lf 11879456911) (lf 11879456911)) (node (lf 97318524526761) (lf 981896876469731404) (lf 97318524526761) (lf 97318524526761)) (node (lf 48934106488855) (lf 738667310071709708) (lf 48934106488855) (lf 48934106488855)) (lf 8523817073)) (node (node (lf 50031738724379) (lf 1135026961187029020) (lf 50031738724379) (lf 50031738724379)) (node (lf 855784546461073558) (lf 1022398488668962828) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1761487) (lf 7010456383720266088468) (lf 1761487) (lf 1761487)) (lf 3178801)) (node (node (lf 11476967587) (lf 9371954891426951331886) (lf 11476967587) (lf 11476967587)) (node (lf 12819325103) (lf 1130506870898262042) (lf 12819325103) (lf 12819325103)) (node (lf 108807751488355205353373736) (lf 8117423158830949711894) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3424613))) (node (node (node (lf 1812045835) (lf 12214919222) (lf 1812045835) (lf 1812045835)) (node (lf 90671650296583557193433100) (lf 123159127523406) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121509793849485) (lf 127558583386192) (lf 121509793849485) (lf 121509793849485)) (node (lf 1728691) (lf 6789194543922755797030) (lf 1728691) (lf 1728691))) (node (node (lf 12013756563) (lf 927837185984806940) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 8412679181188222074958) (lf 12148170915) (lf 12148170915)) (node (lf 15101272279) (lf 7969849200743446724620) (lf 15101272279) (lf 15101272279)) (lf 3260681)) (node (node (lf 51131384569883) (lf 9297969755648862617644) (lf 51131384569883) (lf 51131384569883)) (node (lf 9150418326558640242840) (lf 1022399588314824718) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 15101305049) (lf 7231862348601457147924) (lf 15101305049) (lf 15101305049)) (lf 3391803)) (node (node (lf 8412490009117514285188) (lf 139650057355316) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 1022435873407041568) (lf 1613893) (lf 1613893)) (node (lf 909355) (lf 7010510430214329516058) (lf 909355) (lf 909355)) (lf 3375473))))))
set_option maxRecDepth 524288 in
private def p28004 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a6632d865f1d3136f656389c905aa266a657ccaf1a9a05d46de4ec58d02040c80444bd8c2209b41358681097712ec25e802c9c9f3b1472785751ca13b162bd85791d894026308860f01263d92803c357037e0d6a740ce811d360d0c6e950058052008423250038c6e16ba800c62503da0a027b6c30307b63db27ffc5950c22080414e4ff7889e127424a4ee98a161ab2730c3731fed168677485a09cb314043564dad9cc2165c7194d019a0236b40c08e589ffb055c0eb4ffb82da060466345038a0613ca7fcc6a90d5605641bc44c5898a1a027fbc37100f135be5608415152934466ba8d11091e35ca668ccd11ade063c72c4ff58342161a7f9c04b009a0d7a7f8c5090d5104961b9812506b13fbe2c6863b0d3208342d74f3f827a3cfa3b4c039007a3fba18dc58b0fba1da42cd831b0b7e0d843554753900e1d4a7f7c50709b13fb60ba8bd29fd7379c6b4817519953b7e12c8ede9bfb37f46c3816d1c6d3fa625885128f5b201c3d64fe79fca333c0ba8dea9fcb05b40c08cbe9fc70c343404fe18d7209641e883888ea31f7c40a87509fbf1d6c3c14fdd807200ec7edc2fb06de0cda7ecc1ed18153f5e1148c2c9f7f3efc02d4fd580ca01a417147e78fce20543d547e1900e1f827e9c50709a91c2e02088170e1602d23dac1d30f6a1ff439c46fd90261bf402d4fd18f6e07343c4873a895712ac7cacf9500b53e7e02d8f9f03dd3f3e3ef881510410aee15d821e9f9b1efc38fc8170e3d3f2e1ff84d49017207c40586749f93123c26f88cc9f8f3f1c4c183ab12f93f1e1d783b513d13eb60e68fad0e453f1615489ae8e2f206438b47c38f86204c7e1c73703a53f0621b84fc9f7f3e9c37d4fbd8e6e07527ddc0eb023d3cce5968b05082a2c72382cf330e091db640a876c9f731b041e44fb78d16203640a880d0ce93ed640987c29f671ccc7d8c8170e153ebe0e687c31f5b204c39b4fab949a0f4c5154fa98fd21e0a3ddc69709c61eec2d64fa790321c127d2c1c109353e8e0ab80e500f13e8602d81f11f3f1d0437d4f9d89fa1bfe02d86ff0f893e6e02d84ad1f2b3e5437e4f998876050c2bb84fd095a3e5e3e18f9590261eca7c9c04905a13e460ac80788fa71a4c25885130fa61f6c3c28831071a17fc3694f518c7e1a4c7a84f8f871a3e2c28c4f8d86160c2422d43e18d7a192c1f04f8b8f0e1e2c3ea4f898d7a190c36b4f4d8d7e3d327a5c6bb1e951ee640a87b88feb18cc24f86070fea124a778c6b902be14a47784f878f161e1a7c2c76f0fd3201c3f44f839df2206a7c0c07705d51e9e41487a69eb316347ac4f7f8c1e19ec28e4f7d882a16b277ac52f0c56025c77a4535889201e222ec45d096a14d428e4f7b89621442394c8170e513de639c8f778dfe016a7bac7370eef204c3bb47f58fea207c3d447c78f8e1dee3eb877a903b12c427247f98ff2181a378c6f110391d76181875c9ee7099c30b4f71881e120a7b7c67f09a51f2e41487ca9ea71b041818f5285cf12dc25c802c85cb0b9c03782e49edb04b41af4f6b88c6118401645b18b1a16c21f0c3e10dad0f9e1f386d68b47090c11e85a28fe716442ca821e8def1bdc3f986069ed31e8c3ed87548de71bcc3e94f67903e1f3222dc45f08b600b277bcef70f9920b67ad882c9ecb164c2ca802c8f43201c3d04f638c3e127c227809708ed3d862c785a29ebf030413383df05993d7613382cc8ebb04b41ac46f58dea1d723acc7591eb720543f3437d86fa181a7acc4150b611eee3f488070f753d5e07182e89eab181c3e888070ff13d4e1ed839a9ea31adc12c83d502be3bce77986d29e9f096417a83909e9b14dc3654f4b8a761b2a7a4c51108ee3d1e3e588290f393d160ac83829e871f2c414881a8eb7201c3ad4f41843a191c1104f3f86d6016c3bc86ff8ffa1bfa79ec3f508453cee01d823d03ba080279cc35306f13cde07281d6814f00dc14b80a69e6b1c5c799c8190e6903de06781ca81eb03dc07a86809e630bf41cd4f2f85f60d62796c03905f60c1c08b4f2b8072054403c4f198b66111478c45b58b2216d430b4f2983ba07fa793c04f07f211642104f258b1e164c2084e63847e08f414d4e5b9cb610bc2168e5c9cb7398c21a8e5a9e472fec2178bfc9e431b0413086169c5b08ac1188e2c9e33013478c4f1f809a090403c4f1d81e6045a78dc0f302a2045a78cc2210056109278bc04f088a01e278ac65b0cbe39a2789c29705d53c462c886bd0d013c3e14c8f069e1b0ce41bc4f0b86560de2784c29b1e0f00dc053474190321d02782c23d1e0933960708ce49e0b01340ee82209e070aec780c04d047e088a3cbc8170f2d1df6359877d0f0a1bdc379881b0fa6144c28a86650bf21b22396c6b908a2057c39686f70efa1f2c778c38f0ce6145a396c72d0f3a3bc40cb4eff84c20a8414d83a1010a038c05446cd8d761b3277ec5f50bf619d41c4880d102a1e0277dc16502d200b277cc8290ef93bde378882a9deb127422784769dc318ac7704ef39dc60e32778c57b08ed3bbe17e83389ddb163c2d04eeb8e46204c38746cf8d761b3a774c4470d513b9e0fd8ee58b1e103c2d34ee390561dfe40f877e9dc3025c1424edf85e20e221bec81f0fe90dee1be807306f53b7617a838e9db71644323821b0b793b662278415092517ae036807305d517a62f480770bd5) (q (ReplayFast.packedGroup 6 0xe02779c4411de542e60ec81ee852b0a540ff50b7875a243285ad0b5074e0ea447a50b593060ecc49050b3857e037c17150b1876e23d2857c6dd158d42b636082fd0742184434050858d824212855c261073d0f6618183d8a153038405750a78212429638b8720a147191430b50a18c7e1b4a84fc30306b1205624e8ef5102a1e9c3ce509d846a3dda845c30307ba422c846509b873e183436b509981321c26384871aa12f01b417443d987b2099c1d1509588a211e2849ca0b166e07b44d35091877e1b32847c21b06bd41fe1b7907ea11b0f7436b508b8c1a0e8a844c3bd13f1421e1de86cca10b0c0c340459b83da1a2c2cd50838c0a0e42336c66d0da542061d58808a0ff0bec19a43e78c960f9a83ec305043d41ee2fd838ea0f30dbc356507784ba0b3283ac25d0c2d41ce2598680a0e3141c354506f846e0db225ec2fd097a3cc2836c4530c82125a835c6e7158941a63b1877706d941561d8815f20a9419e3008510a0bf1a24314905ea0cb020c01647d382be1f4a812c68920493d0e3138f42a0c707ec7b050618d3208347f78f859f0a0d1a82fc3b50d912d662c6869910192d065a086e70db22d125a0cb590dba2d0277ec6411df94176381881a9ef33de40e5505b8dfa1c3a82ccf8b0a29415e17a838aa0ab1df41c5505381c21212828c2410445413e0388410a09b07ec2d3504b85e20e3a824c2550719411e130839aa08b0bf4340504384c23cc2820c26b04da0b9a81fc0871e0d40f62f08f8ea0771aa42db84f50826138a81bc0230619168e2f085a28b771bcc28945a38b6e16ec32385a3206e087281cc1e103f940de0ee8f60a06b0fd4210453d8a7a1b2a819c6430886112c2db50318c8616f42db82430be540be121821ca05b0e94366502b82a20de2814c1e30439409e07a8323022d40961db86c88f1310043c4805aa047110c22286a88bcb14e424145a18bca1682810c26705a1407e22586aca03b1424356501b82b2143280cc24f0bd9405e1258378a02b0b3416782650441404e27190118f721f3a801c7670df53ffe0a881169ff7099c1cd4fe99e8614527f2c0f5022d3eee37d876705b53d0e7a186c89f331c7c37747fd8a4211443fe4f8f881e3bb27bec49d10293dee3d687d09e9f14fc3654f4989d2143279cc4b10a4e11442884f13849a17b2785c4530a210b7637d876705b93bfe31086c88f571eac3dc84e29dfb094c3ef4ef387ea109218dc68b06351cb6294872c8957011c2554ef18d723e3a3fac44f0fe93b7e35b8f489dbb1b0477f4ed98b1e3ffa3ddc58d0f7520a62288ef08fa71ae43e945f78bee3bf22d0c58f0b41206606b8f98902f1a5c7be48158c723b62409c58d20050f9e35e83e6902306147fd480f83063f92404c6b91dbd201e0218fba8577013415d48058d6a3fa23fec6b71ef51fee0a58f388ff30f447a747f7848e3c2a3f8c0e31e250e3635c838c8b33162c2cc4109806204222d6c58d0b5907c601981f083e700cc0f941ef806607ba200c0350801100e01a8402813b00bc04e4099805e026204dc02f013504860218120823f010c08f41238086048a08ec04302390436018810c8167010405940b7808202da05ac041016902e602080b884230114108420f808a083a087c031021d101601a840484270114109410b8062042a3edc6b91db910660238418882f011c20b441b808e106a2d7c58d0b5d1c0e414870280231ff400847918ffa1e423a6c7fd0e991d0e3fe87428e131ff438447998ffa1fc23b2c7fd0ec91c463fe87108f1f1ff43cc46ed90261bb23c5c8130f1d1d2e409874a8e47204c391471990261c620edc78b03b51dc63c587708eaf1e2c3ab47318f161cc23dec7db0f791e8e3ed87a28e5f1f6c39747df900e1fe23ebc80710091dae40a876a8f2b20543ef47898f121e523e4c7890f911ede3c487b68f371e243cd47678fae1d9a3a2c7d70e891e3640c878c8e8f205c3a34675902219d239ec80f0ce91c0e40486748c0f1fec30347018fee181a0edc73d03b5016e381805a8df71c0402d46f98df6016a377c6f900b5004637780108ddb1bb4008481f87aa18fc35a815f04b23bca3c3c7870f1620cc36947cd9056207c3e6851887131ae41c443918d720e421c5c6b907150e3e35c838e8d931acc36446d38d6a1b4a28ac6b70a29146635b85188a231adc28845138d6e144a28bc6b70a2d166e2c5859a8b3b162c2ce4f41809a3d02053c0e3014d168e2c785a29e7b013c79e4f5f8c9a3d7a798c6c11e613ca611e8f289e3700e478d4f1984863c6278ec0391e39403e0428f0e843b013410e421f809a087a110c04d044108960268224884b013c2124429809e10a2211c04f084510860278420884f013c21346d78d7a1b5a111c04d044507fe01d81fe87471b041d1451d8d7e1472056c037015902a601b80a883cb16540f243fd8b260ff208bc039022d030e02480c28b7b16442de412f809604ba055c037015502be01b80ae8b7716442dd45b98b2216e22dbc5910b6d07f601d81fc840b00ec102420180760802101c03b0405104601e841087371b041cd439d8d820e721cfc6c1073d0e8636083a08b4b163c2d245a78b1e169a365c6bb0d95117635f845c9eff1afc7bf47f3809a1fca792c03d1e4912ae06c84aaa01b1ecc25644ab885e12aa805c9c5041a2af2046c08d0c2d) (ReplayFast.packedGroup 6 0x2ff45fc85ed22ff300c2cb865915692cb60388f2504162cb48c44f259e9e3c92596c20b0d960f042c7859500de08048c2807123021824307857b0af231ec27484cb175e462c0b68be522fe06dc24d8b2ca317163c486892f062a165c62386a718fd46262bd8c6aa30f15ec63f51858af6304a8c1cbfd0aea2ffa274c5910b2613a421242d985560b627d2c9751f4920fe2bc857b18f520f641e883f00f1460649a820b077e163c2c885e9157e2adc5258ac50b821b8c566917f17d6156c0af8aa0a2ff18248bec1b90dad45ee1a18bb8a2df00e48b751798cfa16442ca835906b60f9410f517798322ed418a8c4c92eb019403381d692e7163c2c8896f92de25d42e08972a2e3163c2c8806300c217b24ebcc85180605cc0c2880317d62ed402f8f1c84172ab410589d6964b2c945bc818117652c960c2818916bd2c5e308829d1db201bc039824903ae300a44dc9630b8225920f4c1e902aa01940eb4803990a05cc8b8420b90060a5c58b820b07821824308858f0b22226c355901d0bda090c1649178913727d414b8299113209bc0f485911552163c553889b112e2aac2e0858f0b22204c353901908562c945f88c07187230ec06b81eb02863f0e37e8fc2964b197c5fe8c1318ca31ec06a83d503d6050c80182d6902731fc32f8c3e90072c5c44c86cb0782163c2c88b2500e201d403b901d20463e9476c837905d224b45538aa91556170440186a918062dec26581811769200e2c78aa70b222aa42e086190c6e1a4416986090c1e1844224848514de45dc168849b040e29fc409849f1eb6200c33051778cfa0af48bac1bd06bd2c9658b820b07822c948bb889d22e945de44c858f0b2201bc76c8f13154e2aa455589c10b820f546335175964a082c58b88990c2219f42c8859522ee2ccc8bc821f22e945e63558b17041619f4121917586ae45d2599c15900f2092c5995177913216442ca86a90d5a093c730821f22eb164455489c114460f541068c209f4b07a4799cffd0d592c9658b83c10cfa163c2c88f3305be3c4c7fc8ff311322c92799c6090c22163c14e8f3b05912c962c7859105c2398478986aa962f2c5c59286090c1e16442c981c10abe109424d4b3f8c1e1212599c24705392c5e2c88b250b26108c36586d10cf606fc59984f3162d2cce36886cb165b140458b4b259fe20f0403b901d0ff6408c36586090c1e19ec35384f31f4a1b4458bc5370ac905a60b481651ec90bce123820084af2fcc5f68315173d082e1df8a4283d345a488341db84ae082c0f482f303b5275e1df8a43125a45d40af86090b2216542c986cb162e2c9436b83e907d6156c2b18561146208944eb8b2d085208346124b258a6e2cca58bc5911e662cfc59985550ab22c9420a8b169e6716442ad85630ac23cca8bacaad078218242c785910b2a164c55886d7037e0fa41f581b90ac615845db822508522f5c5f1917517b645dc0ac807500e617b435451778b220de48b9824b17d62f642d5865b167545d61a18a22a2e7093c1bc517197d632140c28189176a2dec8b7c0f322db02147b2516b8b1e164403a80730bd945a603780e501c23b628b3c7d51f0e0e2a8b2c4530a29458e37f84f8a2c33bb479d515f864639628aec2410441456e2d986a8a2b307740fe515781c63c1a8aac30904d60e6a817c5bd205e16da8a9c5a704923bb24e6c4a5094627328a8c0e30909453e0728ffca29b06e41d0514b89aa12042694f439ffe135279ccf390a4e3d0a8a4c58d102d451e32c8492a20344040388ffca28b1bf47de514386060e6a8a0c6f70e9d1cf63ef873ca27f1124208513d865a1ab289dc7ad092544e635e913785f61a0289ac1e70b4d44ce12a8388a263077410e44d986621362897c36f1e5d12f636084bc8ee33fbc10687ed0ee20d22814c5e3205216f2896c2b3041d44ae18a81eea14710942108f27214544a609780fd81fa03ec340512788b2193483a5125a22e1bba891c0eb021944863058484a23f16f42f6511d88fe185a7e8c0d71fa2129a88dc2ff060a0de23c9c10906ce1dec38e47458e8a1e4a88cc0d71f79445e38f811ca22b033c017804301d61be438b8faf8302042a3b3c0ed02da042a02cc05900aa014c7d784f88df70fbc20042d98df61d9c16c51138be24446039850ca21f12fc340510d8d520e02885c06d0a19425e0399096a2130474006820ea1c7020487190c4a20f05540eb510584960ba2881c60b090d44060ab850c965317045944fa18066172c2e08fa0a1ff1a9c2f8470b81021c2a87ec0e505d201cc0eb50fb81c23ff287cc4330df943de03b82e8a1eb0bec1ab50f38c8e086c2dc50f189821a0207fc0ff010a0e640b550ef81fe1a02876c0eb021543ae0f08200a1d30ca408b50e78212002404c434f869e1a02872c0ed02ea042a871d0db0139438604280a8a1bf1d1438e42118686076410850dd80fa02d404d90db9f4e1c3286cc6d90dc22aba852c109214a047a86bc6e7159d43565428a7f0dc22a22869c67d06b543461228200a19f3dac85150cd848e07fa3cdc5270a5624fa29ac03d0a69003e7bb805b0e4a1e6c090800f082d432e06083ec9f9f3f3c2cc50c98196032472150c782a20cb41c150c5810202d2696c0d7019a34b2861c031006a00cc6bf50c1887631fa85fc151067142f663a8c290b56320a85dc3530296))) (q (q (ReplayFast.packedGroup 6 0x48d632c84aca46712040544a319462072a918c0e11e0d48be03f809a9f5b04d47d6811e896b12d428e522d823a0dac393c77b0e4d48ae2218420a4531c5c913c73503a947fe07591fea44b020c06d80a886970d2c340522384923c5a910c0851e1143e602390f8803b005400e8078a43f0784186521d8026006c03c50e79f4e439a90dc06d00de0d2c90cc31f06f13de60218f78a42f0fdc208521590161f942d85213808e0fbc3c4432186420802908c24f0bdd483e1968ffe8ecf04ec3b3520d865a3c6a043c0870112185a905c03103aa1cd439b87170dfa001c08547c789fa1f1c1b65159847a4562904c48f0169475e01891d6a40f036c7835205806e038403c520387d20fac10e509d89be047a143c0ed062a042213fc27f0bf60a1a3c7c0330272010c21f909c882f12cc28084d4800b1e3c7bb8005082d480606a8fc2a3ff06148fec1cd1e6a042a8fdc2bd043e008c0614c93810202ca407c80f192605c464f41c983921b328ead1d5030e05c45b151f985360a8407180a8a3ef137c5e84e639cc60aec1ac8220a3eb137c546496181163d9244dc89b12c147ce5f3857717c945b68df916ca3cb18448f251f186de0bca8f7c04b009a434a8f6ca4323d70f4c51151e9a39630246208317174d479e0648b92a3cb0a84868829e940f16ac50351e3826603ac08e51e18cfa06a40d1835ea3bf172455951dd8b822bd28e4d1c518e210d463f4fd7a3923f5c60c51db862e42e28ecc14302762ec28ebcf770e36042a8eacbdd02de2dba8e9c0cf23a301fc04c50d18b1e16548684b2b81b2032c5c94b298a7e1042593c58f0b222cac5948b26a39f057c52551cd83560b428e5d1cb17520c445d051cb86260c5460550bf86f642fc1c051c9846a08bc60251c7806a00cc60751c5887a10e46354f9f83b23e7a8e1d1c3030605c45ce51c3975205b45ee4967819e035c5ba496392c6259a873c71721cd25064a185c3128147060188035175546ce8d98b6f03022ea28d9c183236546fe00d805d015146f64b98beaa3770cbc17951b998fe15dc64151b7808a01045c351b58106030a8d9c18716bd0b6632e82d8a36346c461f822b185946c611c822f183513a622184e8a35f2fe40b68be0a35b2ff40b68be4a3571f7c3c1838ea35301bc0368382a34f0aac5cc51a580ea01dc1c151a398fa468632e8c3c92e7163c4b9519d826a04ec5e689ed1761466e08f8fcd09f146662c086ca965b170455f497392e62cb42e8892e92d717242e8896aa2ef1f1427e51699e3a017c8b749ed828e27b258bcfb101651c1638281cc9463445c39949ed81e2045a0f4c65f180d07267a583c10b1e16440e4869d13da46640f4919b22d22fcc6018a310bde112c3518bfe946346648cd83c1039227b40f4916918062fcc1df867d00c201a40378073048609345f78b1722ee45bc08b8bd3004203c40548bb906b611741a18a31142e057c48d5177a3320f040e489ed03d2466c8b48c03232a095c4fa51698d3a163c2c8859512ea45a40eb807500e6053c10085ef22ee27d28cdc9ed03922cd62c78591233907a68cc89ed03921a741e0858f0b2207a48d08c03166a46641e081e903921a748d08c0313da466a8d0c58f0b22093c2f780750705466e2c7919a85e7163c2ca82f292c7163c2c889630b8625828cfcc4b0d4a32028ced19b166b2cd42e88b3aa337170c2e48b36a33346644f681c90782163c2c8892d113222745538aa90b86200c8cd8b7b052e204c555519b830205bc5da8beb09963c6c7d2519983921a748cbc5910b1e17a28c9c021015146465ed8bd5062a2e728c5c59717f1460e09a811ea303011c0218bc8a2ff008408b4fa5a2fe1a7c3508c4893db072434e83c10b1e16444f681e912ea45a47fe81d700ea01cc2f78fa522ff31343518c829f4b16447d286eb15793e962c785c30b922ad24f6c1c90d3a163c2c885e913da300c3758fa493db1a742c8858f0bd2461c4f6858f0b223e9655e85c315692cb62c7859112e2170c4b649ed8b1e16442e485d11565082e10585770ae23202105cc7d0ada31ea0e4c3c1041646045968fa5039227b42258e61907e460a4f6c3c123021b2c5968fa5077e27b401b8039109214dc8c849ed8d963c941e081c9232a46045968fa50416398435684cb13da243412b89331d3246147a78925094a462c5d749ed8d960f048c0820b165a3e940e48f251cc21ab4265919522fe27b48cb919304ad465e43b8ee900f127b610586cb165a0f048c08fa503923c9473086ad099645fc8ca8611049a0a748cb816d232627e47a789ed015212940428be4a32f095c5f88bfd0cbe27e28cac58f0b2a092410051938b1e16442f68249230a0c542bd8c46a31b092414e517fa31a2e7a74cd18917f1398633d86a71cc2007402f811709a9398612786a70cf63cac26a48a38af22ec20e4c3c123022cb47d2820b0b1e164413786ab1cc201dc11382410496091c792917f230a46248c3859711462ad4559892f038e07247d081d91d32306a730c3c123022cb47d28e61041546464428015002605ac44a815f17a62e740c08b62a31f12c42894e619ff2163c2ca82010d521424730518d8af62eba730c6ab0b1e3c948bf91852312461c2cb88a5114239828bfc58f17da2ff48bf8bf8965b0f042c785910b2a01c4037806522d208047928b2d17da) (ReplayFast.packedGroup 6 0x1b641c583a507a61a3c2a3905920af415c988caa302be24da82cc6d91f0e20cc9858a8687171b841d283d305ea3d347a58a991e9e29bc36584510a3e24b40af905907154c3e0af929b8a524a6a2a4c54915294c362ff86d2a61718f436949d58c7e27521bfc06f00da0dfa4eac63d13a94c260a3812ea60f0ecc12982d525514c1612c8b46a4af19349704f839df220225a3c3891f061b225a0cb4124ae2d1a981c6310c7a2c42980c04b0092070a833c20d0f021db41a341d19042206c40687cb20cd073e0e7805103a11e1e3c383909f531fe47d48feea5ff0b1c121901496831a743728b40a5fb155454c427d8ab62a62139c27304fa1f7a25ec3bd09794aae92f816aa0030eb412a861f25551d4630c82d50b361d4480052fb87861b3297cc6df1561205e2c6881714fd4bde30a82cca59f114c96752f58c1a0a7a979c259071d4bc630c87dea3f708fc8fd52798b1a49e2501d2f114054afe18292bea5e3282c24f8a04864b0c9434052ef807600e419c52ed841a16c2975c23d043d3bde77b8f0aa5d33e2c28c409d80fa031c04e50f780e243da778c15f1de14b9e1f486d6a5ab4b541d152e588b21212853c0eb0266429a3acd25f0eb132ee0c68cba89cb046427252e38eae1f522dbc6430b6d4b860e490748023004408f52df807a00ec2d352dd80ba00b296dc58d0c72114c3ef52d986060f6c94081671fe6058c7b252d7810e02b296ac26107994aae955838ea5a7139c2d88119040e0d7a968c36f0d5d0e7e1d1839f05fa0f32967c6410fbd4b36026804f0b794b2e30a829ca593083c963c74d0e494b162288476a5873ecc0e6470580fe033c0b78704a14f429c08e4fe3805200ac7f1510b893e442a847c3e5211d00460088724a583163431c87de881300ac2049152a57f0c1c01652bd9ece1dfc28b860507194aee042816aa5730d4416652b781ae3eb23acc10102d516be15a87590b5d07d617f81f4a56b190c2dc52b38dfa44620fac25f03e94ac630a82a083cb099410b81e4a55f00ec01b82a2a55b116424352ab8ce21f7a954c0970c560a0a953c07300da0b8a952cd911c0e05d467552a39b4a33ec0c08e52a543092c171529f831a063c729529d84c20bf41dd83a0a0870eec8214b5788a614625a9cb57169a170c5a94b558ba22d5223ec47d0c2d4a6e2288516a533021c05451f9a3f202141505297849a0ba294ac0e3015d384630584829b37092c1c04cd19b3638440c28cd0a5234a4471f527b87be49ea949cde702f6332a948cce902de3812680c5e11ec1334670881791bcd32866808cd1030a06246504e119ab205cc6b44d9b9c8e366c0b68e10a51f090410f528d9eaa145a941cf2905920b441229282a51709341755289812202142435287853e489483b528585a24a0e06f82eaa2a7169c8a981fca5030c0c1ed83a2a4ff099c1ef83a28c0f114430387df1f0e1f44414527d810a02b293dc2671e6107d60fa81e4a4f3096431d91ab8d7246aa311c6230b1607b412983b30dee1d3c7704fc1a11a18347e050f39db643cc93bc44508413fa622885271fd1450616a825322820a0a7c2c699041a3e142e08feea2670bc41d391328bbf1a7c2ef52158b1a4852905c13b24151f1e0a287c69f4317347d052758b221a02867c591219d003e021800ea3fb04ec8fe51ff826a47fa909c42d2425001602380048f2704f43c947f58c3a1fd276fc4511dbd3eb60778faca47f04d491f50e3818e438a88ac1352229444e22591128ee31a643b850558a564152939c643205d499e09c9272a4c710fc933525d827a498a143c13d050d490e0669242a4130334904509d827242728edc22923b546760a1919ca2db00dc8b641db8b16076a8fdc0df23f53ebe09d8faea1bb031c86e512b846644aa87fc24f21fd42be37190aea16f0e9c85b479b8a461e6a858c3b52161205e31c8816a49b117c9264321848e0c8285cc2292171474e0b791d2a2930dbc87a50c98c72452214ac245052934b606690c8962f036469648078266201a15dc23f05751fe635c87f88fe3092c3f8475f81960b6c58b875ea40f020c9035131847a44c28dac0db236940d622090349e7b110479e4f2980763ca28a1c64d01820b427e0c3dd22853e46180925c8a2b057c28a479987821b323a2cf8b071d10161258f9083e310e42cb80a91e0e119c13784050e8a07c22efc4370cb215d42ef8fc10f321f12939c4df01de0482007c00f000a00043928120a4e3009c097526f808604e437e526d9dda07fa935c07700e20baa0f8c22f0b2e07640f842c584d20b1404652698c9a126a933c1450d4a13f2932c0e3249d498e18a810ea06340c42f452618c1a0a6a92fc091011e185a92ec2ff0059411636090448b5b18142ff87ad0fd2124c32c85aca4b7192c1f586d69ed70bfc1808f6aa217113c239505da04a0bbc82e42cf80e2442a163c2cf0c1a0b1a92cc5e121e5495e36f8b42a4ab07dc0f24923875e248a929cf6507ea1a04184802ca4a30ea41c5524f810a3c1a926c0a304c6024a3ddc4150b821eea925c1a10a3943b609990eca1df09bc1014101820243ba923c07d248d4926039806f03ad491e063809a8e0b1c1404d5245888601e2921c08124113de60b7802f01ae04d47bc52418d3e13f291fc16d039948f618a836ca477011c8eb5239888a109291bceed0401)) (q (ReplayFast.packedGroup 6 0x45c49c68535266217bc33d832d1fa5464e7ff853923254cae9958a2ca77f164456153bd81ca441a9ddca4f07a228b29dcc58f0b2240640389106a76f163c2c89018a76b0d6c51645ef8b22163c127835b0bde01d41c053b389960cda7f6cfed276306040b78b9ca75f093493b53818b1e16549c05179a20e075c0a4807322f14eb66098b6708da303a9d5cb7108de31aa9d4c60f0b1e164c59493a7890e10429d2cbf104ea2fd29d1c0c124d14d4e46186110cfa45bc1d09352a73b163c2c8824f27394e868a58410a73f2dbc628846d18a94e7622485eea7370604601539996ca2fc413b8beca5bb16542c9806525b94e5e0ff832b053d4e565f68bf306222fd27f6cfed173d4e4e63b857118e513b62c8859309da10929c7cc050b2e308a7ecc3b51fb14df629c8410a31719f42c8859506b20aec8694b19a3162fb2381c033046645122c4c62f0c662c6226ec0db00f10d6e9c7835b159213741b78f4b26f913761ad8ac903d207249be938f20e22b241ad81e903924df42c78abb0c324e3c2c890190d4e11142c481c9159e27fc52783ab0d6624e41e38c5918a613742a3881b154a14ac8124589917e189226ec58f15761a2c2c88ac3117e16242a58625152e293c34b84dd05e21c0a0f4c9ff05e64e242c78abb133a07b460c824f271a0bac0f48c12a3434684642538f86b62b242c78abb15624e2499892c50dd20dbc8f88acf13fe30640e4933d83da2672998cab10b1e16442f486a7271a441c730435b959219f42c78591266217a4356901f06b64e3c558933d0d964e4299ec51f156213ac99e93918dd22b3a99eca97156207244ce8f4f1e9a24e453c8aa5094a12c499e538f8b22163c9a285e8a71b163c2c8938b80e201bc2f653558b22164c9aa533195924e1435592c526614e262c7859115761704561538793960b544ce53858d564db2962c6eb25894e0e2c7859505264e0612281fea6ff182430883e522f2068c16651a3a34632129becacd0dca2b3a9bdc357034a0d6a9bccc170b2e31ba9bbc67b26eb111c2694fbf97f22dc45f080cf02763efa9b9c1c9078d4dc6356936f88963c4a8d3cfa51589258607c8960a03f163c2c885e9048639aa76ac44b0bd939ae80f85ec9423469c616475184a61d42507ca0f0af615e476a4a0f9cd615d47334a0d942228342e18a0ea6db2b3c56486e515994d2e36c934aa6d72ab486cc6e315892d063708b40a1af435c5a08aaca1af435c56586dd1599435e86c90d684db09b40b39280a6d311442298a689edb0394950475d8eba18947b65365937e0b544c752d595561b6c557439da5aa0e72977c6db115d3db625990848ebb0f6c7b6875d04821584033830326ca0e0c97783bd116a22fc36c88b8a6cf4b7c4505365807200f420b53638a021aa29b0c32d06f11f9e7be87e721914c3632192cc8fd7191c10d85b925b11ef625887e50fd63d9c3de93270ad6138a978ca2b07a22722911c03b244549160279244a58b1b8c566505985e24162824c3ad20910ad631d82b4a0f741ec8124ef78c520ee4364449788a64c9c7bd8496906712c44198ef7072220ac9864b5789622d5a833c5bf21913d6634b8f588d231a44369504b8d32419a2fcc15f209511ee2c592f088eb11ec2fc8474a4ef16442c785ee9fbf189c29392c48ccf0ebc31482550f0a2094295815f0d92199c1c745b98b7a16e41fc9276856b0f447f0820d1fbe0ad29afc24903fd09ae184826b07454d7620584d69eb318e47ac535b84860d727adc5330c4e4092380c08500590df631c84150b1a1c041be8f5b0f52451e8a390c8a6b300ec01c8336a6af17442e18abca6ab11142115353949e4d461d88938a69f1854241534d87aa0f5c5094f75828207547ba83669d1f09543ed4d439d4a350c1558e8ea5a718e420a869725a54d2e36d8ac4a6931a542a453478dd22ab25a8c5c90b822d429a2c5070d594d0e2218424a683039417547098e1243b299fc529267b18ac04b8edea67714ac9935339a2064cde2649120a213008c013816a9f3f08a47cf474b8e461d2c884533580fa02ca999c447007a012406f8404a47f0a5c9324fb3819248fc7d98c92a63f038c1755317a62e4c7c56753319e962ac2997c021265b01b408b532b841a2b0a994d09113394c9e2588f0aa64b410c0dc929ca64701d40eb532187164c8498b8acea6430e2c98fcf4b101a2ac28e9c15f0a4a459284ac52921291366772840f09b13efe7df91d2a63b3cd4087531b81d6475a98cc6bb226d4a7e0c0929ea5c31a4c98552d98d764b82312c61125b1166e312859aa1ff112c87f432183c20c82892c04522494176344905ca4a7013c92953178dca2b22833c2f520ce3f82406c6eb1591180e3e787d5101a3e1c301838ea62b151c5525313894629f27f0c2f51fc1429607590a4a4af09641c4525184be08728e6c3f508213bde3bf8f671ded466e0d691cc933f148c296899ea10704e48cd411589a2134c2068114a0b3057c928505789a6135c28284109def420c28c47df8d72095430f87de95a7128c2528ad294031294500468f8d76495a1c5c38b0db21b7c56345499dee4c2a08ac11500f10e2e1c586cc8a87193483b438b8716436436c838b074a0f4c82c854320ae416436c838b0d1e150c55183d3126e057c2a488339f0e20cc3c286f309621b4c2fe8518a0b3) (ReplayFast.packedGroup 6 0xe411680450c1e18442c7859506860cfc5e38c61009603c47b28b59037606c40498bf9171e2f8414a814118ce324c8e3905a946f31ac1b0867d0b1e16545c6830f16b6034c0668b71171e0a5446083328b8b0d84103858f0b2228347818bc721a60d0c60d8c710d5628dc2e28a3898370d8421593af0d5a31ac21784e918d130161b08c0d180a0d0c5e38c1b1e0710ac6108c71275e1ab42768c6b085e31a260dc361181a30141a18bc7067e318460d8bf918ce2eac6078315027a470411680451eee1de4506836c98cf0324627c1bb171d31062e18c70984310ac9e08433183f13b46344c1b86c230345ac8c04981b19f49c1833521a130165d5813d045a303c0ec8315041e1d1c3b98366971b08b48688c0f03b2083c3a38773180a2fe45c68c0d175604f41b34c0da1a2303c6028bf9171a08b40ec820f0e8e1dcc4f68bc7026e28341b44b8d862a2e340a78baa980b31ac06b8141181e07648e3822d008a083c3a387730dde47245c3836a971b0c3c8688c0f062a2eac0ec89ed022e2f1c0748343026e1bc4963811c941b28345c3c69d275e112c3518c6c96b731ac116804506d21dcc3bc8747041e000c0ec8f77181e4724217803b048a3c5c6344b5986860cfc5e381a518c12d3e0419156941b1a8463848c18106029a413d38327023144137818701311bc61168343041d0d8e2c88595054a0acc1128c2286b7407c35542c38b86170456241e98cb62b12095c6090c2207a2008c011025507a6024804d05a100469da8011079e184433e83d1149e230c45f9331074504ae4e5812b00220f3c1ad86090c2207a437882c883d3209c095d3b500220f3c0f4835b0c1218440e4812b149e0f4485f89cb0d56076c1b182c8825716540e4858f0022421c10193b503d20d6c85f82c30d5616fc6048c19067e076c602401186b628b4008812b104f07a49b6875f8b1e16449b886aa8b6316442ca823f04410e563af804d072906a60d48bf2872b182430883df1f261d7a008c35b002204ac3048611072a1bc4165439580220d6c2d881c1072916c609585bf0b611d7e33e93168de3076c2d8c1e92709138601c85950b26022c079802c87e7186c3108b4e872b182430882c903b6319a008c011139504ae09581c903d219f42c785950d9642fc35586ad26be4eca1b2c1bb02050d8e9c6928a825716540e4858f040604ac1618c0c8257004409583df139504ae09581c907850d260c08b6683b716442ca8243044104ae00893bf03b604ac62742c393fe4cf455d412b825606fc5e1412b825607a4620835b0cfa163c2c885950686307c1108f0504860ccc62f86ab141904ae0f48c4106b616442ca830f06c604ac60f8221044a0b0c7818f0500e6090c5c68c3323d2317c1a48f1d17b90d2604093890ebd04ae0f48c4106ca0c3c2c7859506862f0c095834900e6051c10091ca82570c3c0f48c410b1e16442ca859301e2472c8ca820118be01dc2d58c53025610921a4c1b1034a06ec5ee8bf5171a03246498fb10e66072c08b91c283b7076c1a481c913fe26741d98938869327fc56783b71271076e0f486110cfa163c2c8859506660cd485f81db26be0724567935326e20a7a0edd0bf03d21aaa0d4d17b17dd00461ad85910b2a0a94112801107da4b74610401186b60a94308867d06920e8c0ed83a10b221654112932b17ae24e41ca8bef03522e1c040801105c90e560b78b69052e0b921a4c8c3117e4cc20edc2a506b6164496e83948023164456186990c7622f4460858f157616541ad82a5044a2f5c5ad81e9183a072494e93cf159e27fc4118821104e1a1c17781db06ca1fa43b6834916b216c407784e107e600421cac59106b61654152822518423c941ca835b217e16445618595054a089460d81e90d5616fc7f787e50de244349e7c58f1576183c33d81c9253a2b3c49c89ff0c42409428f852b0a3a2a92792c6110cfa16542c983a102ce058c46188bf005917be8b7805d249d07a62f78f2503d241c49b6538780ea01dc1c0510da70e2b22792cacd03d307a479281e906b617bc03a8077088e44329e6d3c718e54f169e28bfaa797123479e53c98496183c33d848709a6038c79550c1a18210fc21e8c7aa183430464153c798fe16ac61353c597de16ac60153c1887210fc636536182a24d829cdc5910b2a45722a9c5910b2610942a98422a72331a42cb8c10a62f4cc493f41e98cf6163c2ca81e905e60cbc12381ff03924db47e98acd95924e4455841e9a78207a412585ef06b6163c2c8931715762b0c5648acd0b821aa47fc8c5f02b20cb43f88bb516f6141c2c88ac30b1e2aec2e08f37273624e29e0c5ef0b1e164455d8ac31592170440950239632300a0f4c5ef06b6184433e83a520460ce41bd8ff904960a6c0f48ac8a663058c9985023a046018401c83a50d9a184433e9351074203cc998c1671ec942fe98b8acca0470e9436690bf20454b7699589caa17f0e94308867d26a20e84079816725b9408e2f7835b074a19f485f8ff111863caa2f7c35b0b1e164412785ef0d4e4cc48b8916b20324e3429a902306f24f049e2832f278d4d465279351159d4f1e366867b278e134429c8c550c12183c5648a79273e127c912849b15114f1e3088acf26a624e415083b913394f162f7824f22d645c49c6853526624f0e33d8fd2a783093c1ad916b06f2)))) (q (q (q (ReplayFast.packedGroup 6 0x9dc0f741af816a310c0828c0d181e0a1c0d78be08a7b31ac3a1853d01b203341078c35171e308c15ec23f057a1fca29ec03118d613ec05a8c43027a3ddc0228c23000e02d4621858f0a7a3cec6078315108114f6082867d0b220c3c19b8793067a3c1227dc42b087610bc60f8c6c86cb069c8c542e380fe034404c42db8e6a1c5c92e41bb853a0f0a0d2c04509f64e6c61140b98b2a164c0248083005a06f408140b583761d0408280310cf619f42ca859318d6171405c8c23008a083c05a8c3504560b8c5fc813b05b6318429e82ab171e01242ee81a5006e020c1b2802c834b177417180b9184602d461a822b008a17140188b71034a3efa2eec0b5186a02e46118031008a06ec3a0820f04560b8c5fc813b18d6171416d8c610a7a0aac0da8b8e8a7b31ac32f85c51f750b6e11580450dfa1d8c15482da85c70b8c05a8c350172308c0d68c610552182430882c902aa183c0eb858118de120c47d836382f2063c5f090e116e10b8e05a8c350172308c0dd8741041e3e9c07080dd16e22e3c0d2807d013205d40d08be0834b163c2ca826f04ee433460740b583761d0405c8c23041e17147d3803106c62e3c1718b7100fa02d45fc81550a7a17749238099275609bc63793811eda303c15282291e6e06942c29335178e31b4937870e8bbb05d40cf8be08a7b02d45fc80e502aa0d8c5c782e316e201f40dd87410172308c1078fa70c1218441688f6d04de02640c781d70b0231ba05ac363171e0b8c5b8807d03761d0405c8c23041e01142e28c6b1f4e00c409d88270302303c92382290dfa1cdc38780b5093a0732171c363171e092c0dd87410172308c10780450b8a00c430486110b1e165414a80e3181e08a42ee8297247e0b8c5f082a505a2020429e8bf902761bf438780b28a7b05540eb90a907be14f41e445dd8b2a163c14a8c0f06c6092c05c8c2303761d0438b81050c12184433e8c5106720c5c8ed826f22ae02145f080ed02ee042409d813317f22f1c7b687fb05a10d8e0dd87410172308c107871700921774607836317f204ec386803701063d9407488c118a20c5c0c181088e1b00c405c8c2303761d0410785dd181e08a42e2804506c62fe409d86fd0e6e2dc40c080f68bbb012412581bb1f4e163c2ca803b05e607fc14a832b061e09bc5b88c51031a439c8e8813317c225845e34363849606ec3a080b91846083c2e28c0f04520d8c8598c61006206740d18be1178e03b4099834522490d8e6118c0f045207640aa824b04de07bc18791e106f1083e635858f0b2a036406680d3186a2e3c5b888c1052a2d3c6288c0f04de476a05cc5c518d609043f980b901b2033461a82bd171d02e605c939b06aa2f1c09982410fe60a9427d80310dfa3ddc3b18725146e0b6c61a40b984821fcc152858f0b2a083c392871106c630d415e8b8f266a02e45b8848d091e0a546348c0f26aa08d46384363a736163c2c882310472303c63891f10bd106ee39081bb041f28a49cd41bb820a00c46118045041e0d8c5e381330376171437c8c6b01a62dc433e858f0b2a036406680d7186a2e3c5fc824b052a23040aa8f0c86c70d8c630870d16e21774627470d8ec230d4125814b041e041433e858f0b2a0a543f88f0c8bbb1c342ee80c726691d861b18c610fde03543b047ef984608ac1b18c61008a00c450687ef0df128362c7859108562d623f7c13b0ec306945fc45dd86c6318461185dd186a0aac62743638296083c61183cf0ec20d8c1548b8f186a037c3f7801104960a941e792a106f2410c9a647ef8c121b5a3b0cc230ec2177461a822b18d60b6e06c865f05b51776125814b041e308c02287ef00620e0463587490bba31b409f843b03761be22eecc6b0d3a13a43538c6918e247242d5822f0cb217723a4c0d7019a2fe40d18b8e841f308c1078a0c86a7035c0e6420f841e04ec0d38bf8841f0d4c630833d0e9200c42c785950376083c6388c210f8230140ec8c0f00760bcc12381ff0656410c6288b8d171e032c0638b5a971b012c2c8859312c22f841c38a470b5631a424c84f10851083e107835318c2052c025833d008a1d245c68c0f03b2301689681bd171d2e36127858f0b2a00ec03c842b18d61be406980d916b72dc414a8c348377163c2ca8053045208ac1178c0f186a31c49c1829503762dc2107c58f0b2201c45ad822f041d2d6e0628071008a163c2c886f916b3308463892110d4e31b451cc43b18d5283619e8721141928de12585910b2a0884514c355067a28368f18bc68f83011411786f889f701140218c2306aa2f1a0ddc10518a2063427d824b0e6a02540dd8bf901ca1f048f282ea8f83163c2c8836f0bd113ee635824b0f821cd433e81bb17f205540728f0d1b36488c2e2869d0d4e31a4636857509f6137c0d38bc68b8b163c2c8842b238a083e80c8c708377071474c81d480072eac19e85b1184619f42c88361000630341068c0f066e0c5448741b1800606c419e834303762f1a0d8ca0d036106ee0d281a318c20d8c5c741b186c2081c33e81b10d564dec51441b183620d842c7859108961ab42f441b18b1e16447894003980a06c450681bb00062fe4072814f146d000e0d881bb141a171411680450b1e16541b587730ef21d1c107800303b23ddc60780cf052a2dc20ddc131028205145fc8c6d0b063cda0d8c5c5180a) (ReplayFast.packedGroup 6 0x2f840a38bf9033615640d581a708522e3c5e38c69010203bc0b0872b0e22490c635419b8aaa05720a3c15d0aaa000c5d5844d178e27b43a4819b01e2051c83c812e889b1d24636815d000e1554226855318d2137c3788956889b10ac3a48c6d02ba1c0428d8be10b22164c63585770b8a1564214844c8e931c0400184cb17551c06637870117f215cc0018bab02ba19ec307851d000e00e42ca859310aa3bea386c0031756062c0c48c5116e248348b78c43009601348f78bc718460d0c43f400780062eac0038bf9029e02d40ae870d0a362f840018bab000e2fe40cd8b7102f63144265814f1e6e184489e85370d5a46ec390c29d07991c360038bf90e030574307867b2495001e0ae80031756183c33d800718de1474241818901e645b45b8400798d605740018bab0a362f840b88c512312001c0cd8003175613d421d86ad0d520cb42e289ed178d17160a180ef057613e47e69182857716442c984db09be48e4634419f8f1e45da0cdc19f17f2066c8c48aac8337066c0ae80031756155415d83650a6e1712378c57718d50aee01c860f0cf6054c2868063099605a428e419f833605740cf81ad18c206ac5c780031756053c00886090c223cdc61a82cd0dc21b641568f4d13b9067e0cd8aad21b200420cdc55b02bb067c0ae800317561824635819b18da15d455686a90d5a093c15d83650a820724366832d26c242341e142bb82ba182436b819b033e31ac6368575155a1ab4354938d22d6075c5fc8003175646ec8e38c0f034a119c06b81430aea10ec2c88595103213f432f87c5186a3ddc15d85dd8452308a1b2c67b09a1066e0cd8003041e2eaa0cdc19b00062eac30784cb06ca31ba0cfc15d033e177459a8c708bbb182436b869d0cf6163c2c885dd18da1a8c6219211049e111463490bb178e13cc8fa45dd80061bc45d5419f8d3a05740018bab0bba31c40cf8c6d0de3054c22585610a191776373819b00062eac34f8c6d041e132c6378525126d05762c785910022057434e85e918e21b8459a45c59682004229ec0f11ec90d9624182e38f360d9417144fb8b1e16444a043698ae2062449f43658a4a14a457443638c1e120a171c79b12d214844a342dd836640220aec01126d600440ae82c9925a1b8c499415d80062eac0ae8c710d52083c0cd800317560b242658c6e8593163c2c885250a562cf459c85c11685083e26586ca83e742bc96a415d8336000c5d5858f0b2245c40f98c6d089643fc2f68f1318860d6c1138249186a308c60781d902ba2e3c155820f178e06cc0d384cb17c22fe40b98c6e841f04dc1a186f106d61d343bc415d80062eac2708be102ba06f45e38137068648b20f9d1710336000c5d5858f0b2213d43569019088a31ac634857503e62e3c2708be102be06f463484f50cf6184433e8bc709e6137c52d81c1074507ce304860f0162123c24d8a7e8337066c637800317562a642658c6d033f15d4635419b8336067c4ac851f0c1e2cc4299848315b907be4af852d127906be297853115c1067e28f819b0c1e067c297853109062b820cfc51f0336183c4af852d090624f20cdc51f0d95052658e89550a622c7a090c04909c102d607081d6801b050c003c4cb18d9000e0068003029246bc0cd8b7117f206bc61a80d5016a310c090813d03662f1c0758007021905260a4819b16e2038400680030c1e1604637848306c505260d78c35035a31840cd8b7101c2182430885910b2a075c8bc8073029208845e38c2305920d147e2419b801a000c0ba818117c22fe40cf80b5001a000c0d7817517c206045fc819b184630d462186090c2219f463082c906ae0aa40edc33f135d066e30486110cfa16442ca819f033a066c1668359044906c62c8859504424dfc3f941af801a000c05a8c430b2216540d78b710302063c5fc8c6f01ca06c4611823f044216048bc41af816a310c2c88595035e06c4611823f06ca08820d7c00d00062fe48d78183247e3142006c0b51886041411b8233186a3034607400398d602d4621813d00062f1c075800d16e20484084871b000e1d0c06c820f186a308c8c585b0824302d4621858f0b2a0c3c18a8313181e314414c8202801b000c5e380eb008631ac05a8c43027a0414018858f0b2a034c0038109061e0c546078c0d232a080c61a8c71239209bc32e82dc800f03ac0218c6b016a310c09e80310b22164c38a871b0e3e3ddc21591c9085e31a421284db02420cf41a181db1845000e63580b5188604f408280310cfa164402584fb0a7a1de438d8749000e2e3c02086f90e8206bc6078337062a0a1c0848be101d200340f781f305b22dc413b8c35121e000c1b48b8718810b662ca8593006e1c020d7cc6b0e9200c427d80b5188604f40038b8f00821be47d3853d0e36012c08286090c22163c2ca85930076303461a81af061e0424074800901da00b45f0808516e20264137935f1e5231c461182cb0cba0aac48441af816a04146068c350082310c09e80310b1e165479d91950406308c638826f05b1001e63587490a7a1c6c27d804b016a310c09e80310b1e16540d78c35000e303c01d896117c203b4084830f06263cec8ca820318a2308c638826f05321f045b88fa705c5001e29e871b035e30d4635874909f6012c05a8c43027a00c418a828702122f84003800d12c21be401b874116e2)) (q (ReplayFast.packedGroup 6 0x7a40008591027e183c30480b1093600040078569000211242e2c58f0b2217b22b4c0b10c1218441268243186e309416582ab11fd003e05886090c1e163c2c885690936003c63c45698b2204fa007c94f001e253228ec13326350d961aa939a83d3001c20980b10c1e182424d8926834b19ec2c7859326ea1042007c5c112a1001e000860f0cf6003c0038bd3034a2ff406681e9180214740bc8b9f099a2ffc2b4843b06ca119c2708bfb091e129c3d785539f62490a270c0cd0b223cf424684e086cb2ff405886090c1e163c2c9841100e21104057849b17f607242e241e98992133c2268208834b2f4c5b28fed02fa133c6004007801e00040d28007099e00040588007029207a43078609093600f433d867d0cee163c2c98581034e3b140318411035a11742e341e98292132433d8552829300f433d867d0b22013c7799009099e13c40814007816200f42c881e91e7a0d94031842b0892111c9bb900901d203c40a485670c1e121c36590710bba001c0be8b6116e62ddc351c4df2105052633d84f30c1e121c28e86cb1fe21774003817d05c62d845b98b7709be0522003c67b09e631dc0038c808bbb19ec307851d17c62f945f485c5891e0b621b2c60f0b1e164c9d341e981621824307849b0c1e163c2c98441274d06960008591034a04fe09f8f3c834b000400781e906ca31cc5f181a5019a119c2408c7702f22eb42668c75087615a4270c4a70e161eba1b2c00f0c1e000430480b1093607a4070858f0b260d9426484cf0b0212042268411015e07242a0855b0022138458a86d91fe22c4a270c6dd0dc21aa458d43658c1e1824058849b03d219ec2c785930a3a138426684470b0610440d38365035a03342ee84db0d461b2c2e28b050a562c52351cbe917662f3c8628eeb100d138633d860f0a3a1824058849b03d213842338365019a10bc0d384f30d46159c25387b30f5e1c8c7d8924324122f9c5db800921391a8e0d685dd8c12171e36b85648b8b14c42928b0c89c319ec307851d01c2163c2c98411015e02a4269807500ee11240e48021022e4a7416c8be90cf613842a9c1a709e50b6616c8ad90a562b42270cc8109c2057c52a84df034e2f3a270cc850b1e16442ca8b071612170c2d58b0b18564b4411042d98a5214cc58641e981c2163c2c982d917ca0d9420880af0892111c0f48c5502ee05fc5d784cf18f907a663d8c7f052e1a7c61c8ff103d10d965f280e1090231f40bf817918aa2ebc266814f09c231fc22483650a1f1ab48cb44e198f6184433e85bf0d3e1b2c3548ac50cb630e414b83c9035a0e8a16cc591091a3cf402080cd091e2f8c0d2848118ee05fc0bc8c53175a133463a8569081a0b6434e91970d3e31e216ccc750876053c070858f0b220b6463c8365188a051427e87c50bda089c1248f77006630421b2c24f003a483a16cc5bf0d52143a0d2c0e10b1e164c20880af015201d42248447004231e463a81a5099e31dc0bf8c53052e483c61b86af188a19743528ac4834b038433d84d30b02075a0c7c58f0b260214240904f246503e602580f905b106365cf8c01031e2d92007c1a106ca0104000860f0b1e164c5cf8bfd019a003c22384c909d206cc2088c011e462fec5dc8467090e4a240c8848f026603ac5fa80a717e204343d9856f094d0436018858f0b2a1c6437e810d044e08c4187820117d9003e05880010c12183c2c8800f093604fe2af8ef2801f2ff45ff843b06ca2e7c09f81a5019a000433d858f0b223cf45fd848f031a0b6407c84f31772137c57f8b01089a300c9e285c30b8e2c0c00786af067a4e6a226c67b0b1e164c22493a0831b2ff42c880011e7a2fec2478365173e163c2c98b65031a063c600844d1652104429c8e6104122c3c58a85bf0c421a1c7e786c8889b1124104cc0317fe08245fe43658162000401e86090c1e163c2c984cd01e6133c0d08bff18022ff40d28f6522de4a245b28411032611bc224844117ea300c24d8bfb241a123c5f986af0d4a2b5a0d2cbfd17fe02c4304860f0096013c0cd8bb909363f245fd4007990a2f3c34f84df164d000e86d80988003000c5d5836517c203cc0d2800118de001c307858317f2120c386916d09c10d962268b8f034a000463780070ace160c2748bf918d631a40b992431f620d92270cb71089a2e3c0d2800118de13a463593ab18d2123c86e444d834a000463780070ace000c5d5804909c22f840de8bc70b062fe409a844d16e24eac382444d8002183c241922486cb1ccc0e742bb89be3eb20d2c3650003001c000858117f100060018bab099631b451c8000801b40649a2400198d6000c5d581a517c2132c0068003175604845c780c918da06cc5e38001057631c4104c6a902471a7c287400180062eac0908b8f04121efc091871f0002047a104cc6d000e159c27c4123808216442ca87bf0f8a3ec438f8f770246047c113833d0012088405982091845069600680070ace000c5d5857f18d631b421d80d7089a154c62181a502a246ec60791c70b8a2f1c07889ed065a13e462884db02e204bc8a283550bb9171622680070ace13f427c869f057631c22a9cc6d18d610ec00385670d4613f2287c6591589113600385670f850036001800d1755066e33d804b009e13ca0aec9a3133e26820a3c04920c9001e2c8859302ba143c00387010a36) (ReplayFast.packedGroup 6 0x164442c885710a242f49e684dd0b86170440c4115800204ac86080070416067c8dd8115233a27b409187fb0d3a080c3508bea8407430400382031f7a3ed427e8bcd182a010c01982350df9048e003919d2182082c0e28001007a275c09186a18b222f9c5ea8bb7006608d4021916309b6137c7798be2822b067c003832d022a082641e817302e2317208ac19f237604ac8608007041616442ca811517d62f9c5ea8973028600cc11a92d106ea08845eb8045228904560cf91bb022a00040958007041600f42c785910b2a080c4b9889b25a20dd41108fd70d4214f43d7820902263d92104c049007e082229ec04b0a791a867eb80070042020c8db82090f5e152c0974209a182001c3a487c31709080e00090c1000e00f42ca859319061a840a1804b01e21d2401680831731067e000812b2182001c105803d0b1e16442ca85930d5e1d8c0cf87fb12e6012c0788beb005a020c5cc87230e920a9414a8c3f25d628420cfc0070256067c091c1730245067e0cf80070ec604ac35790c104162fac5f38be517d22f6c104818b04762b145ee865d06622f645ea80a70066020c5c080410dfe498a0cfc0070ec604ac35790c10416163c2ca89ed0ff6067c4138203053220f65f4818b17b91fee3fd91bc904f001c3b1812b2182082c2c78595033e05cc0b88203053231723fdc9730d43001c000859117a21a847d684db1de50456000812b2182001c105803d0cf6163c2ca859300ea01cc02f806d0262104408a84d3022227b47ff9169040200b4041819f0f822fac3a48b988f831abc4b9419f800e0714000803d13ae1f043f7817317ce2f540cf8bb68fdf320460b819f179d1f061048173233d04ae2c78593000211242088467089a001c10585910f82050c095804f1e7a3bcc8b7848d09b6171463e8be502e63eb42788bca8b8b10ec2538f9709f104ae00387c102860004224844d041604ac6398c77087617140308227048609248b78c2518222f8c022803302e64512095c7c1000211242268007041604ac2e28431008e050c0308227049209348b78bd917aa00cc900412b8f8210c4023800702860004224844d04161fbc0b9817118ba04ac60b80330b8a089c7e147ef8862011c00381430b1e000422485910fde17b411382490f86304a3f7c0070862050c2c785910bd21a7427e8fb522311f062c7800108921134003820b0b2231ec640917122de2f9c0b987c118ea011c21785ed2032089c1248763182a1f0e01991448f83001c64081730002164477984db1f5a13c45e642bb85762f2a2b6c74d16f62ddc5bc8b67028615b411a91628f5f050c09a8bcc8f3719745c4848f186d1e4e023804518491e3e63f846f16f51d8e0a18761828231223a6c033005e2d9a3a4c041000e00042c88723039a0a9439987391f6243142468f3d0e563ddc0198c1324863042395c2270fe63f5a391d2c319251c6606b91e68e1b2df45d68baf0e17123c7e84705806200cc5d046a197d631fc5e892b709bb320c8fb8c7884af163c2c88af315ea1744576420997ce2fac3528bda83d303bc841419d80be075a086cbf717da0af45f780e9173e19ec308867d1772040c1af8345247e445c5fa833907361c5439f831723b604241d689e0801f012401e860f0b1e164c22384c902b2104426e8486800f001c000800f021a2e0a095c33123290436024803d0c1e163c2c885950b262ff4086812b0892465c0f484110a02142c35384cd09923bcc5f98b9f090e2fec791813d01b6020c0238079005a3c4c11380e917e203648eb412b821a2ff4024803d0c1e16542c98c0304121964266844709922e7c0d28c01090e15bc06d8083005a03a40958bf126662fcc35586a1158904ae2338bfd180610f42c880d9095a1ecc38c810b21da04c409e8bb900f22fcc2768241278a25c2086cbfd009200f430785950b2604ac6018209087a196426684c9173e0694600848702f20644233856f01062f4c5fa802d12c248fc0748bb917e204cc06c8043021a4032095cbfd0c1e163c2c885930892465c20881e9099a132428086a7173e30042438ef317e600c40bc819101b6481c5fd8f23027a2f4c5fa826f008e403c91f901f17da095c5f88bef01b23e7a007c0010256067400781e9889207a2007c19d001d068e32c881282471aa463e8c85024632020cec4c9099a069401e860f090e06745be8b9702f206845c0419d8b2a164c0248083005a19ec33e81a3033a040a095c12b00011c0659a8aac8bbb11049be412b8bba04ac00781e9a32e4edc356400f8356003a095c4490d5225cc0d58b98801f2e643548b9502462e4a006c69f1589001e0008007001e07a42c88001091a3cf4304860f0cf604ac26684cf001a069c92581ad09e6171a006c7050b22123479e858f0e02163c2c8800d20e11c162c8848d1e7a1124382412b816200f433d867d0cee069c0d0870d0e1604ac02f8ec48e1b19ec33e867700ba0384762412b8c2219f42c8848d1e7a06840d683a30bba19ec0d384f3016200f433b870b1d8a018c0308859108a04ac7f98851107a210c20a83d118c51c2e2c8848d1e7a19ec2ee84d30b1e164c240844d08221c163788ff112e51c062f489730de331fc2478c788bbb160c264860f0b1e164c223841121f6121a2b4c1ad0dad07a62c8848d1e7a2fec2478bfc827f06fc36b400f800e))) (q (q (ReplayFast.packedGroup 6 0xc420686fd17c62e04387920884af050c5d68b9d16fa490c215870e81370da4003814308362ebc018916280b7001c38c922512cd001600080a7000e0d4c05380012182052410582dd000a0da4003814306c2026c12b820300b61be47d3844d08de133c5d6446f899e2ebc5ce848f036e2df202dc369000e050c1b0820300b61edc23742578002133c2408baf175a123c9128b7c8137029c00090c10292082c16e8369000e050c01886f900b63e9c38b87b7013611bc24091631f3a106c34e84ad0b92095a237d23516e9026e0038181013600247d7444d82de48ba101c031006600bc1018b5e86d31e4c1b29180800b001c0a1800506d2106c25387b308573ed4920441b800e050c0008c73008e137c5e581b317ca10342678bae881b05b423743698002001c1a9c0c50e32259c0419232800b050c27c87bf0f2e001406b80d50e3231cc61c841b057a4f1a002c4f90f8a17140028c7285bb000405380070b1e16442c98f3d08823bcc246841109b6133c23384810a720b744b3835285bb029c000858f0b2611042088481099e001c2bb88a305ba2dd21a9c14309f217143e48b75175e00bc0c0885300b5082e00381430002163c2c8859318fe46e406b820b1e7a1104779848d0822136c23385c48417001c0538c7f01ae46e40a190c118f2011c1058b7b005e0da48a2420b98f2011c0038001014e31fc06b91b9028643042678bb5006210320a4c001014e4304003858f0b261d8c1a981490416320c63f8b7b2372035c2678481176a1044018844118f2011c206d1630df2137438b80f90ece2faa105c001014e0d4c0a480070ec643042c78593099e082c6248c4716da2e9c2bb80d7090200c42088441188a011c8b186f909be1c5c5e0876701f22f6a105c001014e133c105835302921abc0038763218210ac0538001099e001c2268c7b17622ddc06b818f081a1be48f987170ecd11360538001099e001c0e286a5089a15dc4518b750902063c91291ad23e61c64237c0ed23ad11360538001099e001c2068aad01ae1c6429c922516e9082e357858f0b2200c45d886a5041510ae00080a706a60524357858f0b22010421586a511c60b0c474442b96ee2e542409224881b029c00380010df2016c38b87c924c62ec45bb8767031e2f9a1a9c40d047208ec11a8c2f06a63022206cc4d046e08cc61f8c1906a7133c60641498292001c0678001014e43041a98369099e482c5da4369800e00040c084cf17690d4e053800700020da41a98181099e2e9a1a9c001014e0da40a48007019e00bc357876321820d4c622804722890da60a480070d5e1d8c00080a721820da420684cf1761103600380cf005e00042c785930d4a2ab42ee84cf1f3a011c5d64369800e1abc0c0897286a7163c2c98441082214e44b14149800e1d8c00090c10b2246e415d88a30292312411d835318ea3bcc278911517990d4e11d80070302033c017858f0b2a011c87c86f90e0e1c5c7d7810f24ba00241878c1521de02620a4c00723720aec4518181019e00bc3b190c10aee311c11d814905ba31cc02386f90e2e43b40d98bca85bb001c00085911de613c488a8bca8293001c0c08001014e033c04a859123e60b746398f3d0932052216ec0ed24750aee00084cf014d082e47382c311c1045611c8231046e30648dd8c4c8223093c29a40a7814e001c0e2860f090e044408a8c8116ee11bc2c38368822b001c08880d70002163c2c980a70c1e121c2088441089210ac03a81a50416050c08a84f90f8a3ed439b82bb06a60b740c4817303162dcc5b18b6f008e3c74198856c85bb2de463b802f02de061c0238be918ba3ddc906823b18950aee00380d70002163c2c9860f090e10442248063007a200c0ea4115800e050c08880010b1e164c053860f090e10442208449085601dc03a8063034a082c01e8591022a200c6428c790f1e250c20a8fd0822b183c2438115047608d410182bb0d5e312c0c4846f09f6251215dc5910b2a46ec7eb8c110442137c1aa8bba84072d9c8dd8b6c822b183c24384db022a082c2c78595040600bc3a691bb04022db418786a50f8d0456023918118ee2dcc08a89ed01e204bc0c492d110bd080e0a180d70416067e7bb87c52481045663b8b73031211bc27d41118002163c2c980a70c1e121c2088441089210ac03181a5000e082c01e8c7d18f62dd463f8c73028600bc0c480cf008e04440cf916309be045416e8bca833f08ec11a8c472376304a08ac4df037a2f2a088c0f301e20aec5f240a7800e000401e8115018a035c06a871918fa30e402480831eca029c62a818b022231fc0249225081a4f243e04111889a09340888534822b19ec08a84d2825704ac5f4816d176504ae0b981851739048e63e8185175d045609580070c12183c08a812101f245bc027819b237e126c2338123033e2e6426e86f11199067e02780f90f5e4304105819f040613f43db87c9095a31ec6398bcb09be13e227ec03f0b1e13f42e185cf106e016a27ec03f0b1e164446e88390bae016a101c58f0b2217442e488dc833f013c07c87af2182082c0cf87b70f9213f463d8b9518ea123c253419f8c1e1824027849b009a00fc07c87af2182082c2c8819f2362016c41a883b10721e6c9e6419f81f21ebc2c78595052a48fc7eb87ef00b6062c0198c0a8247066c027804d0b1e) (ReplayFast.packedGroup 6 0x121c003805b027600c4223858f0b2217a49c685ed0a020d6c11382491de61e4c05c80eb00aa06149278c4b182e30ac63b826f062a10bc7cf40eb800e016c09d81d524161cd4217871701d502e602d8001000a132426680070246311c60982db017103ae02d8001000a13240038c77182231140c2925c8173029c003805b0276000400284c9099a048c0ea40a780a6001c03dc0d701aa30e202dc00509d2001c0008005099a13240d2860f175a121c03d805501f22e6c09a846700a62e9406a8baf085e2ecc2b8805b0f6a12b203dc001000a132426681a508ce001c0298ba501aa2eb45d7842f176615c402d84ad0f6e1cec0e7405b80a6000400284cd0cbe2e92029c001000a132426681a50c1e014c243405989d2001202bc573000d014e000800509921334003805700a62ecc2b88bae80a7015c02d923f00020014264800700a601642b88b9717d21d9c27487150aa64e4a02cc0070002015c053800480a7001c09d805700b648fc071800100b200142648447099a00f433d867d0092020c15e8f6501d2040c0a684ed00f21e4c9c98227049a014c8eb842f086631fa029c007027601640008005009200f40418f6501d2042c38e877b266616542c7829501ae014c6098315188d015e02d923f000200142668007007a19ec33e805701721c6202bc05b247e000402c8005099213340d28467000e01ec5d78b9d01d62df407687131f621edc39981cd00ae129c270848f175903b60008005099a164492190c527962eb2075c5950b1e0a540008005099a01ec5d08baf00b648fc3828059088e001c01e867b0cfa012404182bd26663d945d18ba702060114114814109da2eb421792b280f7000402c8007007a01ec02480831eca03a48fe407b80b648fc07185950b1e0a540008059000a111c003803d00f610140a480eb01da2edc2ca858f052a000400284cd01c600f4223840500b648fc8c88be50cfa0cdc304860f0b22053427680790936093411f8bd717c62fac2478a0681db03b48fe40eb800e04ec0008005088e2e2c5c08b93170a2dfc11984ed1722011c217840c80f7001c09d804b009e043c0958001000a132426681a508ce001c5e48b7f085e1c2a02dc0e30b2a163c14a800100b2001422384cd000e00f4304860f0cfa0ce402d807b2666101438c804b009e126c075810f02922f245bf8bbb1786123c18b88788293001c095c13b245243b2087c0070e32000400284c918fa47fc5e540eb8c1e1824027849b009a00fc02580070e3204ec0008005099a19f419c84c90b224e4c0758c1318aa2f2c18b90a510f6105443c40eb8002001426480070ae210bc60b8bcf185608a428e407b800e016c09d8001000a13342ca858f052a1c1402c84c923d2043c38d871d0ef601ec02980eb0ae2305c625823309d231dc023842f1eed03ae0038001000a01ec053c4c90ae631f2029c00700a6035c38c8c47057a0d9c613833f0382319203dc001000a016c02c8007027616542c78295099a47a408787170e6a073a02dc001000a13342ca858f052a1c1407180590992111c003803d17662ebc2b880d700b6012c0a684ed080a01e45d68ba7044e011c21781412289016e0038001000a13345d780d709922ecc2b885950b1e0a545d080591736016c8c591e9174e16c41198ba306863dd202dc007026a000400284cd175e13245d9857101c601640d28467088e00f49998405009e2eb4217870c80b3000400284c9099a001c5928055247e01645d9818b1751016600080050992001c0c2818318b901560008005099213340958006800b000400284490b1e164480c850f000b001c2c785950292001415d80551906016c11c8235045e30ec6148295033e01ec9cd40558576001411381490002029c86080070c1218442c785910b2a164c02c823500aa1204208844101364e6c1a8821f06ca03ac17981ff052a0cac94340eb9742304c5dd8c110aee03ac351409b8b1e16548d882951fad01560028059045e0aec0a480070136309c2bb80548137001c15d800500b208d40a482270472063c0cf805306ca026a0cfd1b327060d245d0418f8c22163c2ca8c07272e0bca04dc5910b2a087c152939b067a0af403d8ba116ce2eec5c293351dd6478a03dd1f112e5015602a8053044e163c2ca8ba316d23f5c17981ff061e09bc0c0809a80b30aec002805500a6089c0a480a7000e163c2ca91b9176a01ec17981ff061e0cac1378c5f030601645bd809ba1ce489a02cc2bb176a001c0538149000a00048dc807b05e60cac62f81830b1e16542c98481052a10448d88441273601641aa84dc80f7014c00380011fae1cac60c939b054a08c419e8355187e2f4415e91e317321c947d9871117d64cd40c78b7a80b7320c11a8c14800b000405384cf000a2ec400391d9029201ec1b48001014e31ec06b90c1081a2f9c02d818f16ed016e002800723b22ec463d80d700f600c46418c7521f21cdc02d8181039901ee02d80070002029c0028c7b01ae05241b090c10b1e16442c98f3d0882123420884cf0a72119c24091d91762129c5bb820303021ecc42986fc80b720fc0034005800e0714730814921820b741058007000a119c02d807b06d2050c1b08203033d01ee05380012182052416e85930b1e001423384cf00b6026c208807106d2082c0038143031e4894054807b04ae)) (q (ReplayFast.packedGroup 6 0x30c2a88975113221b444788af1092128c0338cef0302390a033cd171b0a0acc6c84015802a22e41018867035221b443a83b50406019c2df820b0352019403482e9057e005400b803b115e0b5445085c103da22a47398643256a1b5c1e283dd0439019e43a80151172080c43383b525be019a101c1a900ca01a4174801504060f1c957441b9a7e3abc1598e88870f1a241d5930486d30b54457435b8dd241aa1a4c3151c5d0b7637388988377005445c410b821615d42bc8d74821736d42bd8d76802b1b340858015077a2212085c3a5057e06a400b801900d6042c2df81bb10da21f47f087830fd23fbc1a488a88377005496f806900d63f742f9410b915e00540dd8fdd057e0f0408583bd074a06a4436886705aa0b721aac18102da32f2085c1a9002e01a47c492b5043a0d4408543538b2e177a00ac015037706ec45743498c8640bc2b183178ac2108216ec1a910da22a4442887d056b096415a41bb9e9622d4375889880cf06a443688a110ea219c3a888ae802b005415f92df00d201ac1f18f890dae17b430486a91ff21b2c25f9084802b0afc0d48065006e00ec034801507d21b5c174860d03750056034806706f21ab400b8015061a1aec36584bf0786072434042bf83aa22fa15ec20d1eb10aee35b860683ab0754457428b84b23bc20ead2ef03aa22e212bcd9119d6060472041d58dc61b7c45a81d51131082e01d803d0b49080e0d48065006e00ec034826105d20a720f8c2ef03690736972888e835306a40e692ef117107360e681a903aa22bc371889883ab14ec3b441cf808614720e6c1a9116a1b6445c8f4b116a06a43708898836b162c7db41a9a4b622fa0d2cd7719b205d46fa419f8c4e3fa20c7c039007a4d640a4c67f09ad051e7188e690b2e3972095d1670a25048e2ad8894821f36b4736410d993e35b40b78d5c82170bec9ac400380fa031c0019334821311048e640f982c60c2c93f40eda256437c14340eb85560b5a05cd159048e07f41bc911b06bd029e037807322fe3c1a041cf4120ee087203dc135146101d6261868080af0c1c0814053851640fa028c05700a601540288bb9018a441c0eb8ffd00ea01cc356927680af014402b80c50002163c2ca8bd11796033406c8b7f177e020c15e8295177a07c45dd405380aa01445dc805700020ffc3078bcb019a2dfc912858109050146029805100b700041ff867b09ad01460298051018a00041ff867b09aa055c2c281d680a7014402b80530c1e00041ff80c500b600840548483029e14e40eb405b829e031400083ff0c1e19f42c7859500b2045c02d829506660a5c94a85e503ad014e028814f00ae031400083ff0cf6014c02c805b0496441c03d858109a101ee00083ff0c1e132c2828483243a02a202dcb2b1712033461c405380a2015c062800107fe183c01080a909061604883405180ae0154062800107fe183c33d86110cfa163c2ca805b00a22f4c0778bfd019a03645c18bf10092020c15e8059244a481c14a88c117de040c241826f17da2fd41d0805309962ffc03d824b1e5607c460181c1088a2fdc1af8bfb09e60e1c1a284df142901ee5fa918b272a06a44f083b11215014602a8bfd00ae0154028858f0b2a01ea02dc05700aa01442c7859500b62ff403dc0cd01b22e0c5f8805902420a540da810c80b701545e980570c2219f45fe80cd01b22e0c5f882bd240e23045f781c917ea0e840e08bf706be0d141c38a1880a701545f682bd17de0c3c85c873f00a607045fb4059806e16542c9814680af015c06380d300aa2ff40d58b9280af2dd40668b5d00aa06ac5b2405592ce01ec06b87191182012415e8c55184e015402c81bd00ad01662ca858f052a304c8b78baf23b609bc932405781ae2f2c03d8719057a309c4608c550c2219f45f283a102e20704632835f068a0e1c488405581ae165403d858f052a304c38c82bd184e012401b80831eca03a44608051018a184433e873f0e861c6c02a8bcb222e014c19e8c65057e06d406185630742432a02acc55006e03e429e91c3175e0c5c084405380a20d1488b400f80020ffc9c885ab271d001e34a82f510650016964811c800300040078007000a13240298057001d014e2bd8c7c801f014c0008005099213340d2860f090e029c05c800f00aa31fc61f810b046e313202ac00f00a6016402a823b047230ba02cc43d08660164639405580aa029c02d920b000d015605c80a70002001426484cd034a183c243800700b604ec018805308ce0154091818501f210f461e91a1179e08e425680431f29003e02980b9014e000400284c9099a06943078487000e016c09d803108ce164407580ed001e042c21e8701021e13fc0c28ef323420da47cd410b80b6000400284c9000e32140858185008e10bc095400f80a6001400086090c2216442ca82272362003c11092b9043d04ae003805b0276103428e8beb01f22f42087c0eb12e5042e00284e918f103b607580050172000426484cd000e048c4b98c7e81d702e4053805b00a6000400284c9099a001c2c885011de603ac0918c3918fe31cc11c8433241503ae2c88001000a1404779850700a602e40d18b211676236c4b2800700b604ec018805300020014264803d030a200c61e8c770472105425540b9800a000405c86a7273902e60538001000a132426681a50c1e) (ReplayFast.packedGroup 6 0xeb438947378e6e299451a83d113bd1cde39b89b707ae285a39bc3d507a626ca395c58f0e471b2c35d86ad097e1324340915303c2169a38ec15f00151c6638c85790af63b2238cce570aea39521e2c42d0789007690e801d02d51c56438888109722342389c2550c560aea352c77f1ece057c28a85130c0a1a92388c2ff03fd1c3634d820d082a1ef47ac470b86de1aaa1c6c25907aa0e32382c68109a313441ff80008dff105489d87d08dfb01b41bc46f98c764bb2369c21d0482090c35546c98d6e4a32348cf891cd61aaa343c249049e0cda10dc2f1036904a610d81288c8b140427f8aac84bf097c92a407b82e601ea12ec25d24a118de125824705450026004833305fe0872218c04324ce10c47cc42db8a3e0b8c56e846705b614cc29e45158a4a1452313c58d082a1fd2310d34d135e0f4c4da416181de05822ddc2550fbe1e0c1c6459d94e60b544dc40b38b1e1a02005c5bb03cd002617d8332800b08ac3a5870f016600240058004825319142de841d01820f94168826904ca17940168129211d11d61ea90a08867114429485108857178435541e783ce42ba1c8c2f502be0e420f3c6cb215e1b8c3c2893303ce265c8488799149241644fc41e7a15e20c437189330a7e29cc23a8abd0c420e942ce87550f0a18ac215809708661b4c2ab85ff050a079c0f68d011569188636690ae8867057c824442b8dc616743c286950d26289c548842b1cb2292489984328b3b1b8486c4557a112292223ac6370d210cc63fe815f0e890c661a1807a838b00bc01980350062360c64b84811afd06560ca88a7112e22cc2ab88ad038a22dc35d859d0662224444b86cd0a7e222423a879f0ed60e9401a8001006600c42598e590d020d8418f82ed063221ca0e2c3311122071444b459d8662224444b86cb116e07162b081c48aaf147c36588b70a62211a198c897066222dc2ce88bd0d96147c45685571e9e22222abc4750f3a1f2c3d387fd1efa224c2ab888c88eb00bc01a84748b3b1b8c4564331912e1ba445641c58dba22f20cac6f911661bf401780330062211c2958195113e071419888890c4e16743d287a10e621d5c4118199204a056c0af887311060bf494e927f10ca21ac12982848663211c0ca889f038a14ac198459d8c4e1b220e2c847074a0edc1d883b910e6220c43281fb1dce09848fc929c832b14ac01780310c421a1c2ce87e30f2a1cbc3d188210d9213c477b902511120ec443288730a0e14e4441929d02b606540e285868b3b00cc01a86210b390cc629c8330887b07dc21e84d08dfb151c4494331806a103c1988ec28df33d2c45b44ed87ae13b2364c02f006a114429384788d5f0aac6894475894a11d2352c673071d0cc601780350062103c7728d051b620a6419891530046009c9968f0e8b3b1a1c2ce46a382a23f92350c343214d189634b84150c72114c25887ab092514f617181af1661004e009853c872b004c1ca4607802649122f2c013257d12f600984bc8bbf004c31245dd80263daa2ebc0131f21173e00992528b8b004c4014169802605a22dcc0131665169600990408aef004c86744bb802612ea2b6c0131db1154e0098ec48a6b004c804451d80263e8a287c0131f19116e009845a85cf004c173450580263d9227ec0131e3d13e60098edc805b004c0164079802601e2276c20d09d909e611582371d1509d613c827519bd0246048846489e31a1c77f44ed9eb220b497044e18b161a2c177880a89bf192c321821e890f18d424340eb819603aa03dc0ef00f50e1e178838689a71a4c41941a9893e06a20d7c525035d133e30585b889730f4482544ab8dc2203210ac64b0429019617e80648077118c01d44a781c2441a24cc6b92001121e30f914088df1acc82e41d18d6e0742226c6b7259d111601a92128883187488541d588da075218bc31707720edc4be443d8026103c25c82e708b6028c2444215860a0fa4132821522ea0b42219c36f13f110ae34a8a270d261d7454844059e5a01d21e2c22b200603aa1dac50109e507663fe8f7b1ef903b60ec80ec850f05b4143436985f641ca16dc2e3096a256207bc13d03020b6c07b4317a162243216ec435006a035c0a086f8857f0dc41ab4281825a13ca105c35d20fa0d62101c0c10c9a0f7c81041d5819e11320e6c435087a3b2a0ddd2590b4506a622786330925063e15682ab1d29048e69e8d370552352205fc61f04a60b54140406b802619e47c68f7280d3086c8a187ea80cf0094014816a80cb0eec199403d84c6028c14e403b84d202fc0494039894a127c52b4037802601e4202824d0d5500661a091e2802f352c1598e96802b1834150401383aa22fc2a88013116a0b740dd4013a6ce00540ea81a91fba004c45788bf10da21f417a83d100320d847c288a90ac6005a00cc013035221b400a8fdd10fa0f4417a825903764d9c3438621007200ec19d83a5168e147c0c740138026221200bc1a9002e0064035831724e5004e0ea88bf024606ec00a80131fba22d434181a910da00e401d8eef0776219c1298629109201941d286b3006e00f429586c910461d4c954888b25be22842c592cf0399019600a803900763bbc1dd81a900c9004e00a803900763bbc1dd81a900260196436836910cd004e00a80690352005c10e803900763bbc1dd8fd500ca00dc009856307c6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e2440c6e914ee129475985731c8521fe6968b171a7521f609d931d039521ee72186591c9121e66ce86591b2d149e6c28d8d1b22149c0ed487591761b6c461487390e623bc36f88f290db21b4372c6e5268d149e6c282b31a2d11263748a6f0a4e2a62084c44907ea04242f0842280ff01fc84c4873a6961b944784845908a22722cec59d131121be9b6934b0dbe2b2a434c86f05aa21a20f9c1f3159921c632392cc90db2abc3758aca859736f4374883e811b09a404682ca90d7127c53f42d7a0d20b5a3a8c9cd0ea2273a3d5c0cb1a5d073e0e78dc91b8604ec3d5486790ce262424f898a90cf0b542ce849f1375214609d81ca9083013442048458dd222ea39fc0411a4109de13b873e908740d421083fb09ad21062eb802d03ba0ce241fc99105aa270241ec2a9055a345241cc6e913210b7638b82dc906f197c686480f8cbe36e2393c62113951afe35f86130d761504264905286272f4c5f98b9f066a2fd4189817712191c2619380748e0733640bd8df48d471a8c381823904563a32381c6a31cfe08bc75046a3845a08ec11b8e88878b05043814367846648f200cc13306820064393836682af03ec0c3880e821b05dc0bd8c9481f73f9c08640058556001205ccf4f00d901f665b848f190d01b62a8806d0d5a1aa40aa8841107e075c05c856900e2190c07d901880db01b403e81570b060684365856309963cdc7fe80e101ba20d41e284c5991a345c0ba8d2480db1b2c26286a30b0601b413786bb0e121aac3668ffd0ad21824321938b097e169c19287228e131b3426286a30d4e3bb40d088430d762112351c4c90d95131636586ad0d52093c0aa884100da09bc35d81a10d4611249d484c50d9a20dc90c46a38b0202e635686a9049e055435d81d70ad201c432185ed01721b32036d199034202c435d925b0ad2183430586430d9a43f403684a7220e024c35186a90e124e2a351c5690d961b34883805d00de182430586bb10861324353883880db15a492d86cb21fa190c3048563034201b403e86bb0d5a210c2658ffd099212fc03780e10d021a8c3db8835078a20ec09b81ad107a211c6758ced19c20d14159848f1361211e01880cd02ea38246fd8e0b08da08b4909483d9b2a364c64d8d59091e11b4871483b99ce36340ba8e0280db01b43658581220e3cca036c6cd01ca0384037807101621aec03686ad0d521b2c2c085690c8617b4384c0b901f7167c41d406d8d96210c07280e100da0174037807d0d7616140d085630ad2183430586090c86024c26584c9097e1a041fe85d70bca3fe41bc938b0e46169c1df921f106a03ec1e28cb31aa205d46df43c58cbe29cc541849d155503a66e08d5302ea32d203ec6bb107a055c42188470b1e1b3436584cb0b0a075c0d08f370ad201bc02e80c501c20374306860b0c86024c26484bf0b4e02e434083fd064a078435187230f6e00b413780e901f606b41e2807d1bae09e442843c59a6a35146488d1b1a8234a419f8175122501f602180e100fa33d46538cfd19de0d0409b803110ce244a03ec043018a00bc03e8d9f1b6636bc6c58d97026e0f1203ec07d005e010c062813310d6219c04cc709013121ae7068ea91d0a05d4159800290cf0384062885f10ca05d46728d03078a341a432cdb31b5e0f146c5485f9c4238041e28e2290a3378c6ec8d551bc232e46e18047085a04f40ba91d690930c7c8874847907a1b2c0d084c910861aec36688458b0a055c0eb8569035606b4037805d01c2183430586090c861a44049938b107312fc41c48438886158c2b485610c86109a41ec841107a1b3435686a9049e0554195837910860c8479d81a707d20d7a421c6ad0d521aec365859f0b0202e2420c0e1108120f641f883c90831ab40aa855103ad20fe35681550aa23cda41ec55110771ab40aa86a90d7606842b4860d0c861b2c366829d03ae20dc9c5917301720c7c30484c490731a041fe831f0bca3fe241bd07921160f0a41ac74b0e9a2492351d25b07d2069c10540b99dda1a9c88380dd00ba129c0aa858f0b4e0cac8b986a307d24b9c0d081a70c1a182c05c809303ee0b9c26a483392521ff4495482da64e209e2b0892890432494290892a880f101c016481985fa2482406c92d0dd224da401c9330ff724d4375892c8feb245448d891f122e246448e84a30c491fbe481890511fa23fc48081d9120d1fae32586d68fc712c48099326851f116c790406b8cfa01aa0efc28f03be07f20f4c43b03d11f2630786090935023e045808f05991f1e02192008f8b44c412180088ed319343b447c382be0e3c7c588048f83357c6f6818119811efe25884330fa21e843a980970c3e3b7c84a865f07fe44d413f478f80461e3a3dbc1e304411ed66978e390556390a3d5cdd71bc637846aa80d5008e10b4206474589621d123d3c25906611e960e180c10ac91e8e712857b1be91e7e252933e8e8b057c3a2930e8f3b037c03c475782021d5a3cdc25506611e5628084b313da3f94279855f26a91e3e010830c8ca31f443ea87a10ea63e1c23b92a90ca212623bdc04d048601e23b4c0c120291d8e258933e8eaf40dc0b547558c6a18cc31789d28ea3276c24f89d08e9b129424e89508e97259449f849f12951d2613d873f8b2e264a01cc03914a6128c528473b8e76197c32d8e288e77383432c8e128e27) (ReplayFast.packedGroup 6 0x3fe426f90511ec21e640fa87550a82016c34084af05ce027c28e874b01320b8c4aa894912ba1eec4ad451d835e238c0ab8659113d052e35586bd0dae070c30480fd0296422c385834f078e12fc365439d80ba01bc2ad850b0a12141c35e92050ad2147403681ad0c1a182c3218541053a024c48285ed0b3e07ec0a4839c920b1aac482832b06420e720f7c1af03dd23be47784bf09922cfc34048ef80b623ba4b3c185031605cc6ae42dba07e44720f7c2e303de0b6a4a1c96712d6062c4a1496b9996064c72349679d4a38fc0c48ce892c744c419b493b9bca3af474b8d4b000b04dc00243a7874e0c52488c93b10ce3ab2484c909122233ec0b78e1a921305c40c5890892c33c143db833692330d544ab865d1231257e6dd81811a1d246648a89591acd0d5648c835502de326a4acc1811991255e44f8951194e05bc6b0495182da0604661489f9be6335c0ba889e8913183c24447118e220cd24a5c4c92205116e498892b124e1894494440788b6101c4574947925a128c49347118e220cea4a1c18719e1250617181ef12b124f647a82d511f524ee172875110ce048c48fc2b31d0d14f616a88f48a67146c2a041af835e14f4299852b15b9040e33e867b020524760bb8df6862719f48e18312923705e46f9481181e24c22002c343000917ce02185f28de333bc0c08d9689bf40cc2db92b5084200ac10e41dd83ba137a0abc8111aca05bc65540ed9af238cc66d8e4d1bee38ec0ba80ec821b1bc45cc40fb82ae03ec0868cbb1aad24661aa8d58922f05b40b78ca3194a327448b8c9a80ff246448d891d02ea01fc872491d9bce37bc6f489171be1246e6b48d731ad6245c6b8491999a633546668ccb122f08dc222407780ee444248ac16d02de32b2489cfed16ca4ec45af816d16c524460c48173197d243e03a832711cd242e126879c9213061c663490799b605ec6fb474594de2a6452187451519241602d90631dda07dc44283c7061643c20c7c18f0245240e0ac91a50a1923c627487c891c30ea41db8a4c917b0f4445e48b7866e0e72287c2a311e2234222fc6bd07d20f8c45b43f7a1e2485c1fb850f08be23821cec39d078d0a8630882a08e131c247f249019b0238c40c08cde91ff163c26688d10b4d23f63a5833f0fe923ce5698b0f15a6127c57148f18c220a7a468c15301ea43a403a488585ce23422e8c8f10ba2221464a81931af10b6616c88f191e2061c0c1818b195523c695181850312327a16cc5d1110a344416c8d78910b064494f8cda8ba3333c94f8d6c8b9317442e48aec8d471a8c4428e2b02da36ea442c18502e6359a351c8851bf205e473643f9a0660fe22edc6a30bb51d3635e81010ab64aaa3a5c74b0e9a128c49d48e391c635ec66e81751bf1110e4b5896e884f110c213428d851a185a477d0f1091523a60ba8cd691cf054c7f245b5a12e43dc28643f98d7a4ad42db83f90b69238e4088dbb030a062465648e18bae0f1a2c4c6310b1123469ae802c874f3f1c5268fc7074e266a18ace731d360c546c748cd93ce1bac4f248bf8a422a8a04ccd4b1b6e342c7138de5010202621eec3dd213d22f650d84a5144522e65128a21143e189450e430da00a0c32432c8651a3522de26088a1082122d64f784a313e91f7634585991f061f72459cab3151e2a043128a9a915f00b417383fc915b3cfc72548518a6a1a021abc02703c20d5c09742a79ade2a1a138c8971b71000e13882a700051d9e4288f350ecd22a675f8e7d062a36e244dc89b1ae90d266b483491c79229e6cb8e9f062a39d2451cb5116aa2d2a44dce4b062a38c22f8ca77094a2aba206c13b0819011e0238045008234ca122c245250a0b92149c29305c910be776844b0be100be0188035005e328a1a6d23721d6226a068c34d0d02184421740c9819203421a0c341039a3b4c2168ece8e7f392c1198e308be7011c39f45db8bb6353409b8d6a8b97280c2518a0080e7112c2f9903100e6172a44bc89723be2ada44cc5eb11451736261834a846317a411843119d4639d41888e9e846308c42e68ea104622262064c0d50191034606480d901a2335a451c2cf1f0214323f9d0232732264a2ecc00105462dac6198c3f0e92301a2e9c4a3094a29a22e5c4431e9110be16687f2839b10bc0e643418ba617642e58b48867f0cfc75b8ddb06863a4219fc3411bb20cfc6e8434186820d1474545058ac646d2081c1030a0922862c98fe2912f174459644f3808613ca2f8c5f10bd209242d34895806a035c44b487f81aa21fa442c8951ae91eae11c887e8d4704ec442423981b21eaa118c239046208dc3518e78913f35d42658e6691331a8c44c489b8b2a1a02351d1610d452266119823b1ced225e21a9144912b35a432e8d7a8d4308d488a43f987f21082188c3111f8e27f2279c0450082347a11fc04d047e01e21c0c1b309e5052e0a5838126c604ba2edc13d027604cc6e34403886a100a2eac6a11b2d17362ed85d50b9a2d223cec0490f39224e06280c7009201e2055d21d0155224666b865919b9223e6b086591acd1a8674f8dd70d423a12069c24504960cea067ccf30cb233ba064c0c9019e035c67740c99996034c72140c78192031c446c0d3019a3222063ccd7018e34ba064c0cf01ae0324648488b9bf219646f948899aea19646bd4885828204d46a94883908a)) (q (ReplayFast.packedGroup 6 0xf9c1054019808e112400c857f0816453c264856300e63bb40a681c1037a3e248fd8f89060e3d3403b84f5113216d444b83c107ce3d1447e821f122a2564447421f9122222c0ba888883ef018c02f850c80e7156c8cb8072829b01dc44c85b505120f9c32583eb05a20fe40e18221029a49c2023c2710892102c00c857f1e9a01dc16b84c90a3e158c039873b056a3bb402392250382032448c8f890e96110c3b38db8808f0064224857f00ee0b5c2058f4d008e01ce2b1857f099212fc03b86bd00e6444c2d38f890c863c4419281e107d20f8c18683f6808f158c1388449081600642bf807705ae1324167851f0d7a1cec15a8eed10fe103405780a9010e0f0401280230c86192c7a2922b043e0d04118804703ed103615a8919100509c622480190afe4402036c2710c96082c0364271a5ce4054036c22300da0cfc46688a90cb6229a036c65f00d907de0fb840d04e10e761ce8e6688931b2c205441b90f2196c407440b8aa20dc600c886c81331d2c4a080988033006426583710d96054c35e87090ebe0cb4125837921160f1a1fbc28d20710afe19686aa83f70afc0fd4371803215442ad86bd09960dc21cec65f1c8d0dc60a987090c1e1b2c0f78c3d0cbe31f21a4c0e3237e00da0c2c185123635d206fc04901bd0c1e14b9294857f197c15f42d78b22163c76a8194830b06140d1406d80da1d4215fc6591d6907ee759865b1dad037e06f8036825f1eec861812f0fee21920fbc1cd081a073e43c865d101d048e0d781230347389c6db816d1ccd063e8d68bae830b06140b98d60825f09e472587b511360b5a091c65f19a103b639d82b50f7605b432d8db8813f1eac72d8d750e7e073a036c6590835007e22485f08033156c2b1850b0a12141c00f806d015e027c353877b003206b40e081bf07c60f241e1830f0d96147c26480ed261a178c03c40ed8bb6496c091895701d9048e21382e5106a219c1aa84c51076332c4238d6881db496c17287ef0a7a175200cc06d0a1614242ad801f013e1a9c2b18507003102ee3a8818f0246247c75640199f12109c36b86090c1618343bd80af0ab6496c35e84f505ca3ff403f93010d9601e428f84bf0992089c124868107fa02ec0de835d11fa255c433835510760d246578e41003235a205dd3010386024c07e85e5025d027e283856324b6142c28486bd09ea1aac27e8ffd256a027c1f182e50786065418f8681097e03b204fc5630a16142435584fd256a141c7fe80af09ea1b5c980860d006e0ad403f86cb0a3e0dc2036c01f0d7a01bc02e806d038206f405d86d71f12040c306809f0d4e4e2c03f872b0d9612fc26483250b4d027e35586bd013e0f241e188490d95027e36b860d21160e7c8438ff880db007c92d86bd013e4e3403681ad0daa0b9496b80e680db142c35e86d70c1a01b40e180fd025e422c1e483c30d9612fc98c409f80de007c28385630ab6496c35e84f50d56027c0d683e924360b9426f80ed097e1a040cac8130346196c61c40eda4b60b9417186a30cb6334204fc6d70c1a055c036c06d00ff0e7c1e4401f8ab6496c2b1850b0a12007c02481ab236a07040de86d70c1a01fc03c80370b720a7412486aa80ff158c7c484270dae1824305860d24b646d4024826f0a0e142c35e84f500de031406f80bb053a077404f86a72716167c2ed820b03ee22bc47e82e70d02135c185851f12ae1d4401c80ed00fe245c45e87c081db127c2528a7e813f1aac195837906be0c1c190911b0bca102c457401f873a027c28585090ab607ec3bd86a70b7e09bc28385630d7a06540df86d5003e018411385e30492179c23286870f3219f42a08149227e0fdc01281ef0152031c07682be88cb496c3aa84f30bb60f8c1f483cf074a1af427a83c708be072436590c30a3e12fc34088a105da1e3c23280a90c2e031c128851d12ae116a28ec7510072172c47992570d7218643c187dd08f610d423483f10f11007e3bd826f0c0e01e490e911f003e45c48df846511260a342d384c90d9603b40f782bf8e9602620cac50b0a121dec35385070ac6496c34e83a50d7a13d436b8f8903864c04304842701fa01e401b812f044e092419e908b057e43d417683c70d9613240ca82e3008e14743dd87f510fe1fdc6cf814110c91fde023813b02da217c69447f59cb61eac4568d748f7738346cb816d1c8514763a880390b96096432f83490af61d121cec09f0a0e3ff20fdc5070d563ff42b1850b0a1213f495a86bd09ea055c1f483e303f60dd412583c703921b2c28f84bf0d021e3c05482b506e32464171c74b08b50ad678a887a83f701e47fc87991089055e355850b0d7a1b5c0e1814b0c1203f41b8812e813f14749c686a7073a0174037855b24b6158c28486bd0f7606fc1f483e30daa027c1e086cb097e132434088a10f1e48ac2329029051a169c2f6409f8d4e01bc2848507074a15041e38843013e4e2c88f902912c5027e2838541271a1a9c062805d00de09bc27a85e1209a07ec11190f10816175c04f80e705a603b43a587f50fde206404c82b505c62572076c1af02ae03b23ddc5630a161af436b8f8903861a44306860b084e03f4097908b0f760f1c36584bf09921a041fe85a70bca0a6404947bb83f63f6a28ec6ab073a031402e806f04de141c2b1855b24b6142c35e84f5029606fc1f487f72436) (ReplayFast.packedGroup 6 0x1a0446888e70a0a03c435582ed1e5a1f1485681c31e120f3c926807b00ff21fc3d54037807a0024138925b0a1614242b1801908ba3d3c27a80370daa06fc0e083e907c601fc94b86a70a12142c7a78099013a0cec1248882813b142c284877b0d4e11747a786bd09ea077c2de81f901ee03ec18982da8133142c284877b0d4e11747a780991dce0cec9118249223d0266137850b0a121dec353869d0d7a077c2de809d049213cc2ed84f501ee0a2404c84c9013e04bc3dd887f0471027e04f88b4813b1424285888280ff1aac27e92b5220a052a01bd25b09ea3e2498086d7213600dc03c814b0d4e0924930833b05960e9c45a8310807b142c00c86bd007a133426583630e1100f62848563001209c492d850b00323d3c35e803d0daa06fc0e083e907c60f241e3807f0d4e1dec05092970139028614c8291066e19f488e847d029102760fa86a71dce0c3c926850908ce1af406488ef0cfa0c0404e84270bda0184203407f9e9e0f1c1e483a50a16142422e86bd0d560d8427e8375063e4ad403c82e911de221c38a82d70e760a4488e815f03f621542918862807b496c28585091e9e1af47c493010dae109c01b80790c1a182405086a7049222dc03f803d0186070c07e9129060a101a050c6d70c1a142c284930100f200dc92d8f4f0d56091c0ab807f007a030a004c2710a16158c00c86bd00de017406d80eb03961a9c9c68009037e03f48948f890dae1a442138ee511fe07741ab907f03fa49342034009839609c4075801901b6496c2b18f4f03860f3c36a83e907c600240718211099a132c2454009a71a1a9c062806f08ba3d3c35e80a1099601d446888e705da002411080a500f72034115825d05120eb471f8e811ba6381403d8ea4851329343748a4284bb36f49b282d520aa26d2115c839133508862878213901a0b2c4a140a18d4e01bc2848f4f0d7a088405280a1207a1c440ef90291e2212fc0fcc0991019077e4218421097e2282050c0a1271a017403786bd09ea109c9c58ee503be0cd40fc821283bf11740ef911d013203da110cf4f042303ec40641cb8a16006435e86ab039606fc36b860b0c1244a41a784bf0982120a0e5c6bd00321aac108827101d6036c02e806f24b6158c0e183e909be41447fc84270396038c17288ef249a07d4109c301080d084628584cd09960d8c16c41cb80de070c1f4925b09be117427a814b844203de4a3845a81d701bc28580191e9e1af40a586a7271a03ac0df91290dae1a448458ee503ba43d41e340eb8d7a00640a5938d121e1a9c06d80c500de496c28485631e9e119c0e186d507d20f8c1e483c7014a0c3c77385ed01d60a2447786171e4e40a2075c09d01d30974898829c813b16a4137869d0d7a133c146809d01d208ac11682291ce103a607b8237046639ba04ec5db01d2027407b80eb0e721c6c8918d6b193a356c0b781ca81d71d943a190b91ce203ac69840f79bfa38dc43e8d86813b0db43b987750e8e3e9c38b9123013a0d0c10882130d5e35f204ecd15013a3262074c5db01ee354c6e38dc101d21d9a07bc36d0eea1de43a0876501ee42e46e780eb1a3903de6e28d4f196203dc6e6414b81b601bc2b1830d037e052a06dc1c101b60c5699c86d6861b1aac02e806f24b63d3c35e814b07d20f8c90d936109be088c7fc83c903ea493405282e70aa509c600c85691ffa182c0708270823b04dc1b587730e3e478c08e80ef1ac10b8e1a183451d3909c64a59052834721ac53741858a422692091c0390ea2172c32f8655110234f47588387091e2c52078c0e31eae018401b409f8cbe0ea418a409999a2197c0c281a28033154404c855b003209c4367886c813303c4353850b0a12141c00c86bd0ac6156c92d809f06920c34485875f05ca43f406386cf04de048c7c481bf07d202647f288d10f8a4ac40f782e30e96399c74b8e271d7a0c646f242e39212241c7294099818e03ec04c412389ea3c4c47f80fb05c5027e2ad8507003209c4283856324b6156c07886a70a16142400c86bd0d9e027c261839d064a16447c4930d0bc63f940e083e907c601e43e280c5099e07bc11881230e950c9604f84c3073a0064367855b0ac603c4353850709ea0c941a082e2873b20444f68371a5ce182489c43418d9e141c2b1925b0d4e142435e81af073a242491281c310fe0f8c47f85ed048608c4091c7510072350c1d885f0813f006436785070ac6496c2ad80f10d4e142c284884306823e24321930d0bc616f42f081ad037e07041f4807922621f1409180c508be25043a5809f1b6e1d9c71343418ab6006427a832502460b8a192d25b0ab63ff40d381ab035a15a487d806f018a082c30592f5044607bc488823192763aca078c50b0d7a1aac0788f89256a090419284bf24ea446c9014221856a1cec1108230864b03c435586bd0a16164416c85b70a12158c42140f18a0e006418680f085b33f941918074843f038c01b40f180321b3c2858509043e1aac125879d0a0e1af427a85630ab6496c2138f5721fa0ba402e82d9098603c41f4901702260c8c42842d985b20b8a10fc5070032087c186c55b04e31b342a0423182e205b46d342218cb203b210fc50700321b3c107c55b00e607ea078c1c3102227b4078853522710536365886c803315441b8820f0031033e067865b106d01ce0d78940808f))) (q (q (ReplayFast.packedGroup 6 0x2aba109d0bf148228841c58aa0842314942978ade841f083c06dc0db05520ab464540db81b6323a107c20502ea083c15482ad1a45083e69382ab1bfd081641e8d89055634620fdc00108e211ac5ba41f989562b12023c0470a4614b453641eba5960a7413188ae83c3000421c842d18f1077e1ad8ac683bb31f42bd8c0083b70f4c513407986ea01e20e7c12d225d073652483d51389072e7718474834717ec812419180020ffc8e48c0318fe2dec5f58f7917a105fe12c82ba82f3191c3ac4173a3da2ac20b0c2b90582185a0abce1d19fa05d46d4414d8c2612120a5c62127761c9a0a4c797083103fe2b080fe828f05d439d40ed81da1b8c3748afc8177058c05d413d8b0a1afa099c6b725b504be09e8366824704cc89140d581aa08e206bc0d71119045e11e81dc821f1b042e7410782e605bc5bc40ff8a024b1497c864481fb24d436f893881ef4434371883e81e313ac0e140ed95d21b6c57540818102058206dc2ab19c5030e32692f724d101b62e4806c814b0b8416f80788143029405080c31af205c46b240c392ce05fc6ab40a1814a02840c1891c814b02946b689671b4902960508e5302da386a048c5d3034501de49c86e3125901b68ee8af080cb03cc0b540398d960f1a01bc49f124d00be00b865f0139005e00b8d6112a237ca00bc01712a205bc653401791d235d200ac6f11c8500260048017099600542668e1122f900562a88017002a132c0a640158012005c07981530d7a0054042811722da49f416c88d100ca156c0b54015801206e400a401f875a0ec44cd4015803e0054284801709861334283800909961af47c486d70c12192c3658681121e00bc78981a1042500be2f385a7065240e200fc0090372005c35586bd02a61b5c30482d8802b002400b81b9002a1a9c28486bd1f121b5c30688ff0d223c4c8c640158986133435e8eed0d56483400a86d7003e46ec150401f8c6e130c0a986810b9a0c8c1bc40158c6e182400a8681065e43aa00bc551003e3d3c00b886c803f005c2a88009059e43842a88017006e154400481b90012005c00f81a110da3e2488985630ab6019c048802f019e0ad420d8181100500be2da864b25b2226200fc551002e007c481908710d9007e00481b91f1206cc00b80770ac6444c0db814d099214cc2179091210e081444c806c802f154400b40198002451444a842d18e5005e004801703721b5c30486bd003249f400f8009014a005c2b181b90ab63e2400c86bd0dae49f43048101084e182c042867f005e1324783816b07fa017405d402f8dae182c7c48f712716493a00fd0f10d0212fc70840198a1600240dc86d70c12158c7c48427014a1a9c0d981a1005e06dc92d855b002e112c35e84f501e2036c8788681097e1b2c00c80ed24c20cd4823824903ba030c00f8039024503b6870829901d7169c9c540db8d7a1b5c30481010c16021407f92610d9a09240f086910b3e21144574047917e29da017cf8926b6011a00bc00903721b5c00b9337005d030e19f88b88177059c184802c805f005c05280090d7a06e436b860902023e2492d86a7089606cc25f84c90d0202ec017824d1e260b9410585a7209a487a017c009014a06e436b80170d7a182425f86810176132428585631f12109c0db925b0ab60684353844b0d3a06cc27a80e70ef60d74073802f020217cc299816b11fa1d5c90e8799044e030c19f87f5130226bc16a86f0818700e44338ceb1c82060429340bb87321b342994017801206e436b86cb2206029435e8609020206840db86a703663e2492d855b0ac6112c27a850b018602ec126820b044601cc47e8ca100723af474b801703b500e601c88bd0ea102ee22580730175030e36b91031f12496c0b383dd00e6211405d8f1305ca3c04442830904bd02ee06380e70ef602ec11840a5814a00240dc925b0ab6030c04286d70c12183435e8ff11f1e142c06d81010d5603c400c816b097e4114842868106f203fc190806f2441036e22380850dae182430686bd1f1e142c87881010d5603c407f832102d648847e08f31019301bc1bc40c3814a00240dc8314814b0024052808503721b5c304855b0d7a030c080927d0a8242440b540c38d96496c7f8850b01e2083a052c009036e02940dc86d70c12158c7c4842724b6156c0d986bd09ea030c25f84c91dda1a04355832105da031c2f9815b0a821b341d28399063e0f0c13780f7005e1d5406489010eaa22cc2c58619028e036c0e380eb01da03f412c825b137a26ec4e18fa10fcd03f68d582bb089e29f2076ca6d14e226e49b4927881d7291c51e8a41147e076451d40db8e8a270412c8a4281931aac1b08751007223cc32a85cb0cb2073412c858b0d160e3c8d587830f023be43f0876b0636166418e81eb07e211a40838788818700240dc86d70d963fc430485631f12109c92d855b014a06cc35e84f500e6083c06185d101ed030e1498f61018643c4208839900cd030e0618e671cf63b3476b8de51da2342c6db842d0d41030e3a588f30cb2257c08740a5834200262a88008814306444b381791bd5027e1488616813b0d547f54099856a1cec076816d039d01ee8908568807b19f433d85528033384436b40098032002401bcf4f10d9002692d850b0a12006422e8f4f0d7a09c4004803d006e133426584c306c64d3c245839d05b2) (ReplayFast.packedGroup 6 0x2cbc2b18b110962236c1f183030bbe09b4105908505ce04f49698b3a80af2abc08c808300d2158c2ad83e300ae410c0f183e10c361acc13c822113822a645468aa914fe26442c682530455015e03485630ab6015c0f1861b0d52088454c8a8d0b7e072a0f1c1d100d1072e0e587d10de61fa441290250409072e2588511264e1804502826b145d046604180690ac6156c1f186bd0606177c136820b1fe61a040ad82e7042a04f413c81cb167a2c8c59889dd162a046420a86b708a61f443d687e920da124c8648f59055e194c96041cb80d2020c1f183031fe609b435e85df0d020b9c10a820b027a015c2b1855b20f2186c11089c113ea2a645468aa914fe40942c68697082a208c2d6844c827b08640d9835e81072abc09e828b155a1b94041413d948604f492d8068827b08e4145806903c60aec2b181cb02790aee02b907884730a2c034925b155e08e45218a99044227d44e082f102be1df4979428b8ab601a213cc6350c5e2762034c069125909ae34d846e8457114c7aa932682332c8c5988b57162903de207915280d301a407b908703e503de55581f300d242444fa80f71e9e2a3454c84b113220ecc53781190a5210cc32c87d10fc2166c3df8aa684170f6c18185df1fe60b5a102ca0921922812034c069148508062588173100906c6178868502e501a6034814682e71ae4301411d82be2d5a052c4b1261d01a60f9902d03e601a40b986cb0a3e14dc08e403980721b3a034c1f300ae3d3c83c86a90d5a16fc1b98f4d15621ae444e8a8d13ea29bc54c869305e21144294815f096206c428c87c307ca1f443e7825104aa1fa40da8991154e01a42d08aa9014a205a0f5c2071eb107461f18f88833f158c5884089815e3c1c88e847d0112120a041ca61165e057c0cf40578106015a0e5c9c107a2288a0cfcb2116862984597868d0d060ec429584b10396282c0cf851315ce1bcc41284f10cce2cdc77389a6839712c429583b105e21df40e8907a80af015c0a3caad25f22aaa09eca7f15322a3452189c108a612c41454057810624b402b8ab082332a640a38a8c81b7470c5fa408f87aa072c404405783e640b40f98f4f01b607cc07b850b011e015c1ef909103d5015e35d8057023204f40f5d08715562a645468a6f138226444fa84b1260e4b8c219413d87b20e5489487a482330efc85540db83e63d3c07b808f00ae13d454c80db14de07ac29481190f4a0f9409e41eb95322a345218f511381029606080a4811f023c49641b1951a270434981b083c72abc1d88a42811f2aac0478ab0814b1934052907681af14fc956408f83e640b454681f301ee1594284850b036e06e40ad805709ea1a4c0478f4f1532290c53784b12122421c30e852908a24a6c4c8927d13ea1f443e787d5012e4cfc3f087a10f721cc40cc8479032e196406b84e302760fbc0e9859b08061e4439c408f8d2618c435d815b1e9e227454c8a6f0962207c228930f13821f443ea864d1f0e023c24c80a51321023e1c2808f059a05ac3088100836311d4771838c81b72a345588a9914de1a4c25880db0865051e5378763132104f65468ab11532290c0b987d2823b2a345588a990fa6290a06dd0111039033e102818101b5015e88080831ffa037487d914f00ae1a9c0d080f70aca23c40f98aab0d76047448780ce823b1b3c26580cf819e24b207bcf4d03e5015e0d68056800b032c002409181222aaa074c4150fc5015e02b808380122aaa02bc05700f71b340f94057a29e06ac02b82c7061a01ec0d081a71ffa43ec037813d059e06c426584bf010614dc2b28f5f0c9a030c83b83c3225e3c643554083858e01342a982c703c6020c8428f411eb9020e0f183c9078e0bec0414057862a0c3428f807b229e0e940d081ab034e051c2b288f11ffa43ec037805d027a0b3c34e84c9097e08ac49683190d0203dc0748f2f06ba082c15d8057078610ac2d9820103d503a639b80e9168a0c5c59740f780ba424413582fd06160e5c3918577271503a695280f70cbe03a475b8ddb067e09e408e4319819e2aaa18bcb210fa629820a3c30d00f614dc0f940cf8836051c067431589960c32189c8f10ac90c46597852915cd0c3603d86cb03e50c2680e877b0d5501ee2ad8ffd21f60b3c18480b9099201ec2a043098ab6158c00484f51f1215a4881896516422cbc5888b3b15ce1a5c20a85290fc5077e43681de860b024416fca83093a29ca16bd08506060b5a16dc67b1f96000216cc00107fe2cfa16bc5a507450b2e44b8ab526ae2b12160c67d0cf61c120fec24703f90ad62bc82b485770c141ac41f9a58a07e215cc5751b910ad62ba8df2855715ec712408590564b82032c08500c906160c282ab07720ec44c242ab93520eb4531418592d2248c47c415d933e06140ae429d877225ea149c67b09a1002e258800a85231b8c548428d904214bc2928a6c84371ae410d4271a16a42dc4be425b8dc627e2126c25b049909be1d489ee84bf097c507407986ee01e2131c317126e266c1d989fc803f098c00f898307722932131c92111ea0ebc49b425f8ade15cc2b58e6484bb1f34985425b8ad615cc72840079f56001c515424d9d8e15e4729423d8d2a287a110c221125908e65578a43075627d2118ca232642290a0a6c14d22421d62115c54109924b92111ca4902be2a7a110ca990a56)) (q (ReplayFast.packedGroup 6 0x138428c87a90fca056c03580be81f309e41ec40858d2609b42588029000e01f41ef82670d6e03e454393270f9e0f341cf89fd023a3fec17681b5010a29dc56380bb90ea02ec2048ab8810b27f499387d10f5a1f3c34984b10d6e0212082caf70dbe2bea07cc693096203e41ca86b70d822a1c229863d264e1f443e789fd023a1eb43f48ac71176021453b80bf0c8e41d41478217099d02fe5608d6f228d021656381a9082635bc76d81bb145607c455c407d805209b4003806900fa2b3c0428a95139214a42588693150e02fc4ea8a77158e266c129811d08a61a4c35b850720f20414099930b207a20bc23d8ab8817f114c821929d079e056c12e4085952a12c43498a87264e15243e787b9079e1a4c0828205023901f60148acf00522a54136802913aa001c034807d010a2a1c2298dbd05ca2b1c258826313920f3435b8c31017e266c3e8848702fa1462042ca87023a2b1c130852909621adc4fe887514ee08e455c808502471a4c3e781b505de28ac13c9280810b2724229852909621adc28c815b2502048c082808482471a4c09989fd14ee28ac81e826a80fb09b401489d50d6e01f40918453264e1f446de82e5158e02fe1e687531392098c4cd820b017e30c4139412380522a1a03ec69304da12c401489d5000e01a41308a870a92047403e9281020b27241eb8a2a80fb4c9c3e884530d2612c42a486b713922b1c03e827914ed01f63eb87ad0f42127c220861d092a0ffc15682b10cc211ec2df8eed157100a6136800700d208f41578029152e2a2499d87d10de61e84412936d24f60e9429584f107be410c295899d15762b247b18a790a0e0412014c029000e0bf493f852b24f60e940ad88050de6209427882bb0faa1cc43e887a10db601a49a58ab50a0e01f4082c53909b101f600383df2086265c31480690a0e22c417e927f02ce056c93d83a5061e14ac539927d012e3f7c84a8199032e12841ff81050276074c35684d50e6a06dc0d9832b05ce12dc38b81e50852048c03e423d84da001c157823d05162a5c4e58a8926761bcc412828313390a2e9928006847b14ac1458a7b047a26f44c682b30507114c29586b70c523bdc14186650fa23c2a159c4530d6e208c40d87cb0a2219bc159898c847b098482183bb253a3d4c1e7815b22ca1bcc418823d26150a2e29586b709621a4c36c86db0576114c99d85490fa21f3c37983cf0f72209482182d7138e0a2c4cc42d7879e1a4c10289c507ae0a2c4c042af80d209b41578a9713fe14ac1db868915124cec79c86f3104a417c812936d0c360fcc4d58af911da08e2157c26d000e01a4014852b0d6e12c434982bb2676152437983cf0db64d2c41289f91eb6417c1578a73132e0bb4130827907450aee36d8a82856718a477e419f882a067a157c8250d1240942fa8674851718a4141cef70cc63bf2136c06904da151c55142798a72141c7fa426d80d24c5403486db0a8e2a7a058c6b70c7202c2135c4e1157101ae93f864700d508e628385391dca103c21e42218c8e0b3210dc25525521d3c3e58ef91051029630f825502be02942948451012e194210cc4510e260eb409e421585aa26f2105c61f05aa094c1414205a0f244bc27a84e4811f0ea40474007800e07ae7a5806883c74c1c7b48f62811f1a34047413d8cc604f20e8c54f00d107364518b5283970ea41d6897e800f01a42a7800680f301e4356412990e204a2058c4150b1a12c4785849704561f4405882510fd207ac16841b187a628820cfcf5902e70acc836413d8cde19a433881730a2d04ce51584ed1581001e0348551000e2a5c0038a950052001e0998acf00d2001c0998ac90c361624359854715122b0c2c68697082a2a94295933b045616b43e8413382662b1c0348007026629342c4854702322b041538a8715461f4422987ad0fd2451a099d34b000e01a42a386db1506141c54f933b0fa22af43f490670d51001e0038a97152a00a636d8a90800f01a40038acf26da4d445448547154a14ac99d86f3104a141c27886a90bc22aea003c0690052001c08ec86f158d001e52685470a0e4d1435485e10d264c4455181191572001c25887cf06de086c4fe4119950e0474551402980521b6c5244029a69601a401483b10a0e151c36d9079153e088c51384b10a560bd41e9812a8053151c01482f507a6415436d8a9e8053151c36d8a2713f2088c54f802905e2073426940298a0e43cc76d934500520fec81a8f42811f12c40af81b10239020e1d4808e80d324b402bc06900ae04642ad83e307c2158c8488f890d96147c54c86b7155629fc55489c11322020c229861f04a64b043e841198232158c0344119951a01a4099828b24b60462099ca8d00d204f41f3855b15322aac5218a7f15522704258827902be114c20a82590a321f443d687e90266124c32990c8827b2a34034856300d2156c09e83e907d6046209ecf8900d104665218a9914fe288c4e0815f0962114c97487f881072a349938a7e80af01a4041855b00ae2ab408c8b2116862cbc0e88b3b033e14ac08dc4b10d1a105478587e30fa21fa434f90c8823321b402bc08300d2158c34e855b07c6015c46c88d716422d0c5978b11096214ac22993270fa21f3c3d687e90f720464519869b1f122cec31c84151eb243243f184970926139c117843f019a046c7ce41198ab6) (ReplayFast.packedGroup 6 0xdec28082518d52093c8b9812709663d3c20b81090a0508f6014854b047315840f9422986f605448b993628427473c109421184622ab2103d0d5040e42fa105c0291cb2080a103c6e11542266453a91651e8e3bd2102cf4f2529080e01485610a96051e0fc8146840345341cd411da6da4d2c08e41df90da077c55541a58ac2435a0bfc17f034907c62bd85791a1205bc15540059bba351c75c8e93000a3aaa0f4c0170aea15ec0d241e58af615e40b68e24815b3d3c056405381c6014a0f1cbdf178a316c0f48c5680a7014c94c40cf819e34aa0e8ce2d1c6a08a471741819d5a352475d8ddf000a3a52093c12d024e0de20bfc17f195205bc6b1417f830205b4662415582aa379a060c0c11cca10dc72e40c1887610d472f40838182020c0bf419d9ca2067470c41cb94462ac454c934914fd05e62c881788377386467c81751b4506a68ea8bf4833b05bc67c41679c2e36840ba8cf682ab05dc6b4414d82f6335a091c2d90299043e28084b30702059c0874091860a024208cc211062103e6038932280a7038c029911c81ef01bc37e40c99b1e33a40ba8e048163441c0aa80c8811f01740ce407da54e3cda035cf8b23a500a605f802900fa2a440358a7b01622a2c4f885250246496c4de808f131a078c7a78a6a811f42443668a3f074a0bc408c407d817e03dc07c807d037627cc22981a90fa21f3c3d6876d011e496c4d6864113f2128c00484930d5a104c20a836113ee190c7c492e70b7a0f3c1f189e3040e27a434d82f5068d023e4fd86eb13f101f607c80bf01ee00a403581bb011e3d3c2b3807d07c6424436b8f89060a18b40e584b108a606a437f81e480fb0a3492d80b90ace0c140e886b7096206a43e887cf0faa1fa47c3820109ea1aa42df90c903e2190c7c485e125ce0f3c82c8a1300fa2912100c1a90f961f643ea8f870fa21e8422986250afa07c47c483cf0372416451d8a490c3a11dc004816f0f4507c65238a7113860ea417887a683a3290454f8a6d137e1ae41d486330012113c12c86a90c4e2a742f08f8915360f3c23d87831011023e0dd80f9017e03dc2b3806b011e0f8c0e8830503e229d455081d91f122afa0f8c4f70dd63e2454f8625157907b60ec8a7483cb29c44ca849d267d07467a78028811f06ec07c80bf01ee00a47a7828d011e1bac5258a7515420ea40ec81d0811f023c54f41d194962a8455f82f10962057c7c483cf0255023e524808f158906ee2ad80f9817e159c035856501f200a401cc537007103e607b80bf005201ac7a680f91e9e06ea0e5ca6d131e205454e41bb8ace0c1484886e3153e29cc3b1899681f33d3455280f903521f443d08ef5265106d637090be81ef06d403589ef017e00a492d89bb0ab629f42588f4f14d21ff43ea8f87037628f413780f6837742444c5879f150506d605f812380d602c42b3856481633d34014c0b113fa01ac01480b10dd227e208cc15f23a63e2c97940b181622a5403580290dd22a4207bc2590bf102c60358029037603dc0e581b511c22934178855b02462a8c08c931109621f540958f87079e4bcc1c78f89139217ec560864b016106d61f1855b1f12048c5518d6f15821a5c0da41cb837603dc03580290a621ba40e8855b03960f3c54f933b0faa3e1c82c8a4883a30f8c2ad81cb9f121b5c54f8abd0c5a068e34b81a2837701ac543806b00521ba454141b58c72065a0d4c525264d068e20a819681ef01ac07b8028832f114c99387e30fa215d489d406b8ac601aa04bc3ad04aa025c315872c82ff0ec414e406b83a201ac0fc4133a16a09c44f44129a6ca2a7a092c63502fd048e2988525154501ae0358f4f0245030604181cb13d5020e1d983a9076e261a035c06b03a20a44091855900d6074412d8129010642d43718a49153e265c0998a7281071a4c14686e3149222c454f822314e60ea417880830fa6080419889c5079e0f4c3458251018219343479143059a289c55a846108c60b842f285a1024a08fa094c06b03a2048c2ac825b212204a454f899714e60ecc3fe862b012e11443e887a10ea642541ff8197138a3d7c10182d322b209fc0f685a71569065e1d986b50c7e094c3118ee1226a2ad2099c2f10f3504a637181d08247074407bc56703e501ae0e88559154a01ac07b899d152e12c4564879f01f33d3c53c406b81f2048c52789ff05e20ea435c8a970d7600440e88ac90ab22a9429284b102be04ac352918f079e20043e887cf0faa1e847c3838f25e617ec2ff860513960304893854314f20b4c25284730cc20ffc2df8eed157601ac2e081291585048e07c81d126a22b3c52789ff152e14c41788559154a057c8c7877d0de60e3c41281a281f342440e880f78ace2b3205fc1eb010902b6056932f015d02ee9498171030e32f2042c0690a9e00a2035ca2d0d3601aa03ec69b03e101ae4ff81f1157500a6034855100522b3c03e800704da00a40358a9505fa49fc0b3815b07be410c133839509621a4c54384530c7a14643e887cf0f5a1fa43dc811d158e21d405f864720761784941904503ca0b9a035c029152a00a4136800700fa0f7c13386b700d212c434980850a5201ac1e6839f1ff645540ad82ed150e114c53b85190f9e27f40da80f701762d32035c529150e29dc08e8ac701f218f422986930962099c35b89fd10ea08e45158ab90246)))) (q (q (q (ReplayFast.packedGroup 6 0x4b62a8801081a30d4406840458f5e0112079c1430ec22ffa06ec001086a10dc63d40db8d5a036c196813e80cb019449940db8d5245ac35691730bbe4dcc1e140658db624da02cc065025a016406d86ab271a3ff206dc05900ca04b48a78501004200041ff80db0c1e12142c8859326861654353836f22ba06547fe8abd01ba4f34478809081b70164032812d21f50166032850100b1026600083ff01e6132c06d40598b22164c03293430132016409685950d56008402b832d0e161b348ae810b80e2041e0f98009157901c603893cc813301942808065025a182404c810b122606e428d81b70dae0c4a04cc12d00ca182404c81b7037223c42e3800107fe146c0b280db86c645b204cc12d00ae0194274818f01b6008402c85910b2a1aac38587f122ba026455e80718af64f1202cc065025a00041ff86090c1e01c40a2805700b2132c24281070d9604840dc88f10dae15940b481dd03f614c4465414580ca1a9c72c4059825a0084032807100020ffc30780570996044c365836300b245b447884b50aca06bc00482df18f901c6032867d0b1e164401086871da90196356807100c902b65f68bf516ca1d2460140658d5a0b6c05680650cee48340a282c0829b05545ff4145825a1b3416c853280cb19dc8b485ef0582146c9928064815b1ab416d80ad02620cb401040ad85b602b40968e610472015a056c1c9015a0cb43664071828a01c49db86a8828b04b48834143828a050c5f9404597fe04e45dc4043808a010c5de412d829a15fc096414d800e184433e86ad027e0534906820082ab2ddc0c38c58829b1ab409f81510d52093c0a680070c2219f41d0832d1e960f348b9856d07b24e34174414d8a0e04fc078814d22de161c29c91be829b1ab4354813f000e03c4308867d0742161c196938d232504fe00083ff2785036e06d91c317a605dc5cf4131a3aa06a45b2817b17a5041e0838b65180205f45e940078ace152c003412d8cee141c16040f18cf619f433b85810b061c1205ac3ad0435029e26580b081272ab446985c311a9011e04981a70126029c0a780b5008e024c01080a70342023c0d581130a69029e023858f012619f42ca8021014e129c07840a78cf619f433b81a1014d03c619b8299249207fa053c08f0356154a049c047028e029c304813e8027004c0de8092814f03c402381df028e182433d867d0ac24b9c02b93872036029a078c04703be07240a380f1024f496c17240f1808e03c42c785910bd2000401a83ff059630fc6268bd1180608dc8e491870f8d046e031806124ed041e0838be903122d8a078c0f117e604dc5dc40f1826a05045e0404784ba046c02385630ab6049c02b81ad00420c3c078411b83f2015a023c127008e1aec7dc4047808e15542af8561024e00840ef83bd0d96147c1b48f4f02a9011e093804700ae0704010830f028e156c2b180f19f12077c7a78162808f0534093802102ce06fc02380f1026213bc2b0855f0aaa04b4340832707923d3c7b7851f02a9011e0238f4f03bd011e02b8167037e049c010830f028e156c2b18f8902c6011c08d416782de05340e181271e9e059a0b7c14d0386049c01081470ac6158436a805702e24b5c0b74171864e243c34084c704bd05be00b857502fe030416f4155842205540da821282cf0f241f190d6826313bc822411b9f1204c43738a8715462a5408d8ac0829b051c2b08147029a146c0938021061e077c7a781b90ac6015c7c4816382621bac53989970aae025c54f4155840e08420a6c6cb03bd04ce17d912882632a845498abf03da2a12093c0210782077a087c6d7028d02ee05d929082172c940c64109856a1e8a006c65b001903de2228c52816302c472781f1056a15d40a640cf9c3e33fc0ba8daa819303240aa817103063562064ce3f1b1e05b470240c181fe0022058c19d0e06061c0b88cc481072ffc5f3816f16ed01ee57b934b15f100a615682a9019d0086014807b0eba082c1bd80211e36043a03fce450aea390a03dc109078600a42a5856100f501be6cc85791ad1008601482030a0200a4105820300de1b0403f875d0212157c010825107990086014820b040601bc360807f0eba00842a580b101f501fe0a8879526c501be10180290a02008408480290a96082c03783c3026603ec0dd93bd0192059c32f8575155501be01482030a961584105815126c61e5435d81f2804300a42a5820b094e00a40378501005201bc0108109240e157c2a585550ac2082c26d81630d821d7404180f70d523c1c057824f22e6008c36686cb024e04c40fe851f0902070c0e283cf07260f7c36992a109e601fc0f184af0396042c0f280c103a23ddc39288070572372a0f1c50326aa1a02041c029004204241e6854b0aaa020a0b1c10925f6008408480290a9615541e58083814208a42a0406f8212082c129808302b20e0c0378f4f015d020e014820b010604b41bd40a78d76398434040838052082c084802104a6481c0e186bb09663d3c16d80af06960dfa010c1090052082c26d89ed1ffe054405680a7004248c41c1850126c61e5436083cb0106393c0f1410f82c6043c20b42298966452a084c0290452157c12d823d0406140435484b31e9e105c084828084bb15840a3425b8416054411e86bb03923f92129c029034b152c0d242298052157c105823d0452) (ReplayFast.packedGroup 6 0x73201ec587001b00f4021808f0019010e006805d0036010c0e48f07008a00f4006805f00ba0184031800f0c2219f4023813104020162022c049009e1f24007811b0b1e1644430885710b2011442740598a360072021c043007b14ec01e40458b86043201ec00d0afe00f4007855110e500f60cd800f0236013c025858f0b22233c46f88e505861372006c00d0d9a0112006c059001a1824308807101ca45e479b81a10b62053c8cd803d052e01f2038c00f00b202ac0689383001a011c05e800112e6300c63f8c19189a461c0a0823300e102ae006800f008e02f402c800112e602ac6018c7f16f6461c16c846d127d02ae00088c1247e4e0c00789730fe22ed46018c7f17d630645cc8c4d050e010411982dc810700844964059808a003405e80590d9901c6429889480b3003c304804712e6016460181ad021d01660078973032a461c4b24045801a010e00781de80330b64007800118fe2dec2368013a6960412006c57f0a761604006808305b606cc009400d81060b640388567001e000416d800d00324e0402280bd12e6010c63f8b7b183209ec23688f6808b00349c08045001e05348cb8001015a010c0c38b7516f62d9c11a835280870b64007800107fe163c2c8939f00b2317c0368aee80330034022805101ba003c00080350c2219f42c88595054246ec7318043015602f47d2801912e63e7464140ab8086011402880dd000200d40a680bd1f4a00647ce400d808a014406e800f000200d4308858f0b220a7c05585e92376065405685d902aa0454006885b2289003600785910b1e17a40a68187001a2dea05ec00f232d020e03882db22de003c06c86110cfa0e8400340718ace003c03882db017a034407980830242031c0d99383231616c402180dd001e000401a858f0b2217a47d28fd7158a3e7463d86591905020e038808281b3154400889370db224d2041c2db017a003c06880132706159c2c785910bd23e9404140138c1e18440094083801e16442c785e901e60374000803500a2462c2d880431fae3e740c8808312e5034612590c6817b02ac196814280e30b6c29c80708157003c2c785910bd206548d34071801e163c2c883070bd206545628fa5065a46a48c9400f801e141c05e400f8d5a0a4c03886a92772003a038c581001d00f633b81ab034e00f202cc0011816165c62f4019803208ec1178c1c803331341168c2c801f01c43af817101b61a9c00791bb00321b3402c880d01a1003e02d80710b1e165400c867d001e0ce414a800107fe183c24280710b2a0064007859106de457406d86cd0d4e056400083ff0b26059405580df11e2105c2118091279a041a055c50901b5003e02d800f015601c4125800107fe183c8a882ea815701c4868801901b61b3412581590542405c06c8f56801f01c412580db02b200041ff867b001e3f4c28480df015601c486880db0d4e006405688f10d9a03b4048810b18a902ae07180aa801f036c038824b02b2006486882a101c6181c33e84f90d9a1a9c2c785910a12087c11f88a5115604fc0078c5e81b30f9c0b281f280e301c400083ff02d20d8a068c58f12da040c4b24071825a05c4308801900e2036435591bb0536036c0a986cd0cfa16442c981950a0214249a180d11efe0e840b181dd0ae605749d28bec82c700040c28ae718ba11ac62a40d1832a18448dd829b024217bc073816309fa07740684163832a07ec056857315cd04b60bb8070821700042c78b75230a1d248c340ed8b1e27d45578aa71fb2264206cc17100b2036c00c86cd00e21a9c26581530cfa163c2c8859301b23b5480f8249066614049a181630f2605f40398f1d1efd01c607681950d56006400083ff0c2219f42c7817100e20a7c09687f3067217640b7857b02aa09d4081899280e3036c280817101b603b4355819500321b3402c85910b264d0c03891f11e0a042c4b240718b22164c06d934302e203b435580190c220a6c93e807081db006436680db00020ffc33d867d0d4e0cd40ba91e913f23f4c20b800903e500660b88169003203b406d81530a0218240c186ab057e483480b8f7f0a12037c47892e70ac9060e2c880db0032163c9b7417d9802305c62581dd0789058e000842d086a31ca076c16900b50066076801902d200041ff836302e2183c36586ab00b648340be40ed803205c40b491a302d2321400083ff0b1e1aac0ee816326f22cda00cc0d902d200041ff836302e216442c980db0a024d0c02c858f0d4e1b2c76a9171203e089c3c9805b0032060c0fd80ed0ae615bc5fe40ed95ce030407641838c1e45bc0becf7f03dd00660ee8001006a30046258141003105de26580da82eb163c2c882491da905c628380da82d305940b4416f80020ffc2c78ae721264eb20b4c0db017b016405e893282cf01dc499410380020ffc81191850b2e461a068c00107fe163c2c88ae716762cdc9d693cd0b2e11b45bd40bd818201da038c0db0d4e182402c867b0cee16442ca819512ca25c442e807127360d94120928f01a202f408141658afe036a056c2a10002163c056416380020ffc33d86770b1e091c195834c82ab00042c78b6f181609dc62f414590d222c20a1c61105e61c8206dce6101b60164496412d80020ffc2ca824724d9036602a8bfd01b22fc206dc0db0d9a0164032812c827f221c43b83ab1175)) (q (ReplayFast.packedGroup 6 0x142005c129221a002c01e401180224522036c64d00d903d62638044810b162c025407184d2021403882cc81e70cbc81540f18ffe1982072c6e91265026604c82e48153020c0a340a59492076c56440738d761af40f9403d807a2a42036c07300d90226300813c80ef054c052404d8aa2020a000c6790001012e35b822a806f40fc044401f806e0e1400f4037806e012c02680770c6a18c40098633139600f42ae89ba80ef00dc025804d138a18fc320910d0ac62a0a025c52908a2057c09e80a9132e04944bc4037927a24ca001c0030032000c2a8880c8007000c07e85510ff5000e3658003009624b2001c9270ace000c49780770ace030435485bf0bc224c43f388268007159c28f8927089e18cc01b861d01ca030435485bf0a6e24ac35b80f10fa21e843d687d708ee3fdc330800308f503c62b0883281cb159c03b404f809e249a056c6b708a602b2071c0db0d5903761448a48817702ec2a883eb0ac63e24523855b010629040ec8a3c8177158451f40b38f32008200dc01b01b901e600d8078813b006c203409380360442047c01b0979018e00d85dc80c3006c2eb405f8036481202ec01b097500b600d82e6803b00b400dc08f10960084059805d0036018400e81b900be0ba407886bd01ca1e64783814501760274023832d01261ab202fc01d01660fac071401d81e602cc02f805d00c2018c980801d0ab6038a079c84b004202cc84380e4811f02cc04740f18166038a076c6150935038e07188b0811b11fc04640e5908a22c2071c8c30dc6227206fc6990df103762eb805080930964024406d80da00ea06dc50100110136294804c81b30c9c02840d1861e0082063c065257500360af800d03ce19ac33986f30a2a18142fe8786817b057c292918e815f1a6405740b3800e212a057c63b041a16ba041c56100d1012634b804880fb157c2a580af00fa2ab42aa8561010602cc553858b125a29fc2298aab260600840af80bd03e61e644c883ad0b7502ce2a592fc81072a649818aad010602f4496815f03e61b2c36686bb205a147c72c831f016612bc95e812b105619b205ec3cf039e47aa057c54b0ac22ac203ec0af0ac2152c35d892d070a008403e8230815f1a740d24049882a163435c84b108a6202c90a873d0f5205cc2fb401fa05a007a003c021000e421c02440ad8c661bda055c1b11481012e29d804a8153187431589968003000409940538002014a052c001080902260008088813f000498c409b800244da04cc00102c1024e000890e811b000404f408780021d32042c001011901f6000836880eb000403a407b800241ca039c00124bd01c600082c480db000404340658002040202dc0012145016600080f480ab000430b405180021a02027c415126101360af8218809701242a880188093159c2a58084808b00040a890270d01010e42081f4807f0f8447d403d842a263201ac24312c10066032893880270eb405240119dd20c22007c13908610036292871c80030034365800d0022003c024800107fe183c33d8363249601ca008c0f1001f0034007800107fe163c2c8859500220064030804d009e046c0098c01278a300c46a88dd163207fc0e488eb0a622162009c019001e163c2c8803d0026215c43085c310b1004e00c804d001e046c00083ff001a004433b82c103ee136c01a803d0b22163c04980130912026c233804b00a2013c0c581c7008e03da009c05d009e013400d80010b22004c054852f08e22da45b985ab10b100f600c804b00a2003c08d804f009a003400083ff17a231e409a803d08ce122404d8444807b006400780110cee003416081f709b600d408d805d003600040548b7b007a11c44264035801e046c02781e100960144026803f001a000401a8bcf185631dc6428135045e0fbc2d581490ddd0066006800107fe0d8c00c403d801e062c0c4804716dd006602a804300320044007805903f6011401e805b16ca064c0238bf480b715c40c48b7480b3003402d800f22de3dfc03981c9015e0b3c07f811912e50156021801100aa02f46014055801a000405e85c518fe11ac2b8893e8087003400083ff06c6003400c805b001a31f405e8c851802004400780010b1e164402c84e918ee015424e846d16f2026491280430f92253c4a985c31299015600083ef001a31f4642843900aa003c2c7859100da10043c6878b0f621c1c254848f172e06dc9128be903aa2de202cc00d190a003c3804045801e2ab42c7859115c6170c5724043801a003c0238208807b13ec0078944803300341494013801e163c2c888c9118e170c4624011801a1b2c01e85910b26004427f9342802302f4024800d00020ffc1b1801118062ff4235800f0b22163c0368aef05862bca008c055017a0124006800107fe0d8c01e800f0cf6163c2c8859300e213fc82b8019002207ec235830718fe010c62a401180020ffc8e4800d06c613d42b3800f0b22004c008854d00122b540228adf15e6189456d4019801a00041ff8363001e163c2c885451efe01640088099003207ec0364071817a00041ff91c9009200341b18567001e163c2c88195008a0b2c63f4045801e00042c7859108d601145778af30f660b0c3c586fb18f10166006800107fe0d8c00785451efe02640fd807a8093003405e8c85001e163c2c882ca808b11ac25640438d8e) (ReplayFast.packedGroup 6 0x15d4754400f8c9a030c16680710ed2099420e801c8017000406880b900063d2c034802f00723d34886800b0dc6088a002c03f00023d2c00181a701a206b489780b91e9a15940d581a100d2492401c934101f21aec00a90a92462038481f8013004a008c036910700b63d040a58005001e04a4292853f0301003e7038dd51b223a0c69c8ea71d523a74018822d05c60334007401580023d2c00181ad034201a400a80290aea055a014c03f00023d2c0d380d1035a44bc05c8f4d0aca06ac924803926821aec0a5801f8c9a030c16680710ed2099420e802d0035005601f80011e96000c0d380d1035a44bc05c8f4d0aca06ac0d0924900724d04067814b058e030c8ad87688027038401b40019e963d3400080130d96147c2b181b90ac23e2400a84f501822a445418a9f01d22af200ac03f00023d3400181b301a206e4897801324b644247c482250d9a1aec032816b011600e47a582e5018e039c04186ad0d521c641bb920d0126048c01980150b3a00a400f80ba8067004c2b180908027004c365402f9e9a0a32009c0130d99005e35d80450d59004e00080130996034490686ac8027000401c80130a7e49f2009c6cd002e00bc28f803f097e027c00980011e9a1aec032803302d5004e009800102b6000c01c8f4d05ca052c1f6800b04ad00ce7a68f4b0d7601b42b2402f802e004c0688f4d0002019c884803f00723d2c83c80ab036e06e42b28719029600bc32680330d620cdc01a92ff247203b412240338c9a00fc1ba915d0ed20b440598615084a4e8a017c0011e9a1aec0bc4017807e1b3406f80d0802703447a5800300ae00fc35d850100f602ac3664001802600040178f4b0006013c041803905ca192c00b86bb0d96132c02980b0805f004c000802f002e000c07580a70d9500be0098001002e00fc0f5915f005d005e01f8003007203ec069931e800300040548f4b007e000c06f805680033d2c00180470d9600ec01980391e96004c17285eb007e000c7a686bb01d601042808f4f097e005c04880af0002018c04c87a4808303ac0f48002807700e40938012806700fc19680331e96011c00140338d96132c356402f896602ba009c033002600fc00180fd007600bc02080db0d5a012c196806f02da01fa025c6cb00061aec07a80c88083379c2bc8e0f0ac20022017c03300761b8c00980031e9a2a94527815f005d00ee3658013000600e47a68f4b1322290c54c80b50a7e29ba019c01300063d347a58223155600be6f3857b1c19004e01780fd0072000c01f8f4b0082004c4c88983010a057c4ce80db0211004e01c8013005e010432b865f0c9e481c06a82d5006600ea020c0391e9a3d2c065403380060eb412a80fd0d3a00e4365851f240e02540af80890e7637cc69480330f061e143a987df0e5e0a1422b8453033202dc09d870f1f621ddc399812f1c2a1a9c08481d28067010400183ad02be022412a8095071e19cc17c82f70d92115c2298455016e144c38787d10dda1d4c0198284805f00e40018f4d1e96025c524401380aa1b34001809b002613d4025802e819704a454c925b019502f601c899d1d1e28b2025c0fd227a00fa009c0fd007e000c009913d02fd004e32b864f074a1b2c28f800300723d347a580c101fe01a4371899d154a2a5c12a815f0112012c0098a888137000c01c8f4d1e96025e4cb8a9f1556025c7a78a72803f00e47a68129003e167202ac0391306292416a803b936a3d2c5248a430dc6496c52740138006057c12a803f00721aec8868a970076193405e80130faa29e47c384590fb601545168265005a026a054cf4b015100de01c86bb006d03ae01c820481bf1aec72c84b3007903460018f4b020100fe0108003807e24e44998f4f0ac6000a065c6e31549023e1e786d11522023c05240b3a4d600e601c80b30f322432057c6bb00a102467a5809081570c7c35640858dc61e644cb408181562a92024c6e90dba2b24008c0110dd2289c2b183d1150601244fc90810f0a1bcc2b0855b15222a7c291932680931ba4008835b0ac62a0c3208a2704b201242b0855b15222a7c34d8523264e065c3ea84131f0e168c7f08ab50d8a0212024c30f0dd200441ad82a50ac62a0c3208a2707a20bd412c86b3157a03dc34c80490b7e1aac1b0834709721dbc362875b0fd24b0415b849101bd01261e882f50dce096431d877120c23ea4057820d1fde04dc11b836d01de1f943f687730efe1bd47d8871f0e523f8415b811f0762032c862870d0101004637485670d8607cc00889f90d120bc41d580d1153e158c1f492e70ac22a0c7c4862d1522012455e40d18d86159c2ad81f280230d6c83c870b06de0bec361856703e60dc41f492e7200e3e240088117098203aa027cf4b028d00e618780211e9600e40b3403f9e960b2201cc03f00721b2c28f80d1124224ac178856324b6249c47d8259205a013c3e887d50f5a1fa47c38389079e3e242b08931033e24a2027c563105a249a01cc03f061e00e201fc30f1e96008404183e30ab6158c49589270ac200fc4998f89125218d4251804f020624c2056c633015a03c2001c003124903a634b80e8820b128c081c697032e15ac31240fd82061bac07e80a88207040c0a380fd9e9603f2081c0fd0aa224d4080c0470d9903f60ef8551023902ee05d89b481ef402c513403d863e))) (q (q (ReplayFast.packedGroup 5 0x6c251800e80373e2400d86d70c5a007c014c55b0015007e20a8102801b156c03085610dae192431687eb1f121544026800d003a00d484581b3225e0084020801e803b006c19e86990016012c00a80130f7a014a006c029148e0034018801d082a0412030c5610dae19243168f89009a156c3748a9f15062a4455e8523034501764e286e91381016e0048002809301244e24059848e03ca02ac06b0721009600c802501ca0132021c30105fe01841fa809c804f452c00240238046009c0214053802a00cc01a82bd0025000600080dc8033000400c404f8002077a025c001054d0116000828880830004406403f80024bc201ec0011b7900ee0008ab8807300041e440378002266a01ac001145500ce00089c88063000452c402f80022aba014c00114b900960008936803f00044bb401d8002297a00dc0011581005e0008a4c802b0004543401380022a52007c001158d00360008a6680170004551400580021502001c1f3000300fc8438001035a00fc005801300063d2c000924900724d040028561009e44bc0d08f4d001a02941118e06801b005c00980031e9600049248039268200142b080150abe06847a6800d15122a94251815f1c19003600b8013007e002c0018f4b0002492401c9341000a1584027912f002a157c7a6800f1d5200349894017800a158400a8a490dc6293a00ac0051e960052009c0051e96004c00ac07d1485004e01f800b000200147a580d1225e06ac924803926821aec00982c7002a1edc03d40138026001400185610abe00e47a6910d0252149400681e7136a1bcc00b80af095e3c2c51e4017807e002c00080051e96000c068912f0356068492480f90cfe0bfc10e850100f2005c070820e802b00140008f4b01a206ac005924900724d0401f86bb058e085c110826900ba006c20f83b48027000c0028561007e002c068912f1e9a020429286bb0d9a40b472c803d095e004c527815f0a261f547c380bc8027001426d803f0dc6023a007c6e30149002e0d38000800b000406880b900063d2c034924900724d0401f8f4d0342069c0d681ab0aca44bc00290fb01ae00bc007814b00164a942658eac801f3d2c000924900724d0401f86bb003d001600080d101723d2c7a68565091a00fc0d381ad225e06ac0d0869d249200e49a086bb000a004c00a814b00b2003a00ac0031e96053c0eb80c5249203e402f8039268200fc1878d471c3e3aac67f8ddd218a05ec3878ec10eee0cb475c813720dd004e0148f4b0002492407c814f00be00fc0d380d1035a44bc05c8f4d0aca06ac034803926821aec06b81130026003c00540139e96000492480392682) (ReplayFast.packedGroup 4 0x3c0018013002200642b180830016005c01a8015006600fc12c80550051004e37480568017192c04340098036004c00e800900160c8c00f80030d7a014403a84c7049a020a00fc01d0026002c191800900e6011402880750762131c12f802e8013002400ec0e3000500260018013029e3cdc07c924900be006402c82a30011004e001801d003e156c005802301b600c4013801301f5009e0028027014600b2011c02b0045007e00180110d7a156c00f8031835a003200fc0a1018e174200ec003001300240064019800e006200dc0110005006600080190042011c1b790791cb2016a00cc021003241fc003804e8033001c010804f20f201cc03b400b80420092004c0090016159c001400b8012000c00c854b017d002600486e9009900261f483eb009a00f401a80370c3e0044018803304b2158c00a84a301fa15842ad80090016007435485e10b7e00ec2c580ac8023006c07e800180220004007c561000500060078069003e000c034800f0002496c02440318ace000200fc56706b6000c00dc3e30019004e0dc800c8023001c012400d8fd60034009801b0dd200444e2401b8ac2154400f801b1519007e36b86490aa229fa00dc0130aa23e243f5800d15561ae430d805d155209641be845304f9004e2a8802f0ac21b5c32480150026)) (q (ReplayFast.packedGroup 1 0x20c060825f001a156c0078011001200e404180c10d7a00840058005249a023400984c703d1004e06c805100861352006c6d50019003e0e0800c8017) (ReplayFast.packedGroup 0 0x128001000e03f4001800d0ad2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28004 : (runProg 6 (evenMask 217) (s28004,get4 s28004 0) p28004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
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
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h104 h106 h111 h118 h120 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28004 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z914,Z5352,Z914,Z914⟩,⟨(R Z1734 u42 42),Z6334,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2731 53),(R Z7326 u104 104),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z186 1),Z4340,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1098,(R (R Z5602 u32 32) u96 96),Z1098,Z1098⟩,⟨Z1968,Z6674,Z1968,Z1968⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7568,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4775 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),Z5720,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2271 106),Z6852,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3357⟩,⟨⟨Z663,(R (R Z5089 u32 32) u96 96),Z663,Z663⟩,⟨(R Z1445 u96 96),Z6038,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u111 Z2484 111),(R Z7089 u104 104),(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z967,(R (R Z5435 u32 32) u96 96),Z967,Z967⟩,⟨Z1813,Z6414,Z1813,Z1813⟩,⟨(R u53 Z2758 53),(R Z7371 u104 104),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z258,(R (R Z4446 u32 32) u96 96),Z258,Z258⟩,⟨(R Z1127 u118 118),(R (R Z5629 u32 32) u96 96),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2034,Z6739,Z2034,Z2034⟩,⟨(R u64 Z3070 64),Z7641,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z517,(R (R (R Z4813 u32 32) u78 78) u96 96),Z517,Z517⟩,⟨Z1316,(R Z5798 u120 120),Z1316,Z1316⟩,⟨Z2350,Z6910,Z2350,Z2350⟩,Z3424⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z5131,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1498,Z6114,Z1498,Z1498⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7131 u104 104),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3987 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5513 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),Z6494,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2822 53),Z7425,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u79 Z327 79),(R (R Z4467 u32 32) u96 96),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1164,(R (R Z5645 u32 32) u96 96),Z1164,Z1164⟩,⟨(R u106 Z2164 106),Z6770,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7736,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4843 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1347,(R Z5847 u120 120),Z1347,Z1347⟩,⟨(R Z2398 u78 78),(R Z6986 u104 104),(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3489⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R (R Z5240 u32 32) u96 96),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1544,Z6190,Z1544,Z1544⟩,⟨Z2667,Z7177,Z2667,Z2667⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4040 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1058 117),(R Z5568 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1909 117),Z6570,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2882,Z7464,Z2882,Z2882⟩⟩,⟨⟨(R u68 Z371 68),Z4681,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1211,Z5685,Z1211,Z1211⟩,⟨Z2204,Z6806,Z2204,Z2204⟩,(R u64 Z3270 64)⟩,⟨⟨(R Z621 u15 15),(R Z4883 u78 78),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1394,Z5962,Z1394,Z1394⟩,⟨(R u111 (R u79 Z2446 79) 111),(R Z7062 u104 104),(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,Z3546⟩,⟨⟨(R u65 Z845 65),Z5313,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1594,Z6262,Z1594,Z1594⟩,⟨Z2694,(R Z7266 u104 104),Z2694,Z2694⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3833,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z922,Z5398,Z922,Z922⟩,⟨Z1744,Z6358,Z1744,Z1744⟩,⟨(R u117 Z2742 117),Z7335,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4421 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1104,(R (R Z5607 u32 32) u96 96),Z1104,Z1104⟩,⟨(R Z1975 u118 118),Z6716,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2953 57),Z7576,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z461,(R (R Z4780 u78 78) u120 120),Z461,Z461⟩,⟨(R u121 Z1279 121),Z5727,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2282 106),(R Z6869 u104 104),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3376⟩,⟨⟨Z667,(R (R Z5115 u32 32) u96 96),Z667,Z667⟩,⟨Z1469,Z6054,Z1469,Z1469⟩,⟨Z2507,Z7098,Z2507,Z2507⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),(R (R Z5440 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1817,Z6430,Z1817,Z1817⟩,⟨(R u53 Z2762 53),(R Z7386 u104 104),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4450 u32 32) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1134,(R (R Z5633 u32 32) u96 96),Z1134,Z1134⟩,⟨Z2053,Z6743,Z2053,Z2053⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z7654 u104 104),(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u79 Z531 79),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1322,Z5808,Z1322,Z1322⟩,⟨Z2357,(R Z6926 u104 104),Z2357,Z2357⟩,Z3441⟩,⟨⟨(R u79 Z739 79),Z5176,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1506,Z6130,Z1506,Z1506⟩,⟨Z2613,(R Z7139 u104 104),Z2613,Z2613⟩,Z3682⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z5517 u32 32) u96 96) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1860 68),Z6514,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2846 117),Z7432,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4504,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1177,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1177,Z1177⟩,⟨(R u106 Z2173 106),Z6777,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3183,(R Z7782 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u68 Z577 68),(R Z4851 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1367,Z5854,Z1367,Z1367⟩,⟨(R u111 Z2432 111),Z7005,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3500⟩,⟨⟨Z773,(R (R Z5245 u32 32) u96 96),Z773,Z773⟩,⟨(R (R Z1550 u78 78) u96 96),Z6206,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2671,(R Z7196 u104 104),Z2671,Z2671⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4140 u32 32) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1065 117),(R (R Z5587 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1925,Z6602,Z1925,Z1925⟩,⟨(R u57 Z2920 57),(R Z7477 u104 104),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z387,Z4699,Z387,Z387⟩,⟨(R (R Z1233 u96 96) u120 120),Z5691,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u111 Z2220 111),Z6819,(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u64 Z3278 64)⟩,⟨⟨(R u79 Z640 79),(R Z4887 u78 78),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1418,Z5978,Z1418,Z1418⟩,⟨Z2465,Z7070,Z2465,Z2465⟩,Z3563⟩,⟨⟨Z873,(R (R Z5327 u32 32) u96 96),Z873,Z873⟩,⟨(R u79 Z1598 79),Z6278,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2713 u120 120),Z7296,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3840,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,Z5416,Z941,Z941⟩,⟨Z1761,Z6374,Z1761,Z1761⟩,⟨(R u117 Z2748 117),Z7339,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4433 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1110,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1110,Z1110⟩,⟨Z1990,(R Z6725 u104 104),Z1990,Z1990⟩,⟨(R u57 Z3010 57),(R Z7599 u104 104),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4799 u78 78),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1299,(R Z5734 u120 120),Z1299,Z1299⟩,⟨(R Z2316 u47 47),Z6886,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3386⟩,⟨⟨Z671,(R (R Z5120 u32 32) u96 96),Z671,Z671⟩,⟨Z1473,Z6074,Z1473,Z1473⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7109,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3885,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),Z5481,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),Z6453,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2808 53),(R Z7405 u104 104),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z281,(R (R (R Z4456 u32 32) u96 96) u120 120),Z281,Z281⟩,⟨Z1143,(R (R Z5637 u32 32) u96 96),Z1143,Z1143⟩,⟨(R u57 Z2095 57),Z6751,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3104 u122 122) u128 128),Z7669,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨Z546,(R (R (R Z4833 u32 32) u78 78) u96 96),Z546,Z546⟩,⟨Z1331,Z5821,Z1331,Z1331⟩,⟨Z2364,Z6948,Z2364,Z2364⟩,Z3458⟩,⟨⟨(R u79 Z743 79),Z5211,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1510,Z6150,Z1510,Z1510⟩,⟨Z2639,Z7148,Z2639,Z2639⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4016 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1023,Z5521,Z1023,Z1023⟩,⟨(R u53 Z1879 53),Z6538,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2869,Z7448,Z2869,Z2869⟩⟩,⟨⟨(R u4 Z346 4),Z4632,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1181,Z5655,Z1181,Z1181⟩,⟨(R (R u106 Z2183 106) u122 122),Z6784,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨Z3211,(R Z7819 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4855 u78 78) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1372,Z5860,Z1372,Z1372⟩,⟨(R u111 (R u79 Z2437 79) 111),Z7041,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,Z3530⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z5261,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1564,Z6226,Z1564,Z1564⟩,⟨Z2677,(R Z7221 u104 104),Z2677,Z2677⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4224,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1079,(R (R Z5593 u32 32) u96 96),Z1079,Z1079⟩,⟨Z1942,Z6622,Z1942,Z1942⟩,⟨(R u57 Z2927 57),Z7501,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4728,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),Z5695,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 Z2233 111),Z6825,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3331⟩,⟨⟨Z655,(R (R Z4894 u78 78) u120 120),Z655,Z655⟩,⟨Z1429,Z5998,Z1429,Z1429⟩,⟨Z2469,Z7074,Z2469,Z2469⟩,Z3579⟩,⟨⟨Z887,(R (R Z5343 u32 32) u96 96),Z887,Z887⟩,⟨(R u1 Z1666 1),Z6302,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2717 u120 120),Z7300,(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,Z5429,Z958,Z958⟩,⟨Z1789,Z6394,Z1789,Z1789⟩,⟨(R u53 Z2754 53),Z7357,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z249,(R (R Z4442 u32 32) u96 96),Z249,Z249⟩,⟨Z1119,(R (R Z5625 u32 32) u96 96),Z1119,Z1119⟩,⟨(R u111 Z2021 111),Z6735,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z3014 57),(R Z7621 u104 104),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z493,(R Z4805 u78 78),Z493,Z493⟩,⟨Z1309,Z5746,Z1309,Z1309⟩,⟨(R Z2321 u47 47),Z6892,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3415⟩,⟨⟨Z677,(R (R Z5124 u32 32) u96 96),Z677,Z677⟩,⟨Z1479,Z6094,Z1479,Z1479⟩,⟨Z2581,Z7113,Z2581,Z2581⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3954,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z989 4),Z5500,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),(R Z6470 u104 104),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2818 53),(R Z7417 u104 104),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4462 u32 32) u96 96),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1157,(R (R Z5641 u32 32) u96 96),Z1157,Z1157⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6758 u104 104),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7700,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1339 u122 122),Z5841,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u106 Z2385 106),Z6973,(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3472⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R (R Z5235 u32 32) u96 96),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1520,Z6174,Z1520,Z1520⟩,⟨(R Z2661 u123 123),(R Z7161 u104 104),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4032 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1038 53),Z5540,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1900 117),Z6550,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u64 Z2876 64),Z7457,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4659 u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1205,Z5661,Z1205,Z1205⟩,⟨(R (R u106 Z2188 106) u122 122),Z6788,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,(R u64 Z3265 64)⟩,⟨⟨(R u68 Z592 68),(R Z4876 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1390 u123 123),(R Z5870 u120 120),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u111 (R u79 Z2442 79) 111),Z7056,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,Z3539⟩,⟨⟨(R u1 Z814 1),Z5293,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1590,Z6246,Z1590,Z1590⟩,⟨Z2683,(R Z7242 u104 104),Z2683,Z2683⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4272,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1090,(R (R Z5597 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1949,Z6646,Z1949,Z1949⟩,⟨(R u121 Z2941 121),Z7520,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4761 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1254 57),(R Z5704 u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2264 u42 42),Z6843,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3351⟩,⟨⟨Z659,(R (R Z5060 u32 32) u96 96),Z659,Z659⟩,⟨(R Z1441 u96 96),Z6014,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u64 Z2473 64),Z7078,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3585⟩,⟨⟨Z899,(R (R (R Z5348 u32 32) u96 96) u120 120),Z899,Z899⟩,⟨(R u65 Z1698 65),Z6318,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2724 53),Z7305,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z915,Z5356,Z915,Z915⟩,⟨(R Z1736 u42 42),Z6342,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2732 53),Z7332,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4369 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1100,(R (R (R Z5604 u32 32) u96 96) u120 120),Z1100,Z1100⟩,⟨(R (R Z1971 u104 104) u118 118),Z6682,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u57 Z2947 57),Z7569,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z436,(R Z4776 u78 78),Z436,Z436⟩,⟨(R u121 Z1274 121),Z5722,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2278,(R Z6857 u104 104),Z2278,Z2278⟩,Z3359⟩,⟨⟨Z664,(R (R Z5102 u32 32) u96 96),Z664,Z664⟩,⟨(R Z1446 u96 96),Z6042,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u111 Z2487 111),Z7091,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z968,(R (R Z5436 u32 32) u96 96),Z968,Z968⟩,⟨Z1814,Z6418,Z1814,Z1814⟩,⟨(R u53 Z2759 53),(R Z7377 u104 104),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z264,(R (R Z4447 u32 32) u96 96),Z264,Z264⟩,⟨(R Z1128 u118 118),(R (R Z5630 u32 32) u96 96),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2038,Z6740,Z2038,Z2038⟩,⟨(R u64 Z3071 64),(R Z7646 u104 104),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4819 u78 78),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1317,Z5800,Z1317,Z1317⟩,⟨Z2351,Z6919,Z2351,Z2351⟩,Z3425⟩,⟨⟨(R u79 Z736 79),Z5136,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1499,Z6118,Z1499,Z1499⟩,⟨(R (R Z2608 u118 118) u122 122),Z7132,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3992 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z5514 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1853 68),Z6502,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2843 117),(R Z7428 u104 104),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z330,(R (R Z4468 u32 32) u96 96),Z330,Z330⟩,⟨Z1172,(R (R Z5646 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u106 Z2166 106),(R Z6773 u104 104),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3158,Z7744,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z564 4),(R Z4844 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1349,(R Z5848 u120 120),Z1349,Z1349⟩,⟨(R u111 Z2429 111),Z6997,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3493⟩,⟨⟨(R u79 Z752 79),(R (R Z5242 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6194,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2668,(R Z7182 u104 104),Z2668,Z2668⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4044 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1059 117),Z5570,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1913 117),Z6574,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2916 57),(R Z7468 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4683,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1229 u96 96),Z5687,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2210 u47 47),Z6809,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u64 Z3272 64)⟩,⟨⟨(R u79 Z637 79),(R Z4884 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1396,Z5966,Z1396,Z1396⟩,⟨(R u111 (R u79 Z2447 79) 111),Z7063,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,Z3547⟩,⟨⟨(R u65 Z851 65),(R (R Z5314 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u79 Z1595 79),Z6266,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2701,(R Z7272 u104 104),Z2701,Z2701⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3835,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z930,(R Z5399 u120 120),Z930,Z930⟩,⟨(R u106 Z1746 106),Z6362,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2744 117),Z7336,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4422 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1105,(R (R Z5617 u32 32) u96 96),Z1105,Z1105⟩,⟨(R (R Z1976 u104 104) u118 118),Z6718,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u57 Z2955 57),(R Z7582 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4784 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u121 Z1280 121),Z5729,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2284 106),(R Z6870 u104 104),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3382⟩,⟨⟨Z668,(R (R Z5116 u32 32) u96 96),Z668,Z668⟩,⟨Z1470,Z6058,Z1470,Z1470⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7101 u104 104),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R (R Z5441 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,Z6434,Z1818,Z1818⟩,⟨(R u53 Z2763 53),Z7393,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z277,(R (R Z4452 u32 32) u96 96),Z277,Z277⟩,⟨Z1135,(R (R (R Z5634 u32 32) u96 96) u120 120),Z1135,Z1135⟩,⟨Z2055,Z6744,Z2055,Z2055⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),Z7655,(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u79 Z532 79),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1325,(R Z5811 u120 120),Z1325,Z1325⟩,⟨Z2358,Z6933,Z2358,Z2358⟩,Z3446⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z5189 u120 120),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1507,Z6138,Z1507,Z1507⟩,⟨Z2623,Z7140,Z2623,Z2623⟩,Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5518 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1864 68),Z6518,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2847 117),(R Z7438 u104 104),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4508,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1178,(R (R Z5650 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u106 Z2175 106),Z6781,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R (R Z3205 u118 118) u122 122) u128 128),Z7801,(R (R (R Z3205 u118 118) u122 122) u128 128),(R (R (R Z3205 u118 118) u122 122) u128 128)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4852 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1368,Z5855,Z1368,Z1368⟩,⟨(R u111 (R u79 Z2434 79) 111),(R Z7023 u104 104),(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,Z3501⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z5246 u32 32) u96 96),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R Z1551 u78 78),(R Z6210 u104 104),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2672,Z7197,Z2672,Z2672⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4201 u32 32) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1067 117),(R (R Z5589 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1935,(R Z6606 u104 104),Z1935,Z1935⟩,⟨(R u57 Z2921 57),Z7479,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4704,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5692,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u111 Z2222 111),Z6820,(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R u64 Z3281 64)⟩,⟨⟨(R Z650 u78 78),(R Z4889 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1419 u32 32),Z5982,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u64 Z2466 64),Z7071,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3566⟩,⟨⟨Z879,Z5338,Z879,Z879⟩,⟨(R u79 Z1599 79),Z6286,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R Z2714 u120 120),Z7297,(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z942,(R (R Z5418 u32 32) u96 96),Z942,Z942⟩,⟨Z1765,(R Z6378 u104 104),Z1765,Z1765⟩,⟨(R u117 Z2749 117),Z7341,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z225,(R (R Z4437 u32 32) u96 96),Z225,Z225⟩,⟨Z1113,(R (R Z5622 u32 32) u96 96),Z1113,Z1113⟩,⟨(R Z1998 u47 47),Z6732,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z3011 57),Z7600,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u106 Z476 106),(R (R (R Z4800 u32 32) u78 78) u96 96),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1300,Z5735,Z1300,Z1300⟩,⟨(R Z2318 u47 47),Z6887,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3390⟩,⟨⟨Z672,(R (R Z5121 u32 32) u96 96),Z672,Z672⟩,⟨Z1474,(R Z6078 u104 104),Z1474,Z1474⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7110,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3639⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3886,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),(R Z5490 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1828 4),Z6454,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2809 53),Z7407,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4457 u32 32) u96 96),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1146,(R (R Z5638 u32 32) u96 96),Z1146,Z1146⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6752,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7674 u104 104),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R (R Z4834 u32 32) u78 78) u96 96) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1336 u122 122),Z5822,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2368,Z6964,Z2368,Z2368⟩,Z3469⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z5215,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1517,Z6154,Z1517,Z1517⟩,⟨Z2649,(R Z7152 u104 104),Z2649,Z2649⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4023 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1027 53),Z5525,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1885 53),Z6542,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2871,Z7449,Z2871,Z2871⟩⟩,⟨⟨(R u4 Z347 4),Z4652,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1182,Z5657,Z1182,Z1182⟩,⟨(R (R u106 Z2185 106) u122 122),Z6785,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R Z3237 u47 47),(R Z7821 u104 104),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4856 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1373,(R Z5864 u120 120),Z1373,Z1373⟩,⟨(R u111 Z2438 111),Z7042,(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3531⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5263,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1566,Z6234,Z1566,Z1566⟩,⟨Z2678,Z7228,Z2678,Z2678⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4261 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1082,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1082,Z1082⟩,⟨Z1945,(R Z6630 u104 104),Z1945,Z1945⟩,⟨(R u57 Z2928 57),Z7502,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4732,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),(R Z5698 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2239 u123 123),Z6827,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3337⟩,⟨⟨Z656,(R Z4895 u78 78),Z656,Z656⟩,⟨Z1430,Z6002,Z1430,Z1430⟩,⟨(R u64 Z2470 64),Z7075,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3581⟩,⟨⟨Z888,(R (R Z5344 u32 32) u96 96),Z888,Z888⟩,⟨(R u1 Z1674 1),Z6306,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2718 u120 120),(R Z7301 u104 104),(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,(R (R Z5431 u32 32) u96 96),Z961,Z961⟩,⟨Z1790,Z6402,Z1790,Z1790⟩,⟨(R u53 Z2755 53),Z7358,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z250,(R (R Z4443 u32 32) u96 96),Z250,Z250⟩,⟨(R Z1124 u118 118),(R (R Z5626 u32 32) u96 96),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2026 u104 104),Z6736,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 Z3015 57),Z7633,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z503,(R Z4806 u78 78),Z503,Z503⟩,⟨Z1310,Z5750,Z1310,Z1310⟩,⟨(R u111 Z2325 111),(R Z6895 u104 104),(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3417⟩,⟨⟨(R u79 Z732 79),(R (R Z5125 u32 32) u96 96),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1495,Z6102,Z1495,Z1495⟩,⟨Z2582,Z7114,Z2582,Z2582⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3958 u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z5509 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1836 4),Z6474,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2819 53),Z7419,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 Z309 79),(R (R Z4464 u32 32) u96 96),(R u79 Z309 79),(R u79 Z309 79)⟩,⟨Z1160,(R (R Z5642 u32 32) u96 96),Z1160,Z1160⟩,⟨(R u121 Z2123 121),Z6764,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7701,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4838 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1340 u122 122),(R Z5843 u120 120),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u106 Z2386 106),(R Z6976 u104 104),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3475⟩,⟨⟨(R u79 Z748 79),(R (R Z5236 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1531,Z6178,Z1531,Z1531⟩,⟨(R Z2663 u123 123),Z7168,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3721⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4035 u78 78) u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1041 53),Z5552,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1903 117),Z6552,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u64 Z2877 64),Z7461,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4660 u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1207 u32 32),(R Z5676 u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2189,Z6789,Z2189,Z2189⟩,(R u64 Z3266 64)⟩,⟨⟨Z599,(R Z4877 u78 78),Z599,Z599⟩,⟨(R Z1391 u123 123),Z5903,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u111 (R u79 Z2443 79) 111),Z7057,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,Z3540⟩,⟨⟨Z833,(R Z5294 u120 120),Z833,Z833⟩,⟨(R u79 Z1591 79),Z6250,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2684,(R Z7259 u104 104),Z2684,Z2684⟩,Z3763⟩⟩,⟨⟨⟨Z175,Z4296,Z175,Z175⟩,⟨Z1093,(R (R Z5599 u32 32) u96 96),Z1093,Z1093⟩,⟨Z1950,(R Z6654 u104 104),Z1950,Z1950⟩,⟨(R u121 Z2942 121),(R Z7553 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),Z5705,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2267,Z6844,Z2267,Z2267⟩,Z3352⟩,⟨⟨Z660,Z5074,Z660,Z660⟩,⟨(R Z1442 u96 96),Z6022,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u64 Z2474 64),Z7080,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3586⟩,⟨⟨Z908,(R (R Z5349 u32 32) u96 96),Z908,Z908⟩,⟨(R u65 Z1700 65),Z6322,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2725 53),Z7320,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3829,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z916,Z5366,Z916,Z916⟩,⟨(R Z1738 u42 42),Z6350,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2735 53),Z7333,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4370 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1101,(R (R Z5605 u32 32) u96 96),Z1101,Z1101⟩,⟨(R (R Z1973 u104 104) u118 118),Z6694,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z2950 57),(R Z7572 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z440,(R Z4777 u78 78),Z440,Z440⟩,⟨(R u121 Z1276 121),Z5725,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 Z2279 106),Z6859,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3373⟩,⟨⟨Z665,Z5108,Z665,Z665⟩,⟨Z1447,Z6046,Z1447,Z1447⟩,⟨Z2493,Z7095,Z2493,Z2493⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,(R (R Z5438 u32 32) u96 96),Z969,Z969⟩,⟨Z1815,Z6422,Z1815,Z1815⟩,⟨(R u53 Z2760 53),(R Z7383 u104 104),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z270,(R (R Z4448 u32 32) u96 96),Z270,Z270⟩,⟨Z1129,(R (R Z5631 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2044,Z6741,Z2044,Z2044⟩,⟨Z3072,Z7648,Z3072,Z3072⟩⟩,⟨⟨(R u79 Z525 79),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1319,Z5801,Z1319,Z1319⟩,⟨Z2352,Z6920,Z2352,Z2352⟩,Z3427⟩,⟨⟨(R u79 Z737 79),Z5170,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1500,Z6122,Z1500,Z1500⟩,⟨(R Z2609 u118 118),Z7133,(R Z2609 u118 118),(R Z2609 u118 118)⟩,Z3679⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3996 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5515 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1854 68),Z6506,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2844 117),Z7429,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z334,Z4492,Z334,Z334⟩,⟨Z1174,(R (R (R Z5647 u32 32) u96 96) u120 120),Z1174,Z1174⟩,⟨(R u106 Z2167 106),Z6774,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u64 Z3173 64),(R Z7754 u104 104),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4846 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1358,(R Z5849 u120 120),Z1358,Z1358⟩,⟨(R u111 Z2430 111),(R Z7003 u104 104),(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3495⟩,⟨⟨Z758,(R (R (R Z5243 u32 32) u96 96) u120 120),Z758,Z758⟩,⟨(R Z1548 u96 96),Z6196,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2669,Z7189,Z2669,Z2669⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4137 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1062 117),Z5571,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1919,(R Z6578 u104 104),Z1919,Z1919⟩,⟨(R u57 Z2917 57),(R Z7474 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4696 u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1230 u96 96) u120 120),Z5688,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2212 u47 47),(R Z6812 u104 104),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u64 Z3275 64)⟩,⟨⟨(R u79 Z638 79),(R (R Z4885 u78 78) u120 120),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1397,Z5970,Z1397,Z1397⟩,⟨(R u111 Z2448 111),Z7064,(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3548⟩,⟨⟨Z859,Z5320,Z859,Z859⟩,⟨(R u79 Z1596 79),(R Z6270 u104 104),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2706,(R Z7279 u104 104),Z2706,Z2706⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,Z5407,Z935,Z935⟩,⟨(R u106 Z1749 106),Z6366,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2745 117),(R Z7337 u104 104),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4425 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1107,(R (R Z5618 u32 32) u96 96),Z1107,Z1107⟩,⟨Z1977,Z6719,Z1977,Z1977⟩,⟨(R u57 Z3002 57),Z7586,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z464 u42 42),(R (R (R Z4786 u32 32) u78 78) u96 96),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1282,Z5730,Z1282,Z1282⟩,⟨Z2293,(R Z6872 u104 104),Z2293,Z2293⟩,Z3384⟩,⟨⟨Z669,(R (R Z5118 u32 32) u96 96),Z669,Z669⟩,⟨Z1471,Z6062,Z1471,Z1471⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7107,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),(R (R Z5442 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),Z6442,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2806,Z7398,Z2806,Z2806⟩⟩,⟨⟨(R Z279 u78 78),(R (R (R Z4453 u32 32) u96 96) u120 120),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1137,(R (R Z5635 u32 32) u96 96),Z1137,Z1137⟩,⟨Z2056,Z6746,Z2056,Z2056⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),Z7656,(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u79 Z538 79),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1326,Z5818,Z1326,Z1326⟩,⟨Z2362,Z6934,Z2362,Z2362⟩,Z3451⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R (R Z5195 u32 32) u96 96),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1508,Z6142,Z1508,Z1508⟩,⟨Z2634,Z7141,Z2634,Z2634⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4004 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5519 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1865 u104 104),Z6526,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u117 Z2848 117),Z7440,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4520,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1179,(R (R Z5651 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u106 Z2177 106),Z6782,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R (R Z3206 u118 118) u122 122) u128 128),(R Z7804 u104 104),(R (R (R Z3206 u118 118) u122 122) u128 128),(R (R (R Z3206 u118 118) u122 122) u128 128)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4853 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1369,(R Z5858 u120 120),Z1369,Z1369⟩,⟨(R u111 Z2435 111),Z7038,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3503⟩,⟨⟨(R Z780 u15 15),Z5247,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6214,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2673,Z7202,Z2673,Z2673⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4202 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1069 117),(R (R Z5590 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1937,Z6610,Z1937,Z1937⟩,⟨(R u57 Z2922 57),Z7484,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4720 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,Z5693,Z1235,Z1235⟩,⟨Z2224,Z6822,Z2224,Z2224⟩,Z3321⟩,⟨⟨Z653,(R (R Z4890 u78 78) u120 120),Z653,Z653⟩,⟨(R Z1420 u32 32),Z5986,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2467,Z7072,Z2467,Z2467⟩,Z3575⟩,⟨⟨Z882,(R (R Z5340 u32 32) u96 96),Z882,Z882⟩,⟨(R Z1601 u96 96),Z6294,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2715 u120 120),Z7298,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,Z5422,Z954,Z954⟩,⟨Z1782,Z6382,Z1782,Z1782⟩,⟨(R u117 Z2751 117),(R Z7347 u104 104),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z228,(R (R Z4438 u32 32) u96 96),Z228,Z228⟩,⟨Z1114,(R (R Z5623 u32 32) u96 96),Z1114,Z1114⟩,⟨(R Z2001 u47 47),Z6733,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z3012 57),Z7601,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4802 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1302,Z5736,Z1302,Z1302⟩,⟨(R Z2319 u47 47),Z6888,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3412⟩,⟨⟨Z674,(R (R Z5122 u32 32) u96 96),Z674,Z674⟩,⟨Z1476,Z6082,Z1476,Z1476⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7111,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3930,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),Z5493,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1831 4),Z6462,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2810 53),Z7411,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4458 u32 32) u96 96),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1151,(R (R (R Z5639 u32 32) u96 96) u120 120),Z1151,Z1151⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6753,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7683,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1337 u122 122),Z5838,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u106 Z2379 106),(R Z6965 u104 104),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3470⟩,⟨⟨(R u79 Z745 79),(R (R Z5222 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1518,Z6162,Z1518,Z1518⟩,⟨Z2658,(R Z7158 u104 104),Z2658,Z2658⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4024 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1032 53),Z5533,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1888 53),(R Z6546 u104 104),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u64 Z2873 64),(R Z7455 u104 104),(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨(R u4 Z351 4),Z4656,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1186,(R Z5659 u120 120),Z1186,Z1186⟩,⟨(R (R u106 Z2186 106) u122 122),Z6786,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u111 Z3257 111),(R Z7833 u104 104),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4868 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1375,Z5866,Z1375,Z1375⟩,⟨(R u111 (R u79 Z2440 79) 111),(R Z7047 u104 104),(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,Z3533⟩,⟨⟨(R Z784 u32 32),Z5266,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1568,Z6238,Z1568,Z1568⟩,⟨Z2679,Z7229,Z2679,Z2679⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4262 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1087,(R (R Z5595 u32 32) u96 96),Z1087,Z1087⟩,⟨Z1946,Z6634,Z1946,Z1946⟩,⟨(R u57 Z2929 57),(R Z7506 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),Z5699,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,(R Z6833 u104 104),Z2242,Z2242⟩,Z3339⟩,⟨⟨Z657,(R (R Z4898 u78 78) u120 120),Z657,Z657⟩,⟨Z1435,(R Z6006 u104 104),Z1435,Z1435⟩,⟨(R u64 Z2471 64),(R Z7076 u104 104),(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3582⟩,⟨⟨Z895,(R (R Z5345 u32 32) u96 96),Z895,Z895⟩,⟨(R u65 Z1689 65),Z6310,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2722 53),Z7302,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z964,(R (R Z5432 u32 32) u96 96),Z964,Z964⟩,⟨Z1803,Z6406,Z1803,Z1803⟩,⟨(R u53 Z2756 53),(R Z7364 u104 104),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z251,(R (R Z4444 u32 32) u96 96),Z251,Z251⟩,⟨(R Z1125 u118 118),(R (R Z5627 u32 32) u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2032,Z6737,Z2032,Z2032⟩,⟨Z3052,Z7634,Z3052,Z3052⟩⟩,⟨⟨(R Z514 u15 15),(R Z4808 u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1311,Z5789,Z1311,Z1311⟩,⟨Z2346,Z6903,Z2346,Z2346⟩,Z3418⟩,⟨⟨(R u79 Z733 79),(R (R Z5126 u32 32) u96 96),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1496,Z6106,Z1496,Z1496⟩,⟨Z2585,Z7116,Z2585,Z2585⟩,Z3671⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3982 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z5510 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1837 4),Z6478,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2820 53),Z7423,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u79 Z321 79),(R (R Z4465 u32 32) u96 96),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1161,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1161,Z1161⟩,⟨(R u121 Z2125 121),Z6767,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7719 u104 104),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4841 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1341,Z5845,Z1341,Z1341⟩,⟨Z2388,Z6978,Z2388,Z2388⟩,Z3486⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R (R Z5238 u32 32) u96 96),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1533,Z6182,Z1533,Z1533⟩,⟨(R Z2665 u123 123),Z7173,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4036 u78 78) u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1053 117),Z5557,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1905 117),Z6554,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2878,(R Z7462 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z365 68),Z4676,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1208 u32 32),Z5680,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2191,Z6791,Z2191,Z2191⟩,(R u64 Z3267 64)⟩,⟨⟨Z606,(R Z4878 u78 78),Z606,Z606⟩,⟨(R Z1392 u123 123),Z5954,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u111 Z2444 111),Z7058,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3543⟩,⟨⟨(R u65 Z840 65),Z5296,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1592,Z6254,Z1592,Z1592⟩,⟨Z2691,Z7260,Z2691,Z2691⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4318 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1095,(R (R Z5600 u32 32) u96 96),Z1095,Z1095⟩,⟨Z1957,(R Z6658 u104 104),Z1957,Z1957⟩,⟨(R u121 Z2943 121),(R Z7555 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4772 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),Z5707,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2268 u42 42),(R Z6850 u104 104),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3353⟩,⟨⟨Z661,(R (R Z5075 u32 32) u96 96),Z661,Z661⟩,⟨(R Z1443 u96 96),Z6030,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2476 u47 47),Z7083,(R Z2476 u47 47),(R Z2476 u47 47)⟩,Z3589⟩,⟨⟨Z911,(R (R Z5350 u32 32) u96 96),Z911,Z911⟩,⟨Z1706,(R Z6326 u104 104),Z1706,Z1706⟩,⟨(R u53 Z2728 53),Z7321,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,Z5368,Z917,Z917⟩,⟨(R u106 Z1743 106),Z6354,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2736 53),Z7334,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4372 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1102,(R (R Z5606 u32 32) u96 96),Z1102,Z1102⟩,⟨(R (R Z1974 u104 104) u118 118),Z6714,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u57 Z2951 57),Z7574,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z452,(R Z4779 u78 78),Z452,Z452⟩,⟨(R u121 Z1277 121),Z5726,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 Z2280 106),(R Z6863 u104 104),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3375⟩,⟨⟨Z666,Z5113,Z666,Z666⟩,⟨Z1450,Z6050,Z1450,Z1450⟩,⟨(R (R Z2506 u104 104) u128 128),Z7096,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,(R (R (R Z5439 u32 32) u96 96) u120 120),Z970,Z970⟩,⟨Z1816,(R Z6426 u104 104),Z1816,Z1816⟩,⟨(R u53 Z2761 53),(R Z7384 u104 104),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4449 u32 32) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1132,(R (R Z5632 u32 32) u96 96),Z1132,Z1132⟩,⟨Z2052,(R Z6742 u104 104),Z2052,Z2052⟩,⟨Z3098,Z7653,Z3098,Z3098⟩⟩,⟨⟨(R u79 Z526 79),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1320,Z5804,Z1320,Z1320⟩,⟨Z2356,Z6923,Z2356,Z2356⟩,Z3428⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z5174 u120 120),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1505,Z6126,Z1505,Z1505⟩,⟨(R (R Z2611 u118 118) u122 122),Z7135,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3680⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5516 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1859 68),(R Z6510 u104 104),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2845 117),Z7430,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4496,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1176,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1176,Z1176⟩,⟨(R u106 Z2169 106),Z6775,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u64 Z3174 64),Z7759,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4847 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1363,Z5852,Z1363,Z1363⟩,⟨(R u111 (R u79 Z2431 79) 111),Z7004,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,Z3498⟩,⟨⟨Z771,(R (R Z5244 u32 32) u96 96),Z771,Z771⟩,⟨(R (R Z1549 u78 78) u96 96),Z6202,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2670,Z7191,Z2670,Z2670⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4138 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1064 117),(R Z5582 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1924,Z6594,Z1924,Z1924⟩,⟨(R u57 Z2918 57),(R Z7475 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z384 u104 104),Z4697,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5689 u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2215 u47 47),Z6818,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u79 Z639 79),(R Z4886 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1415 u32 32),Z5974,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2454,Z7066,Z2454,Z2454⟩,Z3550⟩,⟨⟨Z864,Z5324,Z864,Z864⟩,⟨Z1597,Z6274,Z1597,Z1597⟩,⟨Z2707,Z7295,Z2707,Z2707⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3839,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z938,Z5411,Z938,Z938⟩,⟨(R u106 Z1755 106),Z6370,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2747 117),Z7338,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4426 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1108,(R (R Z5619 u32 32) u96 96),Z1108,Z1108⟩,⟨Z1984,Z6722,Z1984,Z1984⟩,⟨(R u57 Z3003 57),Z7593,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4794 u78 78),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1288,Z5732,Z1288,Z1288⟩,⟨Z2295,Z6879,Z2295,Z2295⟩,Z3385⟩,⟨⟨Z670,(R (R Z5119 u32 32) u96 96),Z670,Z670⟩,⟨Z1472,Z6070,Z1472,Z1472⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7108,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3884,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),Z5457,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1825 4),Z6450,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2807 53),Z7399,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z280 u78 78),(R (R (R Z4454 u32 32) u96 96) u120 120),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1141,(R (R Z5636 u32 32) u96 96),Z1141,Z1141⟩,⟨Z2083,Z6749,Z2083,Z2083⟩,⟨(R (R Z3102 u122 122) u123 123),Z7658,(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨Z543,(R (R (R Z4832 u32 32) u78 78) u96 96),Z543,Z543⟩,⟨Z1328,(R Z5819 u120 120),Z1328,Z1328⟩,⟨Z2363,(R Z6940 u104 104),Z2363,Z2363⟩,Z3456⟩,⟨⟨(R u79 Z742 79),(R (R Z5209 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1509,(R Z6146 u104 104),Z1509,Z1509⟩,⟨Z2635,(R Z7146 u104 104),Z2635,Z2635⟩,Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4008 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5520 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1874 53),Z6534,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u64 Z2868 64),(R Z7447 u104 104),(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4608 u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1180,(R (R Z5652 u32 32) u96 96),Z1180,Z1180⟩,⟨(R u106 Z2180 106),Z6783,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z3208 u118 118) u128 128),(R Z7806 u104 104),(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4854 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1370,(R Z5859 u120 120),Z1370,Z1370⟩,⟨(R u111 (R u79 Z2436 79) 111),Z7040,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,Z3527⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z5251,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1553,Z6218,Z1553,Z1553⟩,⟨Z2675,Z7203,Z2675,Z2675⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4204 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1076,(R (R Z5591 u32 32) u96 96),Z1076,Z1076⟩,⟨Z1939,Z6614,Z1939,Z1939⟩,⟨(R u57 Z2926 57),Z7489,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4724,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R Z5694 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2228 111),(R Z6823 u104 104),(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3323⟩,⟨⟨Z654,(R Z4891 u78 78),Z654,Z654⟩,⟨Z1424,Z5990,Z1424,Z1424⟩,⟨(R u64 Z2468 64),Z7073,(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3577⟩,⟨⟨Z885,(R (R Z5341 u32 32) u96 96),Z885,Z885⟩,⟨(R u1 Z1663 1),Z6298,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2716,Z7299,Z2716,Z2716⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z956,Z5424,Z956,Z956⟩,⟨Z1787,Z6386,Z1787,Z1787⟩,⟨(R (R u117 Z2752 117) u118 118),(R Z7356 u104 104),(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩⟩,⟨⟨Z248,(R (R Z4441 u32 32) u96 96),Z248,Z248⟩,⟨Z1116,(R (R Z5624 u32 32) u96 96),Z1116,Z1116⟩,⟨(R Z2003 u47 47),Z6734,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z3013 57),(R Z7619 u104 104),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4804 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1305,Z5737,Z1305,Z1305⟩,⟨Z2320,Z6889,Z2320,Z2320⟩,Z3413⟩,⟨⟨Z676,(R (R (R Z5123 u32 32) u96 96) u120 120),Z676,Z676⟩,⟨Z1478,Z6086,Z1478,Z1478⟩,⟨Z2576,(R Z7112 u104 104),Z2576,Z2576⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3950,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),Z5496,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),Z6466,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2817 53),Z7412,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z304,(R (R Z4461 u32 32) u96 96),Z304,Z304⟩,⟨Z1155,(R (R Z5640 u32 32) u96 96),Z1155,Z1155⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6757,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7699 u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1338 u122 122),(R Z5839 u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u106 Z2380 106),Z6967,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3471⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z5228,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1519,Z6170,Z1519,Z1519⟩,⟨(R Z2660 u123 123),(R Z7159 u104 104),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4028 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1036 53),Z5535,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1891 53),(R Z6548 u104 104),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u64 Z2874 64),Z7456,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4657 u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1203 u32 32),Z5660,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6787 u104 104),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R (R Z3259 u123 123) u128 128),(R Z7838 u104 104),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4869 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1389 u123 123),(R Z5869 u120 120),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u111 Z2441 111),Z7053,(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3534⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5285,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1571,Z6242,Z1571,Z1571⟩,⟨Z2681,(R Z7232 u104 104),Z2681,Z2681⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4264 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1088,(R (R Z5596 u32 32) u96 96),Z1088,Z1088⟩,⟨Z1948,Z6638,Z1948,Z1948⟩,⟨(R u121 Z2939 121),Z7510,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4756 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1253 57),(R Z5703 u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2248,(R Z6842 u104 104),Z2248,Z2248⟩,Z3341⟩,⟨⟨Z658,(R (R Z4899 u78 78) u120 120),Z658,Z658⟩,⟨Z1436,Z6010,Z1436,Z1436⟩,⟨Z2472,Z7077,Z2472,Z2472⟩,Z3583⟩,⟨⟨Z897,(R (R Z5347 u32 32) u96 96),Z897,Z897⟩,⟨(R u65 Z1692 65),Z6314,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2723 53),Z7303,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z966,(R (R Z5434 u32 32) u96 96),Z966,Z966⟩,⟨Z1805,Z6410,Z1805,Z1805⟩,⟨(R u53 Z2757 53),Z7365,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z257,(R (R Z4445 u32 32) u96 96),Z257,Z257⟩,⟨(R Z1126 u118 118),(R (R (R Z5628 u32 32) u96 96) u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2033,Z6738,Z2033,Z2033⟩,⟨(R u64 Z3069 64),(R Z7637 u104 104),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4809 u78 78) u120 120),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1315,Z5794,Z1315,Z1315⟩,⟨Z2348,Z6904,Z2348,Z2348⟩,Z3422⟩,⟨⟨(R u79 Z734 79),Z5130,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1497,Z6110,Z1497,Z1497⟩,⟨Z2602,(R Z7122 u104 104),Z2602,Z2602⟩,Z3674⟩⟩,⟨⟨⟨Z88,(R Z3984 u78 78),Z88,Z88⟩,⟨(R u68 Z1002 68),(R (R Z5512 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1838 4),Z6486,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2821 53),Z7424,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z323,(R (R Z4466 u32 32) u96 96),Z323,Z323⟩,⟨Z1163,(R (R Z5644 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u106 Z2163 106),Z6769,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7721 u104 104),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4842 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1346,Z5846,Z1346,Z1346⟩,⟨(R u106 Z2391 106),Z6980,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3488⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R (R Z5239 u32 32) u96 96),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1535,Z6186,Z1535,Z1535⟩,⟨Z2666,Z7176,Z2666,Z2666⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4039 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1056 117),Z5564,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1907 117),Z6562,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u64 Z2879 64),Z7463,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4680 u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1209,(R Z5683 u120 120),Z1209,Z1209⟩,⟨Z2198,(R Z6800 u104 104),Z2198,Z2198⟩,(R u64 Z3269 64)⟩,⟨⟨Z609,(R Z4881 u78 78),Z609,Z609⟩,⟨(R Z1393 u123 123),Z5958,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z7059,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,Z3545⟩,⟨⟨(R u65 Z843 65),Z5297,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u79 Z1593 79),Z6256,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2692,Z7261,Z2692,Z2692⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4320 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1097,(R (R Z5601 u32 32) u96 96),Z1097,Z1097⟩,⟨Z1959,(R Z6666 u104 104),Z1959,Z1959⟩,⟨(R u121 Z2944 121),Z7567,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4773 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),Z5719,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2269 106),Z6851,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3355⟩,⟨⟨Z662,Z5086,Z662,Z662⟩,⟨Z1444,Z6034,Z1444,Z1444⟩,⟨(R u111 Z2481 111),Z7087,(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3591⟩,⟨⟨Z913,(R (R Z5351 u32 32) u96 96),Z913,Z913⟩,⟨Z1712,Z6330,Z1712,Z1712⟩,⟨(R u53 Z2729 53),Z7323,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3826⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28004 ok28004)
