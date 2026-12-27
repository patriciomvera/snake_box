import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s40133 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359007) (lf 140752253616220) (lf 90117)) (node (lf 88255274414891845003001860) (lf 1008923973335646294) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 837768490630168628) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229092) (lf 1044959922616074328) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7379454317793767374980) (lf 3195229) (lf 8560280143281303289912) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 1035923578652311580) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644899552838074382) (lf 9371909862027747311674) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484269) (lf 990879888481943566) (lf 16980484269) (lf 16980484269))) (node (node (lf 12013707411) (lf 9060139036) (lf 12013707411) (lf 12013707411)) (node (lf 1080961229026295952) (lf 1135039055815114780) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 134705007206549) (lf 1022395190134030348) (lf 134705007206549) (lf 134705007206549)) (node (lf 1728691) (lf 1153029266679037972) (lf 1728691) (lf 1728691))) (node (node (lf 12550627467) (lf 837768495663366196) (lf 12550627467) (lf 12550627467)) (node (lf 8389091373) (lf 8412526040109193527340) (lf 8389091373) (lf 8389091373)) (node (lf 15101305045) (lf 124807321747518) (lf 15101305045) (lf 15101305045)) (node (lf 139104597410012) (lf 1153018271965249562) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 1597575) (lf 3457327) (lf 1153018272770555942) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 1135032459349426276) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466157489772093574) (lf 8855401024664405458996) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076843046387410583718) (lf 8117243009348296425484) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9887652997285959254020) (lf 3408231) (lf 1153049060707205182) (lf 9887652997285959254020)) (node (lf 1433647) (lf 113254932594716) (lf 1433647) (lf 1433647)) (node (lf 12396716473473078722576) (lf 8265105228598277226574) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175194287) (lf 1153022669206519822) (lf 16175194287) (lf 16175194287))) (node (node (lf 117110136316053) (lf 774706006386376734) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973740197) (lf 8855247890182446678046) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038389123694614) (lf 1044959917515800588) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443547861) (lf 855771900197453846) (lf 16443547861) (lf 16443547861))) (node (node (lf 34636696870927) (lf 102263641554998) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228309039) (lf 8855473077860397006892) (lf 4228309039) (lf 4228309039)) (node (lf 69825364418639) (lf 1044959919126413348) (lf 69825364418639) (lf 69825364418639)) (node (lf 141304359002353) (lf 936839992696242214) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1105927) (lf 3375425) (lf 8560118009296671146032) (lf 1105927)) (node (lf 7046766631) (lf 810734797835190300) (lf 7046766631) (lf 7046766631)) (node (lf 15638012103) (lf 1080980466318344246) (lf 15638012103) (lf 15638012103)) (node (lf 15638241449) (lf 1153018271025725452) (lf 15638241449) (lf 15638241449))) (node (node (lf 113810124955787) (lf 3473779) (lf 1153040265822011472) (lf 113810124955787)) (node (lf 131404458762415) (lf 1135009369000722460) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728595) (lf 9371909876321398472788) (lf 1728595) (lf 1728595)) (node (lf 141303419363561) (lf 990869989656068110) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7895918115861830975622) (lf 1144001175831429150) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638307680295) (lf 8265069173412979130398) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106603545) (lf 1044959917650018318) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249001705) (lf 8117396137233185439766) (lf 17249001705) (lf 17249001705))) (node (node (lf 105014166282383) (lf 927843786880041018) (lf 105014166282383) (lf 105014166282383)) (node (lf 140200551866527) (lf 1144009971319881774) (lf 140200551866527) (lf 140200551866527)) (node (lf 123709890961617) (lf 1022431476434206768) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211529) (lf 972878685319921720) (lf 3211529) (lf 3211529)))) (node (node (node (lf 79791760605869320014184452) (lf 3178833) (lf 1153042462697816112) (lf 79791760605869320014184452)) (node (lf 15637881001) (lf 954857684640038940) (lf 15637881001) (lf 15637881001)) (node (lf 15906611341) (lf 1144046255204073526) (lf 15906611341) (lf 15906611341)) (node (lf 1859755) (lf 6789077437138304417806) (lf 1859755) (lf 1859755))) (node (node (lf 10805715087) (lf 3473791) (lf 10805715087) (lf 10805715087)) (node (lf 7583703087) (lf 1008923970718318620) (lf 7583703087) (lf 7583703087)) (node (lf 51133264076821) (lf 9372026971011221946454) (lf 51133264076821) (lf 51133264076821)) (node (lf 9445818464106941382832) (lf 87970863104020) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12416393365) (lf 810743599364210734) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124557991190806554) (lf 9371954882630858309662) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101272265) (lf 1022424877619511318) (lf 15101272265) (lf 15101272265)) (node (lf 1153056760913527000) (lf 8560262110191096102934) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 123156108132496) (lf 1080977169192976462) (lf 123156108132496) (lf 123156108132496)) (node (lf 14161584323) (lf 9371873826633658515502) (lf 14161584323) (lf 14161584323)) (node (lf 827491) (lf 1022435875822960708) (lf 827491) (lf 827491)) (node (lf 3178773) (lf 1044942876427747396) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155659) (lf 3195173) (lf 8560036937906308562980) (lf 155659)) (node (lf 125905692565667) (lf 1080981567373705302) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821732469624815622) (lf 1135006070465806388) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273252903) (lf 127558583386206) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812062219) (lf 3318163) (lf 882809986878046270) (lf 1812062219)) (node (lf 97318390292621) (lf 98959670804508) (lf 97318390292621) (lf 97318390292621)) (node (lf 130855844044998) (lf 8855464078357723643962) (lf 130855844044998) (lf 130855844044998)) (node (lf 8523751535) (lf 738668410522861582) (lf 8523751535) (lf 8523751535))) (node (node (lf 14161207443) (lf 117656670355484) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 6862963501421172195358) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406036) (lf 124805308317708) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8389566549) (lf 972858889681436692) (lf 8389566549) (lf 8389566549))) (node (node (lf 51129237069845) (lf 954862082686615559) (lf 51129237069845) (lf 51129237069845)) (node (lf 1024053) (lf 1144008871808253996) (lf 1024053) (lf 1024053)) (node (lf 16980353237) (lf 124809066578008) (lf 16980353237) (lf 16980353237)) (node (lf 14093884496544902398014) (lf 140747823890458) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1335443) (lf 3424567) (lf 1153022670817132582) (lf 1335443)) (node (lf 127004935774371) (lf 1135033558861054054) (lf 127004935774371) (lf 127004935774371)) (node (lf 5436416071) (lf 9371954894725486215220) (lf 5436416071) (lf 5436416071)) (node (lf 57731273498697) (lf 792721504743063564) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11611021453) (lf 3539303) (lf 8117504250012521594950) (lf 11611021453)) (node (lf 34637770711055) (lf 125351036895260) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027448465) (lf 9298122896727891165262) (lf 14027448465) (lf 14027448465)) (node (lf 17114718415) (lf 8117423154432903200782) (lf 17114718415) (lf 17114718415))) (node (node (lf 954862087049461892) (lf 86870478733342) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702591025317) (lf 954849988058726430) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441649815) (lf 1022401787338113038) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 87970997321750) (lf 8523800679) (lf 8523800679))) (node (node (lf 52228882882575) (lf 117656804573238) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341871) (lf 9372080991117006307372) (lf 8523341871) (lf 8523341871)) (node (lf 12913153249393488019486) (lf 1022421580158320678) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 141304358904033) (lf 140748629737510) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 581639) (lf 3195205) (lf 855780692532379696) (lf 581639)) (node (lf 3825606697) (lf 954849988058529820) (lf 3825606697) (lf 3825606697)) (node (lf 14564335817) (lf 1035945568885194806) (lf 14564335817) (lf 14564335817)) (node (lf 909421) (lf 1153025967607234572) (lf 909421) (lf 909421))) (node (node (lf 7600770206283894702214) (lf 3219847) (lf 140751447769168) (lf 7600770206283894702214)) (node (lf 105015105872015) (lf 1026933971449659420) (lf 105015105872015) (lf 105015105872015)) (node (lf 14295916739) (lf 8855473099850629562452) (lf 14295916739) (lf 14295916739)) (node (lf 141303419363505) (lf 720658413683654676) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1253401) (lf 94566925910060) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 9371873817837565493278) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691792317210304249880) (lf 1022413882368851988) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16577798329) (lf 8117423158830949711894) (lf 16577798329) (lf 16577798329))) (node (node (lf 105014031999119) (lf 1008908580172857402) (lf 105014031999119) (lf 105014031999119)) (node (lf 139650796044446) (lf 8264979110216524578862) (lf 139650796044446) (lf 139650796044446)) (node (lf 123709890896033) (lf 140752723509296) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326217) (lf 882809991307231294) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384583) (lf 3342673) (lf 7969849224932702535736) (lf 1384583)) (node (lf 11745468587) (lf 1035922479140667420) (lf 11745468587) (lf 11745468587)) (node (lf 129757137731724) (lf 9298086856935755857978) (lf 129757137731724) (lf 129757137731724)) (node (lf 8389533805) (lf 675618015739559950) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879456909) (lf 86870344319004) (lf 11879456909) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 1135024762163740700) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510599237843) (lf 9371981940512506298464) (lf 121510599237843) (lf 121510599237843)) (node (lf 974947) (lf 7231862348601457147924) (lf 974947) (lf 974947))) (node (node (lf 14564139161) (lf 927837185984806917) (lf 14564139161) (lf 14564139161)) (node (lf 102816351084699) (lf 8855473070163815612446) (lf 102816351084699) (lf 102816351084699)) (node (lf 1802450) (lf 124804636852246) (lf 1802450) (lf 1802450)) (node (lf 1153056760108089528) (lf 1153042460952985622) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 2617548835) (lf 1144027564110495822) (lf 2617548835) (lf 2617548835)) (node (lf 11953868501719538221060) (lf 8855392014166615818286) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1859779) (lf 140752723673156) (lf 1859779) (lf 1859779)) (node (lf 3293461) (lf 1044943975939375174) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548883) (lf 3326245) (lf 1153022670682914852) (lf 548883)) (node (lf 125906229502117) (lf 1026943867054456839) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 9297996781644673400884) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407277777095) (lf 1152999579327774732) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10403045515) (lf 3473761) (lf 1153030369009254462) (lf 10403045515)) (node (lf 130304007577741) (lf 963869282075574300) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071971074416623758) (lf 9298194943326812946490) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7449927759) (lf 7305703364793423233038) (lf 7449927759) (lf 7449927759))) (node (node (lf 1220629) (lf 126452763508764) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 6862972508620426952734) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 1022418279878557708) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 1153049057888632852) (lf 7852433461) (lf 7852433461))) (node (node (lf 1946329101) (lf 1026919677798285319) (lf 1946329101) (lf 1946329101)) (node (lf 8389042221) (lf 9371783753541599313964) (lf 8389042221) (lf 8389042221)) (node (lf 16980386013) (lf 17181728928) (lf 16980386013) (lf 16980386013)) (node (lf 141304358953151) (lf 855774099891798052) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 106501) (lf 3178809) (lf 1153025969352065062) (lf 106501)) (node (lf 8486285992611741450374) (lf 1135039056419192944) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286981) (lf 9372080995515052818484) (lf 5973286981) (lf 5973286981)) (node (lf 15638257893) (lf 936836692819181580) (lf 15638257893) (lf 15638257893))) (node (node (lf 81604190059559036492267526) (lf 3285391) (lf 972886377472131142) (lf 81604190059559036492267526)) (node (lf 91277957943850287122137102) (lf 139646432886812) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132505178595473) (lf 9371954909019137376334) (lf 132505178595473) (lf 132505178595473)) (node (lf 1974385) (lf 8117459183229922230286) (lf 1974385) (lf 1974385))) (node (node (lf 84022336846697872777953286) (lf 963857190736281630) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098979476296319140) (lf 1035914782559354910) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1108004270019068102) (lf 1022418280012775438) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 7986798647) (lf 7305658333195195957270) (lf 7986798647) (lf 7986798647))) (node (node (lf 10551960982613777399822) (lf 126452763508790) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823216705591) (lf 8412526041208705155118) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690051153) (lf 1022435873809694758) (lf 53332690051153) (lf 53332690051153)) (node (lf 1157564759124345056) (lf 936845490254381104) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1630343) (lf 3342661) (lf 7674737344151785357360) (lf 1630343)) (node (lf 11879653543) (lf 1035914782559158300) (lf 11879653543) (lf 11879653543)) (node (lf 15906513093) (lf 1135030259721961526) (lf 15906513093) (lf 15906513093)) (node (lf 909355) (lf 1153042460281896972) (lf 909355) (lf 909355))) (node (node (lf 1187857) (lf 3441021) (lf 1153042465382170712) (lf 1187857)) (node (lf 8781505959783715651750) (lf 1144027563506122780) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 9372081013107238862932) (lf 14430134419) (lf 14430134419)) (node (lf 141303419314385) (lf 738678309751390228) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3825410069) (lf 963864887317676076) (lf 3825410069) (lf 3825410069)) (node (lf 1515577) (lf 9298113863140357341214) (lf 1515577) (lf 1515577)) (node (lf 15101272279) (lf 1022431474555158548) (lf 15101272279) (lf 15101272279)) (node (lf 17248985273) (lf 882787996645490710) (lf 17248985273) (lf 17248985273))) (node (node (lf 855771900802187406) (lf 1135009369739460666) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 516153) (lf 9297996778346138517550) (lf 516153) (lf 516153)) (node (lf 141302345441441) (lf 1022438074040942648) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260685) (lf 990896382364319806) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1384581) (lf 3473751) (lf 8117450199120411656248) (lf 1384581)) (node (lf 11745452195) (lf 810743593928343580) (lf 11745452195) (lf 11745452195)) (node (lf 44535523139599) (lf 8412670162993851039802) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175177957) (lf 1153006176531857422) (lf 16175177957) (lf 16175177957))) (node (node (lf 14027202705) (lf 95660598853637) (lf 14027202705) (lf 14027202705)) (node (lf 132503030849705) (lf 1080987063388209180) (lf 132503030849705) (lf 132503030849705)) (node (lf 117112149942421) (lf 9371981942711529554020) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007267) (lf 7231952420594004721684) (lf 2007267) (lf 2007267))) (node (node (lf 10404224882845128286226) (lf 954858787440328750) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 102816283967642) (lf 9372080983420424912926) (lf 102816283967642) (lf 102816283967642)) (node (lf 1720474) (lf 1022413882771505178) (lf 1720474) (lf 1720474)) (node (lf 1007675) (lf 855771900465889306) (lf 1007675) (lf 1007675))) (node (node (lf 11476983971) (lf 1026937272199315540) (lf 11476983971) (lf 11476983971)) (node (lf 11953940565910847266820) (lf 9371909855430677545006) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 107598678076773038304280644) (lf 1044959921408114758) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227927) (lf 114359947477072) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1597573) (lf 3260711) (lf 7010555472807673069606) (lf 1597573)) (node (lf 8412526040113556504708) (lf 1135030260326170720) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023109831) (lf 9298086853637220974644) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143297191) (lf 1153002877862707212) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155085) (lf 3391845) (lf 1153040264614051902) (lf 1155085)) (node (lf 8707655931444491223180) (lf 1080962874132037660) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192777) (lf 9372080998813587701818) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449731119) (lf 7010591488410552565774) (lf 7449731119) (lf 7449731119))) (node (node (lf 83418980840614172431630340) (lf 138547391594524) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825639461) (lf 8855220868584682405918) (lf 3825639461) (lf 3825639461)) (node (lf 47834326425623) (lf 1022431474018287628) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007221) (lf 1153006177068728342) (lf 2007221) (lf 2007221))) (node (node (lf 1302559) (lf 1080962875541815348) (lf 1302559) (lf 1302559)) (node (lf 4228341815) (lf 8855446056262632734764) (lf 4228341815) (lf 4228341815)) (node (lf 53332690001951) (lf 1022424878559035428) (lf 53332690001951) (lf 53332690001951)) (node (lf 140754603131070) (lf 1044925284241702948) (lf 140754603131070) (lf 140754603131070)))) (node (node (node (lf 1155205) (lf 3440955) (lf 936839988267057190) (lf 1155205)) (node (lf 1384489) (lf 1144052852743716988) (lf 1384489) (lf 1384489)) (node (lf 7047159881) (lf 1135009369000722486) (lf 7047159881) (lf 7047159881)) (node (lf 15638257865) (lf 1044923083876270092) (lf 15638257865) (lf 15638257865))) (node (node (lf 81605370723245044522893318) (lf 3457393) (lf 140750776680518) (lf 81605370723245044522893318)) (node (lf 97318524510351) (lf 1008908577555300380) (lf 97318524510351) (lf 97318524510351)) (node (lf 15101206673) (lf 9372026966613175435342) (lf 15101206673) (lf 15101206673)) (node (lf 111225344864161882050265136) (lf 936826794127523854) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 118207768879251) (lf 1080950781048127518) (lf 118207768879251) (lf 118207768879251)) (node (lf 1098979476296204436) (lf 8855274911780210950174) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1108004270018969750) (lf 1022431474152505358) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2023639) (lf 8117360108436166410262) (lf 2023639) (lf 2023639))) (node (node (lf 88521357615247) (lf 138547391594550) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216672799) (lf 1008901980485500974) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457348696) (lf 1022418282294476848) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3514795) (lf 1044931881311469616) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335889) (lf 3260743) (lf 936845485825196080) (lf 335889)) (node (lf 12416524453) (lf 783720896249823260) (lf 12416524453) (lf 12416524453)) (node (lf 15906513037) (lf 1080990361923141686) (lf 15906513037) (lf 15906513037)) (node (lf 1941731) (lf 666610816484802574) (lf 1941731) (lf 1941731))) (node (node (lf 3288473613) (lf 3359103) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 1035944469373550620) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995625029) (lf 9371954913417183887446) (lf 51132995625029) (lf 51132995625029)) (node (lf 9445818464107210014928) (lf 882793497827508244) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10805780631) (lf 1080958476085460999) (lf 10805780631) (lf 10805780631)) (node (lf 12416622745) (lf 9371909846634584522782) (lf 12416622745) (lf 12416622745)) (node (lf 15101272277) (lf 1022407285433204758) (lf 15101272277) (lf 15101272277)) (node (lf 17248887001) (lf 936831192174034966) (lf 17248887001) (lf 17248887001))) (node (node (lf 123705863954577) (lf 963883579015348302) (lf 123705863954577) (lf 123705863954577)) (node (lf 175926021652528) (lf 8412643134799017001006) (lf 175926021652528) (lf 175926021652528)) (node (lf 1153045214430691488) (lf 1044959920871243838) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3244303) (lf 936856485370658884) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1646737) (lf 3211609) (lf 891813887597920312) (lf 1646737)) (node (lf 12550758539) (lf 954858784151683100) (lf 12550758539) (lf 12550758539)) (node (lf 52232104534031) (lf 8412679170193105797178) (lf 52232104534031) (lf 52232104534031)) (node (lf 16980484325) (lf 855771899660582926) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812111379) (lf 98964972404764) (lf 1812111379) (lf 1812111379)) (node (lf 797232803100295312) (lf 1144039658134208540) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 134704738771141) (lf 9298240003512342544486) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023635) (lf 7674701299961603538964) (lf 2023635) (lf 2023635))) (node (node (lf 102815008776331) (lf 1144009971790233646) (lf 102815008776331) (lf 102815008776331)) (node (lf 483357) (lf 9297942734051098345516) (lf 483357) (lf 483357)) (node (lf 68725987057693) (lf 124805576917028) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609204256988) (lf 990879889287249946) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1351717) (lf 1135023663256404052) (lf 1351717) (lf 1351717)) (node (lf 14295834821) (lf 9371972905825460846638) (lf 14295834821) (lf 14295834821)) (node (lf 134705812644037) (lf 124808529166416) (lf 134705812644037) (lf 134705812644037)) (node (lf 3162395) (lf 118757993988184) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 155655) (lf 3490079) (lf 127554087092318) (lf 155655)) (node (lf 88255274414894044227608580) (lf 1035945570965700694) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 56630687948871) (lf 954862082686631988) (lf 56630687948871) (lf 56630687948871)) (node (lf 8707908163813707907236) (lf 140752723837016) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1138699) (lf 3342685) (lf 1153042463234687032) (lf 1138699)) (node (lf 3288702989) (lf 1080959575597105180) (lf 3288702989) (lf 3288702989)) (node (lf 131405666967751) (lf 8486511182484352008250) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941677) (lf 87970460450830) (lf 1941677) (lf 1941677))) (node (node (lf 14161191059) (lf 102263641554972) (lf 14161191059) (lf 14161191059)) (node (lf 1080961228892078224) (lf 1144046255204073500) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 134704470204565) (lf 1022398488668962828) (lf 134704470204565) (lf 134704470204565)) (node (lf 1108019663920054450) (lf 891794096388620308) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 837756402512576650) (lf 927840488210939956) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8389091357) (lf 9297969755648862617644) (lf 8389091357) (lf 8389091357)) (node (lf 1843421) (lf 124807724400708) (lf 1843421) (lf 1843421)) (node (lf 2089087) (lf 7674701303260138422298) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1204363) (lf 3522863) (lf 7674674288259443916838) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 1144039658604183652) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489704943750) (lf 9298122882434240004148) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870067985174806694) (lf 1153003977374351372) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9887652997286160605188) (lf 3424615) (lf 7969930296323065118788) (lf 9887652997286160605188)) (node (lf 34637904994343) (lf 116553870131228) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027448521) (lf 8412679181188222074958) (lf 14027448521) (lf 14027448521)) (node (lf 17114718439) (lf 7305766415188206534670) (lf 17114718439) (lf 17114718439))) (node (node (lf 810731505810817156) (lf 783713205641134110) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740181) (lf 9297969747952281223198) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748167) (lf 140752723214348) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443547829) (lf 936836693490270230) (lf 16443547829) (lf 16443547829))) (node (node (lf 52228882915343) (lf 113258757996598) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228309023) (lf 9371981911925203976236) (lf 4228309023) (lf 4228309023)) (node (lf 52232641437727) (lf 140752723410980) (lf 52232641437727) (lf 52232641437727)) (node (lf 141304359002337) (lf 972868789715271718) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 122887) (lf 3473729) (lf 1153022671488221232) (lf 122887)) (node (lf 3288670245) (lf 86865042718748) (lf 3288670245) (lf 3288670245)) (node (lf 14027399365) (lf 1135023662652096566) (lf 14027399365) (lf 14027399365)) (node (lf 16175145161) (lf 7674701295563557027852) (lf 16175145161) (lf 16175145161))) (node (node (lf 113811198697611) (lf 3252619) (lf 990906273539784784) (lf 113811198697611)) (node (lf 131403519221903) (lf 1144016568389681180) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167571) (lf 9298167936022699835476) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074449) (lf 1153042460416114702) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 963853893275631750) (lf 783720902088310828) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638307680279) (lf 8486430102297896402974) (lf 34638307680279) (lf 34638307680279)) (node (lf 103971162662587912732344344) (lf 140752723230734) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17249001689) (lf 1153022669743390742) (lf 17249001689) (lf 17249001689))) (node (node (lf 87421577519247) (lf 954865384510095418) (lf 87421577519247) (lf 87421577519247)) (node (lf 140200551768223) (lf 7600896323561772761134) (lf 140200551768223) (lf 140200551768223)) (node (lf 141302345474265) (lf 1022435874480783408) (lf 141302345474265) (lf 141302345474265)) (node (lf 3227913) (lf 101165807943736) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1106053) (lf 3211601) (lf 140749300285488) (lf 1106053)) (node (lf 1400875) (lf 963864884028997660) (lf 1400875) (lf 1400875)) (node (lf 129757137731780) (lf 1144052852273938486) (lf 129757137731780) (lf 129757137731780)) (node (lf 130857723248810) (lf 7010438366023221690382) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 11879456911) (lf 3506559) (lf 11879456911) (lf 11879456911)) (node (lf 7583703085) (lf 1026938369496236060) (lf 7583703085) (lf 7583703085)) (node (lf 48933972254741) (lf 9372081014206750490710) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445818463007429755056) (lf 1044923084413141012) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14563877013) (lf 95666437537838) (lf 14563877013) (lf 14563877013)) (node (lf 105015911276715) (lf 8855464062964560855070) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272217) (lf 1022425977131155478) (lf 15101272217) (lf 15101272217)) (node (lf 1153056760913526968) (lf 1153040261929697302) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1008894837821472912) (lf 1080977169327194190) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14161600707) (lf 7896161322331974303790) (lf 14161600707) (lf 14161600707)) (node (lf 843875) (lf 1022438074846249028) (lf 843875) (lf 843875)) (node (lf 3195157) (lf 140750643003460) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286731) (lf 3227941) (lf 1153012775078117412) (lf 286731)) (node (lf 125906229436579) (lf 1135024762768031830) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768226848774) (lf 1144013269854765108) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798918) (lf 17181728862) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9597722763) (lf 3342687) (lf 1153029269497610302) (lf 9597722763)) (node (lf 95119232770189) (lf 837768490630152220) (lf 95119232770189) (lf 95119232770189)) (node (lf 114363102445710) (lf 9298185936127558189114) (lf 114363102445710) (lf 114363102445710)) (node (lf 7584211023) (lf 1153011674090078222) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013756563) (lf 117656804573212) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 8855211861385427648542) (lf 12550840499) (lf 12550840499)) (node (lf 9002984002601856041108) (lf 1022407284762116108) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389566517) (lf 990873288190951444) (lf 8389566517) (lf 8389566517))) (node (node (lf 1946378253) (lf 963869285229969460) (lf 1946378253) (lf 1946378253)) (node (lf 368669) (lf 7822257251347178405932) (lf 368669) (lf 368669)) (node (lf 2072797) (lf 124809335013468) (lf 2072797) (lf 2072797)) (node (lf 14093884496544365527102) (lf 747687708834709540) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1597587) (lf 3473719) (lf 7674701309857208188966) (lf 1597587)) (node (lf 127005338443943) (lf 1135033558995271782) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973286983) (lf 9371972909123995729972) (lf 5973286983) (lf 5973286983)) (node (lf 57731273498665) (lf 828750301762093068) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 774698310208405636) (lf 3309929) (lf 936857580453101638) (lf 774698310208405636)) (node (lf 91276186993368266130636814) (lf 126450682740764) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 123709085573321) (lf 9371909873022863589454) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718383) (lf 855762000834707470) (lf 17114718383) (lf 17114718383))) (node (node (lf 954862087250813060) (lf 927828393717252126) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702591025301) (lf 963857187447685150) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415255) (lf 124805308334094) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800663) (lf 1044923084547358742) (lf 8523800663) (lf 8523800663))) (node (node (lf 52231030431767) (lf 123154228576310) (lf 52231030431767) (lf 52231030431767)) (node (lf 8523341855) (lf 6862999539014284247086) (lf 8523341855) (lf 8523341855)) (node (lf 12913288357932668928030) (lf 1022424878693253158) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 17249050865) (lf 828759099197292592) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1171591) (lf 3227973) (lf 1153025970023153712) (lf 1171591)) (node (lf 7046832169) (lf 963857187447488540) (lf 7046832169) (lf 7046832169)) (node (lf 15638077641) (lf 1080981565829988406) (lf 15638077641) (lf 15638077641)) (node (lf 893027) (lf 1153030365653811212) (lf 893027) (lf 893027))) (node (node (lf 7600842263877932630150) (lf 3375485) (lf 1153049061915164752) (lf 7600842263877932630150)) (node (lf 131404458746023) (lf 1035941170838618140) (lf 131404458746023) (lf 131404458746023)) (node (lf 14295916691) (lf 9371981933915436531796) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347177) (lf 8117243013746342936596) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1677910037) (lf 837764097616855084) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855638) (lf 7896161313535881281566) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509781) (lf 1022418280415428628) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577667257) (lf 855766398881218582) (lf 16577667257) (lf 16577667257))) (node (node (lf 7010483411371519295630) (lf 1035930177802911802) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1144019321196232862) (lf 8412553062806469427246) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 141302345474209) (lf 1022421581366280248) (lf 141302345474209) (lf 141302345474209)) (node (lf 3178765) (lf 891817190561988670) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1646727) (lf 3375445) (lf 855785090578890808) (lf 1646727)) (node (lf 11611234467) (lf 1080958476085461020) (lf 11611234467) (lf 11611234467)) (node (lf 129757137633420) (lf 9371873833230728282170) (lf 129757137633420) (lf 129757137633420)) (node (lf 7584194605) (lf 1153003977508569102) (lf 7584194605) (lf 7584194605))) (node (node (lf 14026940557) (lf 86870478536732) (lf 14026940557) (lf 14026940557)) (node (lf 97318524526761) (lf 1144031961552699420) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311307530437) (lf 9298240000213807661152) (lf 119311307530437) (lf 119311307530437)) (node (lf 679987) (lf 8117306064141126238228) (lf 679987) (lf 679987))) (node (node (lf 7969822190145161576596) (lf 927837189676056622) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 104466155454634) (lf 9298194927933650157598) (lf 104466155454634) (lf 104466155454634)) (node (lf 14765670554) (lf 1044959918186889238) (lf 14765670554) (lf 14765670554)) (node (lf 1153055660596461752) (lf 140747555454998) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 11208532131) (lf 963886877416013908) (lf 11208532131) (lf 11208532131)) (node (lf 11953940559313576148996) (lf 9298113871936450363438) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1859747) (lf 1022431477910601798) (lf 1859747) (lf 1859747)) (node (lf 3326229) (lf 140750777221190) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 855774095462613028) (lf 1138821)) (node (lf 6641602578041397330052) (lf 1035951068523839584) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 118211393151171) (lf 9371783757939645825076) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805324288199) (lf 720657313635139596) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11476787339) (lf 3490145) (lf 936853182406590526) (lf 11476787339)) (node (lf 130303739076749) (lf 1008905279020367900) (lf 130303739076749) (lf 130303739076749)) (node (lf 130855776862350) (lf 9371981919621785370682) (lf 130855776862350) (lf 130855776862350)) (node (lf 7449927727) (lf 7674638246268285353998) (lf 7449927727) (lf 7449927727))) (node (node (lf 46732801187861) (lf 126452897726492) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824083) (lf 7600842271570151194654) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 1022421578413490188) (lf 52232775721031) (lf 52232775721031)) (node (lf 2072821) (lf 720660612841160726) (lf 2072821) (lf 2072821))) (node (node (lf 51129237020685) (lf 1026919680147488820) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389042205) (lf 8265096202707324796972) (lf 8389042205) (lf 8389042205)) (node (lf 16980353237) (lf 1022408385884373028) (lf 16980353237) (lf 16980353237)) (node (lf 141304358887615) (lf 936838893184614436) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 172037) (lf 3277113) (lf 1153029267886997542) (lf 172037)) (node (lf 1035920284480454790) (lf 1135039056553410672) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047028805) (lf 963872580610506806) (lf 7047028805) (lf 7047028805)) (node (lf 128108608659625) (lf 972865489838211084) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 81605370651179753903570950) (lf 3375473) (lf 1153040265150922822) (lf 81605370651179753903570950)) (node (lf 91277957943849737030778894) (lf 927843783054671900) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101206729) (lf 9298185947122674466894) (lf 15101206729) (lf 15101206729)) (node (lf 62129454063665) (lf 891790797853736974) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 84023517438318590189256710) (lf 1026907585519583262) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1098979476296319124) (lf 1080950779504148510) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 972895731106496662) (lf 1022421578547707918) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986667575) (lf 7674593214670058078230) (lf 7986667575) (lf 7986667575))) (node (node (lf 10551960982613777367054) (lf 126452897726518) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823216705583) (lf 8855247898978539700270) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018385) (lf 124805710594086) (lf 53332690018385) (lf 53332690018385)) (node (lf 3416479) (lf 972874287273410608) (lf 3416479) (lf 3416479)))) (node (node (node (lf 204807) (lf 3162439) (lf 891809489551409200) (lf 204807)) (node (lf 12416524455) (lf 1080950779503951900) (lf 12416524455) (lf 12416524455)) (node (lf 14027366541) (lf 1144037459110920246) (lf 14027366541) (lf 14027366541)) (node (lf 614443) (lf 140746884366348) (lf 614443) (lf 614443))) (node (node (lf 1140973581) (lf 3473789) (lf 140751984640088) (lf 1140973581)) (node (lf 8781442908838841073806) (lf 963886874261880860) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728707) (lf 8486511197877514797142) (lf 1728707) (lf 1728707)) (node (lf 141303419314353) (lf 792721505279934484) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5972893717) (lf 1026915281966759980) (lf 5972893717) (lf 5972893717)) (node (lf 3825655861) (lf 8265105202209998159902) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 1044959918052671508) (lf 14564384969) (lf 14564384969)) (node (lf 16443580633) (lf 8117459187627968741398) (lf 16443580633) (lf 16443580633))) (node (node (lf 855771900802154638) (lf 1144016568860000314) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 516145) (lf 9371783754641110941742) (lf 516145) (lf 516145)) (node (lf 141302345375905) (lf 1044959920468590648) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326221) (lf 104464342827070) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1646725) (lf 3490135) (lf 8560172056890246201400) (lf 1646725)) (node (lf 12550791339) (lf 95661135872028) (lf 12550791339) (lf 12550791339)) (node (lf 52232238784583) (lf 8486457139288823463994) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980517101) (lf 747685508603494414) (lf 16980517101) (lf 16980517101))) (node (node (lf 7674638256168252850316) (lf 95666437472284) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 132503030849681) (lf 1135030259721961500) (lf 132503030849681) (lf 132503030849681)) (node (lf 121510599237829) (lf 9298240002412830916708) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007251) (lf 7969822183543728963604) (lf 2007251) (lf 2007251))) (node (node (lf 10404224882845128286218) (lf 963865986829303854) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 855786745484361882) (lf 6862972516317008347180) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810525) (lf 1022424877887946778) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 882793498230161434) (lf 2072701) (lf 2072701))) (node (node (lf 12013854883) (lf 1026937269984591879) (lf 12013854883) (lf 12013854883)) (node (lf 14295802051) (lf 8855446057362144362542) (lf 14295802051) (lf 14295802051)) (node (lf 107598678076773038304280612) (lf 140752723689542) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277079) (lf 1044949473497514064) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 7674638259462424887334) (lf 1138823)) (node (lf 8412526040113757855876) (lf 1135030260460388448) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7896134315035445444742) (lf 8265096207105371308084) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805189808295) (lf 5682272791614206427148) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 80999653353768227677749252) (lf 3424613) (lf 990896377935134782) (lf 80999653353768227677749252)) (node (lf 1062946280693907596) (lf 1135006070465789980) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192721) (lf 7896161339924160348238) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194343) (lf 7305739393590442262542) (lf 16175194343) (lf 16175194343))) (node (node (lf 83418980840616371656237060) (lf 138547525812252) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3825639445) (lf 9297942726354516951070) (lf 3825639445) (lf 3825639445)) (node (lf 52232641372183) (lf 1022435872064864268) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549861) (lf 747685509140365334) (lf 16980549861) (lf 16980549861))) (node (node (lf 17044242358287) (lf 1135006071070359604) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341807) (lf 9298167914032467279916) (lf 4228341807) (lf 4228341807)) (node (lf 69825498701903) (lf 1022425978070679588) (lf 69825498701903) (lf 69825498701903)) (node (lf 140754603065534) (lf 140748495519780) (lf 140754603065534) (lf 140754603065534)))) (node (node (node (lf 1220741) (lf 3473723) (lf 972868785286086694) (lf 1220741)) (node (lf 2751782949) (lf 1144052852877934716) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 1144016568389681206) (lf 13490512069) (lf 13490512069)) (node (lf 15638257833) (lf 140748226920460) (lf 15638257833) (lf 15638257833))) (node (node (lf 96217938927759) (lf 3482023) (lf 1153049061244076102) (lf 96217938927759)) (node (lf 105015240155303) (lf 1026922976333217820) (lf 105015240155303) (lf 105015240155303)) (node (lf 16174948497) (lf 9372081009808703979598) (lf 16174948497) (lf 16174948497)) (node (lf 13577312605488510795824) (lf 1153035863346249742) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 118208171548823) (lf 1134993976442454046) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638441930791) (lf 9297996769550045495326) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108003719927611542) (lf 1022435872199081998) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114783975) (lf 1153018271696814102) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014166282395) (lf 138547525812278) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216607263) (lf 1026916379263418414) (lf 69823216607263) (lf 69823216607263)) (node (lf 1585320401457348688) (lf 1022421580829409328) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3547567) (lf 140749300826160) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598033) (lf 3293511) (lf 1153035865627951152) (lf 598033)) (node (lf 15637749925) (lf 810742494416699420) (lf 15637749925) (lf 15637749925)) (node (lf 15906611397) (lf 1135033558256894006) (lf 15906611397) (lf 15906611397)) (node (lf 1941675) (lf 1153002877996924942) (lf 1941675) (lf 1941675))) (node (node (lf 5435957261) (lf 3383707) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 1080980466318344220) (lf 1450033) (lf 1450033)) (node (lf 51132995624981) (lf 8486529212276024311894) (lf 51132995624981) (lf 51132995624981)) (node (lf 9445818464107210014896) (lf 936836693356052500) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12416393367) (lf 1135001673023848492) (lf 12416393367) (lf 12416393367)) (node (lf 101716906541208) (lf 8486511167091189219358) (lf 101716906541208) (lf 101716906541208)) (node (lf 123709622493337) (lf 1022408384944848918) (lf 123709622493337) (lf 123709622493337)) (node (lf 17248886969) (lf 1153035863883120662) (lf 17248886969) (lf 17248886969))) (node (node (lf 88521290481808) (lf 1008919575289135182) (lf 88521290481808) (lf 88521290481808)) (node (lf 1597507) (lf 8486430111093989425198) (lf 1597507) (lf 1597507)) (node (lf 1153045214430625952) (lf 140752723623998) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3260687) (lf 972885282389688388) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1384601) (lf 3227993) (lf 936849883871707192) (lf 1384601)) (node (lf 6862972516324592599178) (lf 963865983540641820) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 52232104501263) (lf 8486466146488078221370) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941733) (lf 891800696679612430) (lf 1941733) (lf 1941733))) (node (node (lf 1812127763) (lf 98959536390151) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026328744) (lf 1080990361923141660) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 119311307415701) (lf 9372026979807314968678) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023603) (lf 7969849205141493235732) (lf 2023603) (lf 2023603))) (node (node (lf 10671579275) (lf 1144009971924451374) (lf 10671579275) (lf 10671579275)) (node (lf 1024059) (lf 9371729710346070769708) (lf 1024059) (lf 1024059)) (node (lf 68725718556701) (lf 124805711134758) (lf 68725718556701) (lf 68725718556701)) (node (lf 140754468897004) (lf 87971265757210) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 55528894341157) (lf 1135023663390621780) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369576645) (lf 9298239972726016966702) (lf 15369576645) (lf 15369576645)) (node (lf 134705812644005) (lf 1044959922079203408) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195163) (lf 140751985180760) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 286727) (lf 3522847) (lf 17181179998) (lf 286727)) (node (lf 99517145063587) (lf 1035945571099918422) (lf 99517145063587) (lf 99517145063587)) (node (lf 98530627489893313900199942) (lf 1035926877187260468) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074083391570215076) (lf 1044959922884509788) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1006739467) (lf 3244383) (lf 140749837156408) (lf 1006739467)) (node (lf 3020201997) (lf 1135002771930857500) (lf 3020201997) (lf 3020201997)) (node (lf 114912858267791) (lf 8855446063959214129210) (lf 114912858267791) (lf 114912858267791)) (node (lf 1957999) (lf 1044923084010487822) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 113258757996572) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 1144052852273938460) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 1022399588180606988) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007157) (lf 1153030366190682132) (lf 2007157) (lf 2007157))) (node (node (lf 15944730714125) (lf 927840488345157684) (lf 15944730714125) (lf 15944730714125)) (node (lf 434221) (lf 9371756731943835041836) (lf 434221) (lf 434221)) (node (lf 16980386013) (lf 124807858618438) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544902529118) (lf 855768597904474138) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1335435) (lf 3309873) (lf 828753597209968678) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 1144039658738401380) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 8855446060660679245876) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 720660612170072076) (lf 1908841) (lf 1908841))) (node (node (lf 9731940491) (lf 3457383) (lf 8560226106682844512324) (lf 9731940491)) (node (lf 26941189316623) (lf 117653515976732) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101206735) (lf 8486466157483194499150) (lf 15101206735) (lf 15101206735)) (node (lf 16040911055) (lf 7674701296663068655630) (lf 16040911055) (lf 16040911055))) (node (node (lf 954846693886673028) (lf 810734803271188510) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 99517816152213) (lf 837756396002263070) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748119) (lf 1022398488803180558) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443416757) (lf 972865490509299734) (lf 16443416757) (lf 16443416757))) (node (node (lf 52231030431771) (lf 116557158711350) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341879) (lf 9298239971626505338924) (lf 8523341879) (lf 8523341879)) (node (lf 69825364418591) (lf 1022413883576811558) (lf 69825364418591) (lf 69825364418591)) (node (lf 17249067249) (lf 91270203293734) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 188423) (lf 3522881) (lf 7674701315354766327856) (lf 188423)) (node (lf 3825541157) (lf 837756396002066460) (lf 3825541157) (lf 3825541157)) (node (lf 14564270277) (lf 1144030862041055286) (lf 14564270277) (lf 14564270277)) (node (lf 16175145129) (lf 7969849200743446724620) (lf 16175145129) (lf 16175145129))) (node (node (lf 113811198828687) (lf 3449251) (lf 8560280156475442823248) (lf 113811198828687)) (node (lf 105015105904807) (lf 954876376337989660) (lf 105015105904807) (lf 105015105904807)) (node (lf 14430150867) (lf 9371954912317672259668) (lf 14430150867) (lf 14430150867)) (node (lf 132507192074417) (lf 140747018584078) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 963857191877664902) (lf 783720902222528556) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 30239992635415) (lf 8855364983772758523934) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691760790363645214744) (lf 124805308383252) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17249001657) (lf 7674701301061115166742) (lf 17249001657) (lf 17249001657))) (node (node (lf 105014032031895) (lf 954865384644313146) (lf 105014032031895) (lf 105014032031895)) (node (lf 105015844126878) (lf 7822257252446690033710) (lf 105015844126878) (lf 105015844126878)) (node (lf 123709890961569) (lf 1022438073504071728) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260681) (lf 1044936279357980728) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1187975) (lf 3244369) (lf 1153049059767681072) (lf 1187975)) (node (lf 3154485291) (lf 1008900880973791260) (lf 3154485291) (lf 3154485291)) (node (lf 120960239304844) (lf 7896134307331279798330) (lf 120960239304844) (lf 120960239304844)) (node (lf 1941613) (lf 7305586271203111387150) (lf 1941613) (lf 1941613))) (node (node (lf 14026940559) (lf 3539327) (lf 14026940559) (lf 14026940559)) (node (lf 7583703081) (lf 1035945568885194780) (lf 7583703081) (lf 7583703081)) (node (lf 51132995510293) (lf 8855473106447699329120) (lf 51132995510293) (lf 51132995510293)) (node (lf 974965) (lf 140748226986004) (lf 974965) (lf 974965))) (node (node (lf 12416458905) (lf 95666571755566) (lf 12416458905) (lf 12416458905)) (node (lf 105015911276699) (lf 9298185920734395400222) (lf 105015911276699) (lf 105015911276699)) (node (lf 8265118743802991411352) (lf 1022431474689376278) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 1153056760913395896) (lf 990874387702579222) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 123156108083344) (lf 1135020364721520718) (lf 123156108083344) (lf 123156108083344)) (node (lf 1017928977795809475) (lf 8265096203806836424750) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 1876195) (lf 124807723860036) (lf 1876195) (lf 1876195)) (node (lf 3227925) (lf 936857584882286662) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548875) (lf 3260709) (lf 1153018272636338212) (lf 548875)) (node (lf 99517413531813) (lf 1135024762902249558) (lf 99517413531813) (lf 99517413531813)) (node (lf 118210990497987) (lf 7896044232040197341236) (lf 118210990497987) (lf 118210990497987)) (node (lf 108203214782563847118798886) (lf 140753059471464) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403029131) (lf 3375457) (lf 7674737351848366751806) (lf 10403029131)) (node (lf 97318390243469) (lf 927840484519739420) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071971074416623758) (lf 9371972912422530613306) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7584210991) (lf 7305658328797149446158) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161240211) (lf 123154228576284) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 9297933719155262193694) (lf 12148170915) (lf 12148170915)) (node (lf 9003002017000365523092) (lf 1022408384273760268) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852564565) (lf 1153042460818767892) (lf 7852564565) (lf 7852564565))) (node (node (lf 51129237069837) (lf 1008905281503756340) (lf 51129237069837) (lf 51129237069837)) (node (lf 1024045) (lf 8264979109117012951084) (lf 1024045) (lf 1024045)) (node (lf 15101305045) (lf 15235022942) (lf 15101305045) (lf 15101305045)) (node (lf 115457101795695841518534718) (lf 792723705108496420) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597603) (lf 3506487) (lf 7969849215037097885734) (lf 1597603)) (node (lf 127005338427555) (lf 1144040758115811430) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047028807) (lf 8855473082258443518004) (lf 7047028807) (lf 7047028807)) (node (lf 13282160193960348811304) (lf 855771899526365196) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1171471) (lf 3359083) (lf 1153035867104346182) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 131948911968284) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132505178595529) (lf 8855446074954330406990) (lf 132505178595529) (lf 132505178595529)) (node (lf 16040714415) (lf 1153025967741452302) (lf 16040714415) (lf 16040714415))) (node (node (lf 1237015) (lf 954849991347306526) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 1008893184392478750) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 1022408384407977998) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800631) (lf 140748227002390) (lf 8523800631) (lf 8523800631))) (node (node (lf 52231030431759) (lf 123154362794038) (lf 52231030431759) (lf 52231030431759)) (node (lf 34638576148527) (lf 7822230230848925761582) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 1022425978204897318) (lf 1843297) (lf 1843297)) (node (lf 17249050849) (lf 855780696961564720) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1237127) (lf 3260741) (lf 7674728336952530599984) (lf 1237127)) (node (lf 7046897705) (lf 1008893184392282140) (lf 7046897705) (lf 7046897705)) (node (lf 15638143177) (lf 1135024762163740726) (lf 15638143177) (lf 15638143177)) (node (lf 893003) (lf 1153035863212032012) (lf 893003) (lf 893003))) (node (node (lf 7600842271574581174406) (lf 3391869) (lf 990910671586295896) (lf 7600842271574581174406)) (node (lf 131404458745999) (lf 1080977167783411740) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761491) (lf 9298239993616737894484) (lf 1761491) (lf 1761491)) (node (lf 141303419347153) (lf 675621314274443284) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3825410071) (lf 927836090298646572) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730989123407757334) (lf 8265096195010743402526) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384981) (lf 1022424877485293588) (lf 14564384981) (lf 14564384981)) (node (lf 17248985321) (lf 1153025968278323222) (lf 17248985321) (lf 17248985321))) (node (node (lf 720663361889681550) (lf 1080966174210916410) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 139650795946142) (lf 8486340039101441851438) (lf 139650795946142) (lf 139650795946142)) (node (lf 141302345441489) (lf 1022424879901212728) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195149) (lf 936853186835775550) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1187973) (lf 3424597) (lf 1153025970560024632) (lf 1187973)) (node (lf 12550774955) (lf 1135001672419213340) (lf 12550774955) (lf 12550774955)) (node (lf 1062970472298741900) (lf 7896161328929044070458) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 8389501029) (lf 720660612304289806) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879587985) (lf 94566925828124) (lf 11879587985) (lf 11879587985)) (node (lf 97318524526737) (lf 1026943867054456860) (lf 97318524526737) (lf 97318524526737)) (node (lf 119311307530389) (lf 9372026976508780085344) (lf 119311307530389) (lf 119311307530389)) (node (lf 111830139851395718072385586) (lf 7674638249566820237332) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1269787) (lf 927837185984806919) (lf 1269787) (lf 1269787)) (node (lf 104466155454618) (lf 9298239963929923944478) (lf 104466155454618) (lf 104466155454618)) (node (lf 1802394) (lf 140752723296278) (lf 1802394) (lf 1802394)) (node (lf 1024123) (lf 1153049058022850582) (lf 1024123) (lf 1024123))) (node (node (lf 11476967587) (lf 963886877550231636) (lf 11476967587) (lf 11476967587)) (node (lf 97926681115941660810297348) (lf 9371900848231422787630) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 1022435875957178438) (lf 1876069) (lf 1876069)) (node (lf 3162391) (lf 972891879459455056) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 1153025969217847332) (lf 1204357)) (node (lf 8412490009117514285188) (lf 1080987064797626464) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127007486173379) (lf 8265069185507607035956) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805324288167) (lf 6051198665889813790732) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11476885643) (lf 3514795) (lf 1153035866567475262) (lf 11476885643)) (node (lf 792728653582860428) (lf 1026919677798285340) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 9298239979323086733370) (lf 1712209) (lf 1712209)) (node (lf 8523735119) (lf 792711606051405838) (lf 8523735119) (lf 8523735119))) (node (node (lf 83417800140907063963435012) (lf 131950321729564) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 837768498751226002) (lf 7895990176750040891422) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52232775720983) (lf 1022424876948422668) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007269) (lf 7010456384819777716246) (lf 2007269) (lf 2007269))) (node (node (lf 6241361941) (lf 1035926879268028468) (lf 6241361941) (lf 6241361941)) (node (lf 8388976669) (lf 9371900847131911159852) (lf 8388976669) (lf 8388976669)) (node (lf 53332690001999) (lf 1022413883442593828) (lf 53332690001999) (lf 53332690001999)) (node (lf 140754603131118) (lf 990882088713158692) (lf 140754603131118) (lf 140754603131118)))) (node (node (node (lf 303109) (lf 3309881) (lf 891803991993270310) (lf 303109)) (node (lf 1035923583082487942) (lf 1144046255673950320) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5973352521) (lf 1026922976333217846) (lf 5973352521) (lf 5973352521)) (node (lf 16175145191) (lf 990879888347725836) (lf 16175145191) (lf 16175145191))) (node (node (lf 81605370723237347941498886) (lf 3408241) (lf 990900775981645894) (lf 81605370723237347941498886)) (node (lf 97318524510375) (lf 954865381221548060) (lf 97318524510375) (lf 97318524510375)) (node (lf 16174948553) (lf 9298194954321929224270) (lf 16174948553) (lf 16174948553)) (node (lf 13577312605488510992464) (lf 1153030365788028942) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 84023517546404981246148614) (lf 1035914784774340638) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002839869819446395028) (lf 1134993975837900830) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108004270019068054) (lf 1022424877082640398) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2089207) (lf 8117315072439892623382) (lf 2089207) (lf 2089207))) (node (node (lf 86441664369572064459407374) (lf 131950321729590) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638307647519) (lf 837765192095285294) (lf 34638307647519) (lf 34638307647519)) (node (lf 53332555800657) (lf 1044959919260631078) (lf 53332555800657) (lf 53332555800657)) (node (lf 3449251) (lf 990888685782925360) (lf 3449251) (lf 3449251)))) (node (node (node (lf 598023) (lf 3211591) (lf 1153030368069730352) (lf 598023)) (node (lf 15637749927) (lf 1134993975837704220) (lf 15637749927) (lf 15637749927)) (node (lf 15906611409) (lf 1135032458745249846) (lf 15906611409) (lf 15906611409)) (node (lf 109412288176133264657432618) (lf 1153049057351761932) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3288473615) (lf 3506557) (lf 140752253075548) (lf 3288473615)) (node (lf 8781505959783715651726) (lf 1008922871206674460) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728659) (lf 8855446079352376918102) (lf 1728659) (lf 1728659)) (node (lf 132506789224625) (lf 828750302298963988) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5973155865) (lf 1035922481221517356) (lf 5973155865) (lf 5973155865)) (node (lf 11511025036863824265240) (lf 8855401012569777553438) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564384921) (lf 140752723279892) (lf 14564384921) (lf 14564384921)) (node (lf 16443580601) (lf 891795195900248086) (lf 16443580601) (lf 16443580601))) (node (node (lf 855771350710796430) (lf 1144016568994218042) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228325425) (lf 7896134300734210031662) (lf 4228325425) (lf 4228325425)) (node (lf 1153045214430691536) (lf 1022424880303865918) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3162383) (lf 1044939577892864062) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253521) (lf 3539287) (lf 1153029269094957112) (lf 1253521)) (node (lf 11745452171) (lf 837765192095219740) (lf 11745452171) (lf 11745452171)) (node (lf 44535523106831) (lf 8855392020763685584954) (lf 44535523106831) (lf 44535523106831)) (node (lf 1974509) (lf 792721504877281294) (lf 1974509) (lf 1974509))) (node (node (lf 1204243) (lf 95660598853639) (lf 1204243) (lf 1204243)) (node (lf 132503030833321) (lf 1144037459110920220) (lf 132503030833321) (lf 132503030833321)) (node (lf 134705007239381) (lf 9372026978707803340900) (lf 134705007239381) (lf 134705007239381)) (node (lf 2007219) (lf 8117396136133673811988) (lf 2007219) (lf 2007219))) (node (node (lf 102815008776339) (lf 1080959577141149742) (lf 102815008776339) (lf 102815008776339)) (node (lf 483381) (lf 7600842279266732589100) (lf 483381) (lf 483381)) (node (lf 68725987057749) (lf 1044959918455324698) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020088513050675347548) (lf 936836693758705690) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12013887651) (lf 1035944471588290644) (lf 12013887651) (lf 12013887651)) (node (lf 15369543875) (lf 9298167915131978907694) (lf 15369543875) (lf 15369543875)) (node (lf 107598678076771388835266596) (lf 1022435876628267088) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293463) (lf 140751448309840) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 792724800190939174) (lf 1204359)) (node (lf 1368103) (lf 1144037459580928096) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 9298113875234985246772) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394310) (lf 720658413146783756) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9887580933094851559428) (lf 3457381) (lf 1153042463637340222) (lf 9887580933094851559428)) (node (lf 1062944631225090188) (lf 1144013269854748700) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396644407632502259728) (lf 8855392031758801862734) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114734831) (lf 7674674275065304383502) (lf 17114734831) (lf 17114734831))) (node (node (lf 117108257235091) (lf 139646903238684) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339638464533) (lf 9371729702649489375262) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151174) (lf 1022438071088152588) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549845) (lf 792721505414152214) (lf 16980549845) (lf 16980549845))) (node (node (lf 34636696870935) (lf 1144013270325116980) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341791) (lf 9298185928430976794668) (lf 4228341791) (lf 4228341791)) (node (lf 53332689936415) (lf 1022431475628900388) (lf 53332689936415) (lf 53332689936415)) (node (lf 140204243271870) (lf 828753601639153702) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1351813) (lf 3506491) (lf 990883183795601446) (lf 1351813)) (node (lf 3288670247) (lf 774706000279355420) (lf 3288670247) (lf 3288670247)) (node (lf 14027399367) (lf 1135020364117164086) (lf 14027399367) (lf 14027399367)) (node (lf 16175145189) (lf 6494001588452941152268) (lf 16175145189) (lf 16175145189))) (node (node (lf 113810124972175) (lf 3391859) (lf 972891875030270032) (lf 113810124972175)) (node (lf 97318524477583) (lf 1035930175722176540) (lf 97318524477583) (lf 97318524477583)) (node (lf 132506252353681) (lf 8265105231896812109908) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488242360368) (lf 972855591146553358) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 118208171532435) (lf 1134993976576671774) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638441930775) (lf 9371783745845017919518) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777753) (lf 1022438071222370318) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 7010591492808599076886) (lf 17114783959) (lf 17114783959))) (node (node (lf 88521357582479) (lf 139646903238710) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015911243935) (lf 1080959575597170734) (lf 105015911243935) (lf 105015911243935)) (node (lf 1585320401457315920) (lf 1022424879364341808) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3383707) (lf 855785095008075832) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598041) (lf 3342663) (lf 972874282844225584) (lf 598041)) (node (lf 12416589993) (lf 94561624227868) (lf 12416589993) (lf 12416589993)) (node (lf 14832672909) (lf 1144040757645852726) (lf 14832672909) (lf 14832672909)) (node (lf 1958115) (lf 720658413281001486) (lf 1958115) (lf 1958115))) (node (node (lf 5436219409) (lf 3408255) (lf 5436219409) (lf 5436219409)) (node (lf 3288719405) (lf 1135023662652096540) (lf 3288719405) (lf 3288719405)) (node (lf 46734814781461) (lf 8855473100950141190230) (lf 46734814781461) (lf 46734814781461)) (node (lf 8892402629997261095088) (lf 972865490375082004) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14563877015) (lf 1135001673158066220) (lf 14563877015) (lf 14563877015)) (node (lf 1531963) (lf 8855446048566051340318) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 1022413882503069718) (lf 14564368585) (lf 14564368585)) (node (lf 17248755897) (lf 8117540252421261557782) (lf 17248755897) (lf 17248755897))) (node (node (lf 1008894837821472912) (lf 1026933973798649934) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4765294659) (lf 8855364992568851546158) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214162190496) (lf 1022425980218163268) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3293455) (lf 990899680899203140) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1646745) (lf 3277145) (lf 8117540271112959230008) (lf 1646745)) (node (lf 1417261) (lf 1008901980485435420) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465414) (lf 8855401027962940342330) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676909) (lf 936836692953399310) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659219) (lf 98965106622492) (lf 10134659219) (lf 10134659219)) (node (lf 8855234388183685070992) (lf 1135033558256893980) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 134704738771093) (lf 9372081023002843512934) (lf 134704738771093) (lf 134704738771093)) (node (lf 1859795) (lf 855765299369590804) (lf 1859795) (lf 1859795))) (node (node (lf 12550660251) (lf 98964972421172) (lf 12550660251) (lf 12550660251)) (node (lf 8389091381) (lf 6862999537914772619308) (lf 8389091381) (lf 8389091381)) (node (lf 1567305453124878364) (lf 124806382223408) (lf 1567305453124878364) (lf 1567305453124878364)) (node (lf 140754468896988) (lf 1044923084815794202) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 88253503491431971867082756) (lf 1144030862511161428) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369674949) (lf 9372026949020989390894) (lf 15369674949) (lf 15369674949)) (node (lf 128108474179749) (lf 140752723771472) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244315) (lf 120957017243740) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 548871) (lf 3178789) (lf 140753058922600) (lf 548871)) (node (lf 99517413499043) (lf 1080981567239487574) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217785703672605851654) (lf 1080962874132054068) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 140752723869788) (lf 1892455) (lf 1892455))) (node (node (lf 1812045835) (lf 3277151) (lf 1153049060304551992) (lf 1812045835)) (node (lf 97318390292645) (lf 1144009971319816220) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967695) (lf 9298167921729048674362) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211047) (lf 140748226936846) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013723795) (lf 116557158711324) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 6420241643651337650206) (lf 3691421747) (lf 3691421747)) (node (lf 8117540287063797563540) (lf 1022401787203895308) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389566565) (lf 1153035863748902932) (lf 8389566565) (lf 8389566565))) (node (node (lf 1946378261) (lf 954862085975212084) (lf 1946378261) (lf 1946378261)) (node (lf 434205) (lf 1135001672419295276) (lf 434205) (lf 434205)) (node (lf 1810645) (lf 124808529707088) (lf 1810645) (lf 1810645)) (node (lf 14093884496544902529086) (lf 1153025968546758682) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597579) (lf 3408183) (lf 8560118003799113007142) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 1080990363466727526) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4899528773) (lf 9298167918430513791028) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243941) (lf 747685508469276684) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11610988683) (lf 3506535) (lf 8560262135479863541828) (lf 11610988683)) (node (lf 34637904994319) (lf 123151745204252) (lf 34637904994319) (lf 34637904994319)) (node (lf 16174948559) (lf 8855401038958056620110) (lf 16174948559) (lf 16174948559)) (node (lf 16040911023) (lf 7969849201842958352398) (lf 16040911023) (lf 16040911023))) (node (node (lf 7822230218758660702340) (lf 810734803405406238) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973625493) (lf 927828389891850270) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415303) (lf 1022399588314824718) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 990879889018814486) (lf 2023543) (lf 2023543))) (node (node (lf 34636696838159) (lf 116557292929078) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228243487) (lf 9372026947921477763116) (lf 4228243487) (lf 4228243487)) (node (lf 69825364353055) (lf 1022418281623388198) (lf 69825364353055) (lf 69825364353055)) (node (lf 17249067233) (lf 1044926383753330726) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 319495) (lf 3547567) (lf 7969849220534656024624) (lf 319495)) (node (lf 7046766629) (lf 927828389891653660) (lf 7046766629) (lf 7046766629)) (node (lf 15638012101) (lf 1008923970718318646) (lf 15638012101) (lf 15638012101)) (node (lf 8855486620552901755048) (lf 855760901323079692) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 6420178585566483398790) (lf 3187075) (lf 1153042464845299792) (lf 6420178585566483398790)) (node (lf 105015105904783) (lf 963883575726948380) (lf 105015105904783) (lf 105015105904783)) (node (lf 1745107) (lf 9371972926716181774420) (lf 1745107) (lf 1745107)) (node (lf 141303419363537) (lf 1153049057485979662) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 963857191810515078) (lf 810742499852582956) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638307581975) (lf 9298086841542593069086) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691792317210438467608) (lf 1022407285298987028) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577798361) (lf 7969849206241004863510) (lf 16577798361) (lf 16577798361))) (node (node (lf 105014032031887) (lf 963872583899070522) (lf 105014032031887) (lf 105014032031887)) (node (lf 139650796044462) (lf 7896044228741662457902) (lf 139650796044462) (lf 139650796044462)) (node (lf 141302345474257) (lf 1044959919931719728) (lf 141302345474257) (lf 141302345474257)) (node (lf 3293449) (lf 140749837697080) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1253511) (lf 3260753) (lf 7674701319752812838968) (lf 1253511)) (node (lf 3959808043) (lf 1026915279751708700) (lf 3959808043) (lf 3959808043)) (node (lf 129756332327052) (lf 8855364999165921312826) (lf 129756332327052) (lf 129756332327052)) (node (lf 7584194661) (lf 8117243010447808053262) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805715085) (lf 116557158711303) (lf 10805715085) (lf 10805715085)) (node (lf 7583703057) (lf 1080981565829988380) (lf 7583703057) (lf 7583703057)) (node (lf 102762974726248130400632900) (lf 9298194964217533874272) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958547) (lf 6789140490831622602772) (lf 958547) (lf 958547))) (node (node (lf 14563942553) (lf 837765197128482862) (lf 14563942553) (lf 14563942553)) (node (lf 105015911211163) (lf 9371972897029367824414) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832787611) (lf 1022435872735952918) (lf 14832787611) (lf 14832787611)) (node (lf 1108019664322756792) (lf 8560280124589605617686) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1335331) (lf 1135020364855738446) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 8412670156396781273134) (lf 1613893) (lf 1613893)) (node (lf 1892579) (lf 1044959921273897028) (lf 1892579) (lf 1892579)) (node (lf 3277077) (lf 108862389338182) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286739) (lf 3309861) (lf 7231952429390097743908) (lf 286739)) (node (lf 125905692598437) (lf 1144031962157006934) (lf 125905692598437) (lf 125905692598437)) (node (lf 127007486189767) (lf 8855274923874838855732) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563297027211302) (lf 720654015100207116) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11476770955) (lf 3408225) (lf 891817186132803646) (lf 11476770955)) (node (lf 130304007577765) (lf 954862082686615580) (lf 130304007577765) (lf 130304007577765)) (node (lf 130855844044942) (lf 8855473085556978401338) (lf 130855844044942) (lf 130855844044942)) (node (lf 8523735143) (lf 1153012773601722382) (lf 8523735143) (lf 8523735143))) (node (node (lf 7748434236364146507923) (lf 123154362794012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 783713200205316126) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834291348) (lf 1022413881831981068) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7852564533) (lf 140747421237268) (lf 7852564533) (lf 7852564533))) (node (node (lf 6241361947) (lf 1026919680013271092) (lf 6241361947) (lf 6241361947)) (node (lf 1024029) (lf 9297996777246626889772) (lf 1024029) (lf 1024029)) (node (lf 139103322218709) (lf 127558583844968) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304358953199) (lf 828752502127525924) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 7158066364012550996100) (lf 3522871) (lf 855775194974240806) (lf 7158066364012550996100)) (node (lf 783718705347707014) (lf 1144040758250029158) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5436416069) (lf 9298239976024551850036) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404901) (lf 882793497290637324) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 43433863667727) (lf 3457387) (lf 8117540278809540624454) (lf 43433863667727)) (node (lf 91277957943850287122169870) (lf 138546787041308) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132506252353743) (lf 9298167932724164952142) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372026984762097385646) (lf 1153029266276384782) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 47832447049751) (lf 954849991481524254) (lf 47832447049751) (lf 47832447049751)) (node (lf 828761849185206420) (lf 1026907583170396190) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 135804116066455) (lf 1022413881966198798) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798679) (lf 8117306065240637866006) (lf 7986798679) (lf 7986798679))) (node (node (lf 10551960982613777399830) (lf 125353251864630) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 34638576148511) (lf 8264952088618760306734) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690051161) (lf 1022431475763118118) (lf 53332690051161) (lf 53332690051161)) (node (lf 17248952545) (lf 882802294725836848) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1368199) (lf 3293509) (lf 1153029268558086192) (lf 1368199)) (node (lf 11342766245) (lf 1026907583170199580) (lf 11342766245) (lf 11342766245)) (node (lf 14832771269) (lf 1080987063388209206) (lf 14832771269) (lf 14832771269)) (node (lf 892971) (lf 1153040261258608652) (lf 892971) (lf 892971))) (node (node (lf 7600842271574514024582) (lf 3416479) (lf 8560280160873489334360) (lf 7600842271574514024582)) (node (lf 7010555477762724118670) (lf 1135020364117164060) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134467) (lf 9372026969911710318676) (lf 14430134467) (lf 14430134467)) (node (lf 141303419347121) (lf 720660612706942996) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5972893719) (lf 954857687928700972) (lf 5972893719) (lf 5972893719)) (node (lf 93696104730988573316399126) (lf 8855392005370522796062) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622509769) (lf 1022425976996937748) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248985305) (lf 8117450180428713984022) (lf 17248985305) (lf 17248985305))) (node (node (lf 855771900802187414) (lf 1135009369605242938) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1144019321196232862) (lf 8855274920576303972398) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 123709622460577) (lf 1022431476971077688) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244301) (lf 972881983854805054) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1253509) (lf 3424599) (lf 7969876246530466807864) (lf 1253509)) (node (lf 11611234443) (lf 1144008871808172060) (lf 11611234443) (lf 11611234443)) (node (lf 1695823) (lf 8265096210403906191418) (lf 1695823) (lf 1695823)) (node (lf 8389500973) (lf 7010456380421731205134) (lf 8389500973) (lf 8389500973))) (node (node (lf 14027071633) (lf 94567060045852) (lf 14027071633) (lf 14027071633)) (node (lf 132503030849709) (lf 1035951066443415580) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510330785941) (lf 9372081019704308629600) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023669) (lf 1153018271562596372) (lf 2023669) (lf 2023669))) (node (node (lf 10404098780955983101962) (lf 927837189810274350) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 104466155389082) (lf 9372026940224896368670) (lf 104466155389082) (lf 104466155389082)) (node (lf 14765670554) (lf 124805308432410) (lf 14765670554) (lf 14765670554)) (node (lf 1040507) (lf 792721505682587674) (lf 1040507) (lf 1040507))) (node (node (lf 12013838499) (lf 1008922873824018516) (lf 12013838499) (lf 12013838499)) (node (lf 11953940565910645915652) (lf 9298122879135705120814) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 57731139018789) (lf 124807858077766) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211543) (lf 990906277968969808) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 6789194543922755797030) (lf 1335429)) (node (lf 8412526037914533249156) (lf 1080987064931844192) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023044291) (lf 8855364995867386429492) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608413863) (lf 6493920523659648335884) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 765696608578928779) (lf 3375461) (lf 972881979425620030) (lf 765696608578928779)) (node (lf 1062946280693907620) (lf 1035926877187244060) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192783) (lf 9372026955618059157562) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735087) (lf 1153018271159943182) (lf 8523735087) (lf 8523735087))) (node (node (lf 83418980732527781374738436) (lf 131950455947292) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1482805) (lf 8264925058224903012382) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 1022425976460066828) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007253) (lf 8117261029244364079126) (lf 2007253) (lf 2007253))) (node (node (lf 6241361933) (lf 1035926879402246196) (lf 6241361933) (lf 6241361933)) (node (lf 1564735) (lf 8855401020266358947884) (lf 1564735) (lf 1564735)) (node (lf 69825498701911) (lf 1022418281489170468) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153061708850118846) (lf 90170691665956) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 565253) (lf 3391803) (lf 1153030367398641702) (lf 565253)) (node (lf 1035923583015338118) (lf 1144046255808168048) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047094345) (lf 1080966172666970166) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404841) (lf 87970326233100) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 81605370723245044590043142) (lf 3441009) (lf 1153042464174211142) (lf 81605370723245044590043142)) (node (lf 105015240155307) (lf 963872580610506780) (lf 105015240155307) (lf 105015240155307)) (node (lf 16175079633) (lf 9298239990318203011150) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488510992432) (lf 8117504219226196017166) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 84023517546408279848181766) (lf 1080950780913909790) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1098977826827436180) (lf 1144001175226859550) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076770979996205891734) (lf 1022425976594284558) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023655) (lf 1153012774138593302) (lf 2023655) (lf 2023655))) (node (node (lf 88521357615255) (lf 131950455947318) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216672815) (lf 963865983540707374) (lf 69823216672815) (lf 69823216672815)) (node (lf 12986944728738600517712) (lf 140752723427366) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3482023) (lf 96767761432624) (lf 3482023) (lf 3482023)))) (node (node (node (lf 204817) (lf 3227975) (lf 7969930285327948841008) (lf 204817)) (node (lf 11879653541) (lf 1144001175226662940) (lf 11879653541) (lf 11879653541)) (node (lf 14832771213) (lf 1144039658134208566) (lf 14832771213) (lf 14832771213)) (node (lf 1958125) (lf 720657313769357326) (lf 1958125) (lf 1958125))) (node (node (lf 5435957263) (lf 3539325) (lf 1153049062720471132) (lf 5435957263)) (node (lf 8781505959783715618958) (lf 1026937269984591900) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1744981) (lf 9298167937122211463254) (lf 1744981) (lf 1744981)) (node (lf 141303419117745) (lf 855771900063236116) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10268893333) (lf 1080958477495304236) (lf 10268893333) (lf 10268893333)) (node (lf 12416622761) (lf 9298122870339612098590) (lf 12416622761) (lf 12416622761)) (node (lf 123709622493385) (lf 124805308399638) (lf 123709622493385) (lf 123709622493385)) (node (lf 16443449529) (lf 8117504223624242528278) (lf 16443449529) (lf 16443449529))) (node (node (lf 123705863954585) (lf 954876379760590926) (lf 123705863954585) (lf 123705863954585)) (node (lf 466993) (lf 8265069182209072152622) (lf 466993) (lf 466993)) (node (lf 1013430876934635680) (lf 1022431477373730878) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211535) (lf 140750240350270) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1384593) (lf 3178841) (lf 7674737348549831868472) (lf 1384593)) (node (lf 12550758563) (lf 927837185984806940) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784527) (lf 9371900854828492554298) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175177901) (lf 828750301896310798) (lf 16175177901) (lf 16175177901))) (node (node (lf 1543675923) (lf 95666571690012) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833297) (lf 1135032458745249820) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510599237781) (lf 9372081021903331885156) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023651) (lf 8560117993903508357140) (lf 2023651) (lf 2023651))) (node (node (lf 10671579283) (lf 1135002772535476270) (lf 10671579283) (lf 10671579283)) (node (lf 483373) (lf 8264925065921484406828) (lf 483373) (lf 483373)) (node (lf 53332555767837) (lf 140752723329050) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719069) (lf 972865490777735194) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8338730055520019054755) (lf 1080980467862077524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182403) (lf 9371954891426951331886) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307766132933) (lf 1022438075651555408) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326231) (lf 990910676015480920) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1335431) (lf 3440943) (lf 8560081975002093977638) (lf 1335431)) (node (lf 56628540203047) (lf 1144037459715145824) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466154191170060422) (lf 9371900851529957670964) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394278) (lf 6493929530858903093260) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9887652990688889487364) (lf 3359079) (lf 140750239809598) (lf 9887652990688889487364)) (node (lf 1062946280693858444) (lf 102258474139676) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396716465226540187664) (lf 9371900865823608832078) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175194319) (lf 828740403070435342) (lf 16175194319) (lf 16175194319))) (node (node (lf 117110136283283) (lf 139647037456412) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557072917) (lf 6862999530218191224862) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038939215151126) (lf 124803965763596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549813) (lf 828750302433181718) (lf 16980549813) (lf 16980549813))) (node (node (lf 52228882915351) (lf 102263507337270) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341883) (lf 9371972904725949218860) (lf 8523341883) (lf 8523341883)) (node (lf 69825498701855) (lf 1022435873675477028) (lf 69825498701855) (lf 69825498701855)) (node (lf 17249067261) (lf 855775199403425830) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1613957) (lf 3350935) (lf 140748629196838) (lf 1613957)) (node (lf 3825541159) (lf 783713199668314140) (lf 3825541159) (lf 3825541159)) (node (lf 14564270279) (lf 1008922871206674486) (lf 14564270279) (lf 14564270279)) (node (lf 15638241481) (lf 6789194529629104635916) (lf 15638241481) (lf 15638241481))) (node (node (lf 96217938911371) (lf 3424627) (lf 8560262142076933308496) (lf 96217938911371)) (node (lf 105015240155279) (lf 1080966172666970140) (lf 105015240155279) (lf 105015240155279)) (node (lf 8855446076609906933904) (lf 8855401042256591503444) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312604388730732592) (lf 1153040261392826382) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 711652314142883974) (lf 1144001175697211422) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 31339772698647) (lf 7896134291938117009438) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 124804099981326) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781975) (lf 7674674279463350894614) (lf 16577781975) (lf 16577781975))) (node (node (lf 105014166282391) (lf 139647037456438) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200551866543) (lf 1135002771930923054) (lf 140200551866543) (lf 140200551866543)) (node (lf 1585320401323098192) (lf 1022425978875985968) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3178761) (lf 936849888300892216) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598057) (lf 3457359) (lf 1153040263674527792) (lf 598057)) (node (lf 15637815465) (lf 837764092583575580) (lf 15637815465) (lf 15637815465)) (node (lf 15906414733) (lf 1135039055815114806) (lf 15906414733) (lf 15906414733)) (node (lf 1958059) (lf 6124994650483552600078) (lf 1958059) (lf 1958059))) (node (node (lf 9731956877) (lf 3441023) (lf 9731956877) (lf 9731956877)) (node (lf 62125695688749) (lf 1144030862041055260) (lf 62125695688749) (lf 62125695688749)) (node (lf 51133264076869) (lf 9298239994716249522262) (lf 51133264076869) (lf 51133264076869)) (node (lf 9445818464107209818288) (lf 990879888884596756) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10805780629) (lf 1144008872278605868) (lf 10805780629) (lf 10805780629)) (node (lf 4228341787) (lf 9298167906335885885470) (lf 4228341787) (lf 4228341787)) (node (lf 14564368537) (lf 1022421579084578838) (lf 14564368537) (lf 14564368537)) (node (lf 15638143161) (lf 972859989193064470) (lf 15638143161) (lf 15638143161))) (node (node (lf 123156108132504) (lf 1035941173053407310) (lf 123156108132504) (lf 123156108132504)) (node (lf 13356277955) (lf 9298086850338686091310) (lf 13356277955) (lf 13356277955)) (node (lf 9445746396616225063072) (lf 1022431477776384068) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3326223) (lf 107762877710404) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1646761) (lf 3342681) (lf 990893079400251448) (lf 1646761)) (node (lf 3288703013) (lf 1026916379263352860) (lf 3288703013) (lf 3288703013)) (node (lf 100949364644900102929465358) (lf 9298122885732774887482) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2072813) (lf 972865489972428814) (lf 2072813) (lf 2072813))) (node (node (lf 10403094675) (lf 8925921308) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026328720) (lf 1144040757645852700) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 121510330671253) (lf 9372081028500401651824) (lf 121510330671253) (lf 121510330671253)) (node (lf 1859763) (lf 1153025968144105492) (lf 1859763) (lf 1859763))) (node (node (lf 12550627475) (lf 98965106638900) (lf 12550627475) (lf 12550627475)) (node (lf 3959791645) (lf 8264952087519248678956) (lf 3959791645) (lf 3959791645)) (node (lf 1567320846489067548) (lf 124806919094328) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 140754468831452) (lf 140748227035162) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 88255274378863047984037892) (lf 1144030862645379156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 9372080992216517935150) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041039229124) (lf 124809066037336) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277083) (lf 1044956070567280732) (lf 3277083) (lf 3277083)))))))
set_option maxRecDepth 524288 in
private def p40133 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x492640487c08f8b01843e2887ca48f491c3e1487b90f6491e4618864a48b0c5c1ad524380960b62405c8c3101549065118a25010148fe0728080a47b05a4040523b8aa214d291cc6a105a9143e26683e30835141e28386f30a1d48de354879d246b1be42b452338af216ea918c0ef03c601f425f51b98d5646e2917c73b0d461e5a1a7c733069d48b607681e2a4572314437522982d20974913c0f10101489645d88a4a447106430e52218ae21be43ce521f880637ca90ed1ad0cc5486e0ef8d90a32b19ac8ca5219919e223a3dbc5e30f6d485e394868f0f09485607180c8a4271bf42b7434f825e0d3a908c4030c15483e37a83110a0a0fcc017520d8c4e1ada905c17d06dd4826253848ca40f111c04050e1898e161c2b750dda1ba43823fcc8c70ff148163e28060a1bb09dc13c90dc906b222441a51e98a9647a2901c3450565480633a86d8915f1a243c24655915e19528ffc69d0f2947f633b91c6a3f71bcc2b451f98e7a1e528fbc76d0e561e228fad11106e547ce269802ea3e3131c2b447b38f6623328f7c2730cc547b613983bf0d561e7437d8372a3d7031424751c5a38a21ba8f4c4c50a69479e13983bf0d560dac8f2c6fb0f39478e0c0911123bd47863b7878aa3bf09e40c08370a3bb01e403e81dca3b71a543c551d983be40128ebc69d0f35475634f8fa691271cb43c447b98f72224a8e9c6ab0f3947460828146a39f05f41b851cd8a7e147a8e5c18b1c8d132626484cb005d47261e0879c85ff097c17c42fb85fe01dc17d4539815a123a299c5390df214ca3c3c6970ede1cb41db8786a38f1a7c33151c5918a237a8e1c76f0eea208c8df51c188321cfc311849309120b2407280c6a37f1dbc394868f0f0d46f62f1860ea377179c35284190e7e188a8dcc3bf0f2d46de12a824f0c0122b62f385eb04611ef63de88ad0ca946d615d8300a3670b8c35b51b18c4e18328d7d18711bd46b62f485eb005d46ae39585a10f091dfe33f877ea35305d40bc802ea34f1adc8d2c8cd119e22d28d1d0e51165468633588210d6e467e40e88db116546763418fa6a337125424751998d12465e3b78786a32b0b8c35d51938cf6198a8c8c5e50e3619e4300518f83e608da8c6c27305a945de2f2867d1f4d208e8bb88d88f771eec411518b87ae0d228c4c81f230f2314451518584ce0ab2410c26505be0ab23dbc4030c1d1ed62f186850f0e236446f88e10f7a1ed43db88b31146208430782ad0562100432780ad0916125435d518381d20c028c0c26706120d828bfc4c30a39436e26390da8f0b1dbc3c2517d8ae615a28bdc58f0e3a1de28bcc26705c20ab28bbc8db119545d645d8820a2e7208445d88e0a2e3033c066802300ea05028b7c22f0d4e08ca8b6c04f045e1a9c891516b80c220cc3e2c8b10f8945a61ef841c867300f412781eb042d0cbe19786f50671459e07681e482e713342b5417182e600240b8410182060404381516586160daa8b1c03b0e2e1c640955161807a09a40f683030c7a08528afc6fb0e0214c28aed15d1f5609347dc515d8492092c7e2515b8076058404051598c2e110489d51578bce1864331515583d608528a9c719066545467e5842d1fa9452e128824f052d3f868a58fe1085e3fca8a7c67b0cea191a8a6cd850852361a162c2c506ce07c413d514b886e10cc7ec5149887610f42314fa784da198a7ccc6a50cc50006006800109ca0fa27c5cf8b1f4e08ec7cc4f8b8482091c7c5513b809e44ea8a3c04f04a602028a2c0ff0245450e1e286ab0791450607f8161024544fe055913d84d21a0c331513b846600b420f513982ca076a89bc0510882020289ad0070d663fd2899c5e70e761c0a898c35b225f1c6419b512d81fe0c9c091512b815644a63418296a24f039c0ed40ab807202aa404c8c9101144860279120a247093c891512582ca078a891c04f03d608ca890c233002e0202429c8c710a5447e2598080a23b19e438d877aa2331dbc39683b90f1944362258080a21703f409450f5898e43be2c08568999301d42b24c59898614fc28e4ba195f643bc5b48cfb17420e5c62c872d22323374886910b191e1dbc2cb878911b21ef41c18cf921ea22342b685891992446e29f85b8a23343bc5b48afb221a43a288bc6ad092544560bb817b005d20de3b783090e5a0d8441b8786a22744042db51118e0215c2887c27704f207860f08570a21b05f48864ba195f643bc5b48ba1221b0de46475109882600ba87ac5730aee43d25d0c17d071644245d0826d06e5442e884838b174209b41b8510986160e1c6165107815a0742882c30b066d440e29f85b6a1ff17942ff50fb8fe2230c3ec50f38cfe1e04379856e908b1eec42250f1888a1d82877d0ef19f243fc2b98afb19f643bc67c859f03320de464790f107162e8487d85b921e64406872888ca1ff1c4c33f8780a1fb04bc0d750fb95f61c4c2d6826d03be0e1c616830b06e216242b38cc91b1a14fc381873919b943e61fa802ea1ef08442f283fd0c0943d666484c70add43ce3b787890e5a316241bc8dd119e20da878c3b918b143be1c78afaa1db1f544638860a1d705f4874c4cd0ae1439e1ef843b0e2a1c5c1ff50e591b62362871c71d0f0143862b7870106e1437e2668568a1bb15bc0f0c4d309aa00ba0efc1df00ea078286dc5890ad1436603a807b0605) (q (ReplayFast.packedGroup 6 0x1e322f9c5e10be517d62f085f49ee719dc7b952918bd24a4292ec04d24b948560259214a067179c81952c3894e4a2a90cc675243111b633a846c8a1f0144287518f809e463a8b6c24f22d945be027916ea36f17948db516980a245a28e8c04d23a146ae34a91aaa2ab093c8aa42c5812a0b128a0c03b2281456612a9158a28b00ec8a2422f809e08ba118c04f046108ce0278232846f013c11b441f80a2107a211c05108451076028841c8837014420d442180a2108211ac04f0469085601e8214a1e7162c87941f78bd607da1f2c5e907c904a601d8128824b00ec09241238076048a065c04b0195033e02580ce8c47179c311510b8076442a0a0c04d0281050e0268142828f01340a34145809a0512066c04b0199031e02580c68193012c06441278076049a09fc04d027d04ae01d812a8c03179430046218bce188230fc5e70c3d18762f3861c842700f4109421b807a086a10bc03d042d086601e821887ff00fc1ff46038bca180a302c5e50c0949d63389274914719dc45148ad809e22b2873c03f21cd4b062c18568a57f1cd43ca52bd818e024c33152bb80c204543f187c0a5734ae417082e316f14ae65fd82dd17494ade20f85e907c61c0a95ace1d1d92061478952b38e06043c95652b18cc209e413b8703255f133c268802ea55b198404b91aca5571a3c30652a984d2039407582d322460a62953c6f10dee1d82952c04b009e0b4a951c7150bca18043b1825925194a862d28ca8a53f1c5431e8760a4471ce434f85e70c6a488a94bd29700a214ca94ec7170abe1d927b9c2f71ee543c675682a5206117fe38a90f10bfd4a6e39c85350de61d9294cc7390e2e15343b24f959fba17bc7ca52978e7214cc29a83e3083949c6262850a8ed71c5c93847698ed21bbc3b55295a4ca177a949c16703c94a4621f844507c949962b09264a51f05740ad8764a51b1d843b1816906b54a2e34f848ea5131c5c2638702a50f38b476b81931fa14a16755909308ea423a90cc69f094e1b7a7b9c69f09621b7a452c5e30d261cc44524ed991fe15ec4d248cda4322332452c21f0c19149637985250ec90ad62f38ed880c7018c45182b5114a0e341bd894a914b3dcc03182b504e6229293cc6f70cc5404639a91b888db00e401f84b708d9018e15a806324f21bdc9429011250224ec6ed52858dee47fc1e3527980c6198415a8f731149272e0c28d6e914b00e401e838d25060a744a3486f880637ba031c2b51ee649e4437878300c6005c038893b045e0f1c76c9031114a0dec4b348a586f6272c10f899e90df49e401f927500c6005c038822f1db221bc1d283a912c521be0318071002e08bc437928312c121be4379283132921be34b8729237e238445d88a52506263c4be821f10dd4a0e01d803d224149e693c900b25030dec4e95279a01600ec01e899d22431c648824f7387120ad2248c69f095e124276cc6350e6e40ca717ca0b043a0b6c1564a0b8c6a1a6c36d485f9176217a49dc3a9073e259a40fc03b007200fc76c8e2f030a3dca3cbc5230e050ad693c86f70cba1bfc37882b50c6a01bc036803b007a01c4039881f1146256c4dc91210f2e0e144cd83350ebe0ddc4e7893b2506360249dc9b90dee1bf4037801500c64a041de893b027e355c29a812f14154a0e036803b007a09cc18582d9066a0dcc0dc9138a50301bc03683bd03b549fe18a8702a4f3207c45186a112b647bc83ac377139d1e5e1cb83a50f2e28e2451c039007a0bbc1348298903f0ad431a8a2912ee1a4c312803f24ea28842f0907513721cc410f860d1146231440f927f24f2256c3c5c2dd0f1549fe4bb806d007200f403882db05f20ab4131829ca4fb0c1c1a98348a4f7197c36f5075875241d439a8a38903b236c40e5279807200f414f5277847636d2930c06124c2028a843c69f095e1b6283ac397075228e4808c69d0f2d0ad64dc82b5007e49d48088a20a0671a6c30f50118e32266c037803d007e01c41a9835b210e40442f79074856b0ad451c900b8e6a47fa15ac2b513ca1a7c25386d890df178401e803f201618342f790328f17099415642b5856a166c2d08a191416183e39c85510ec10ad615a8a190d2a1dbc01f92751442178493d869b0d4228a44bb872907521e3447088df11762314452886f0c1e1d842a8878b24f1183e93b89b9043e183a93dc2b5143212dc36c52798a7a15442ac8a0b13f21cac8bf52778e6e1ce4514878b8806282a15ac5ad0f161a8415a86d88f1716b415a86d90dc6197c3c552758bca49d215aca19094e279424a82b4a4eb1c5431e85fe8f1701b401c803d00e20a7417c42b58b361a543b78039007e11ac93a92170f161e1451483a90e4e179c31a869b0c3e25dc36d82b50cc549d62b988d991b2236c44685baa4e71534298489d91762272938c5590a1549be347860a8f87230c3e18060a48f491c030524980c249240fe526d91362314468526b857608c2934c52903a54946928924f0ec9499e43b87ed918e1fb2932c5630101493e0b2924e917b233c45e86eca4c7145c4ec487990f21f8e46487e2a4c31f343e0525f81ee04ca92ec15d027d496e1a588df105323144145259870e0e2c5c152578e1e22fe46288bf0dd91f5646387d4a4ab0e7c1d28c38a4a7489441d47cd91921f32928c167249f03b4040524d88921d82925c0ef0101) (ReplayFast.packedGroup 6 0xe245be53df807e00e423353dd8576313a46cc8d923c14f6e185924786e2491c1b653d982c604aa9ebc26d06dd498693082d4a7ab05640a253d381c203329e8c115279f1f8c3f753cd833639e29e5c71f06161dec32d8370a78b0e8c9e253c98fa21f9a9e3c07506014f0e90293c2a78b04bc399834aa78721f42a253c18e261d829ddc3ab27754efe10e82b0a77b04140a0434b86a60c1c1a55375874e09949ba53bb91c623548f087890c921b943ba53b986f22c029dbc6810ef54ed63928702a7671a9439f84190c394ec61dc8892a75f0eec3c453ad8cda1dd29d5c69723c14ea638f877aa74f1c4c3b253a584d20a6a9d1c26905a94e861348662a73f1aac1df879ca73b084419b539b86164ac48b2539984ae0c0297bc72325ed4e5e14e845d0c0931063cc879b0df631029cac73f0e054e4e39190fea36f1c548db53918e6a1e629c7c08b005d4e363378774a7171a5488c5389825e100c2904cdd8e621ccc66e538782ae04fa9c2c30b06e14e0e3919381842218029bfc21f05594df6185836ca6f709e41b753798c4a187a22dc45b0cc54dde39090f6a6eb02bc34c82aea6e71f0c3ec537186120d3a99bc12f0e66473626191cca61305740a252d381ce119a627c2530469312e03b807b03b9310632f836a96672ccc96993091882313c3d18c610b4a4be46254c4f96664b4c9848c41189e167c3cf8c60a43b06040bf83672439310662090db2611310696993090f5a313c620930916664dc4630858b0ad2133462583ab266e4d629b8d3090f3e4b4a9b7c7170a114db62628508a6d7145c85a536986160cca9b3c73d0f394cee2d3933aa6cb174c2e68ff8a6c7056409f5309a612317a9b0c21126bf19f4302535d8cf60ffa9adc6ad0cc54d66395853f0f1244042dc5171898e43842c3818122e14d5e136836aa6ab0c2c381524784e60f3224fd247093d4d4e46e87b30ee94d4633687070ee94d3e04980cea69b09b48b2534b84ee4d2613c84c8a68f023c0555345840e0a5a9a1c5830ad94d060b28080a36f1cdc8db533f8e121cac29f888f0b714cf631892d4a6770eac8ed53398e761a8c3ca53378aee2ab28e2d1c50a3d223e447888d0f664394997c7750c921e128dbc6310c3a188432b86a7236e4cbc1175335898e1412999c6a70c394cc60f78212a65f07ac30052ed87be106a2c8c59125d94cb6351873b087e113430e532b8ac218e43b0532984aa08ba993c16106b54c96080832302454c8e0ed85dca6430fa44288060a63f19e438d8778a63b10fc2208760a63716342315319898e0fe42c38504a62f3fec7f585171e5917fe31f85fea62b19ec1fd90fea5e319e497853138122031a988c105261f056c09f52d3a6124b4a986c53d027e14d2985c2610c8d4c261c78aaca60f09741ad53058f8e206c110530385aa0b5c1388232a603058409152ff84e60daa97ec091019d4b5633d92d4a5f7040409152f98b0a437a97bc21106614bd67a6851721314bce263858707fa1412978c71b21fd493e39c807b0aaa1da49278764a5df16143bc52ed8cfe1de2975c09124294ba604880c8a5cf04140c152e5894a1222971c6ab257d4b862ac8768a5bf14f43b452dd8b0e47c296dc6ab23f14b66355879aa5af19ec39092d587fa43fa969cc5f25a31c4c96552cf8b0a15a2966c0e501994b2e33f877aa5931aa48fc52c78cfe164c3bc52c581de0772881c57522054af62c983fea5571c4c3b152a984be191a937c4cd258149ae082813ea4c30384040525f8a6614c4268813ea49f1c54323521184ce0d82907c7352301470607180cca3430f7c20f51818d521e523dac76f0f6945c6189920ea2c31a948e0512d8062498246dc04b2579233e17692a891930b7c8d048c784ae45822ffc5e50bfd23163979210906f0ec441b48c38bc64aaa292c6f90a492306022925e9177178c93748b9809e49aa458c25d249d22ae0ad835a90431a34410489f809a45c244dc3ad2301224e3b788929133058489645f18bc217c208ac0330229182e2f1860a83ff00d40ff4201806a08020fec03503f90fbe01b83ee87d700dc1f543e9806e0fa21f6c03707d9027e018809e814300c4050409b8062026a04ec0310139028e01880a2826b011409a4133808a04ca09bc045026d04c60228130823300cc08c40b1808602c205ac043016902ce02180b28173010c05c40b7808602da111c0470445089602382248443011c110411b8066046a1f8c03707e1080e01a8202844f011c11341178066045a203c049080d10260248408880b0124202440b8092102a3c4c76f0f1118362f1860c912b233c44c486791b6227a400c8db10012136458884c903322c440c480d916220323e8c8b10fa11f6e45887da90b322c4433485791622162425c8c31095205e46188168fe3230c3f847e591861f92423c8c310ad20be423882e900b211c4024873912a21ca401c8951005195645d8654911722ec45c486d918a21b2444c8c5113520fe41f888a910720fc4414851907e214243fc83f10fd21a641f886890bb20fc42e4881911222aa412c8891049206e444881a901f2224407484991922202409c8c910911fee46487fa8f93231c40946ed91821bb2030c7c900c11f1e3e380608f831f0403047bf8f7e01828d8c6870bc646c28edc76f23b50d863b883608eeb1db43ba478d8ede))) (q (ReplayFast.packedGroup 6 0x3f2c2188fc907be106c01f8051086a3f3421c8fd504023604903825b04be114c2288f911f5a38b433181e905022d6c73c809301960324138813d005d2d6e02d805f054a02141118637813e1f3440a45f988563f2c21c8fd508623f247e985af00a208042fc86370c76481a31bc43509523f322fcc42b1f9610e47ea86130c22109421a8fcd08623f241ef879d0c2e3e7c3038fd3007e0144100805b00be106c2fc80e501d603c473c82d71c5a3eb404282a517ae2fdc2d38b170162074409e87d902f600bc40b81e7044517e69038637097d080621294171f9e10d421584311f9a3f2c7e483df0bf2113c9fa83ff0402055c873850884031094a0b8fcf08623f242158fcb086a3f3403a84391faa08045ad844f1fa25094790848508323f4c73c81d30b5e50ca9fad4171f9e10c47e484351f9a109403a84391faa10ac7e583df04022d6c2278fd1287a121420c8fd31cf216bc9fa8f2103a650ce0d4851516a54fd6a0b8fcf08563f2c21c8fd516b6185c7cf84311f9217f47c881e90bda10d47e6844f1fa2114c0ad81571f7a3b5c943831d09c250d25adc5f90402505c7e784311f9210ac7e584351f9a46847e98b5b08a6113c7e887390b5e14d40ab8ed7250e138456a4b5ba82e3f3c2188fc9084a10ac7e59169086a3f3421c8fd500f6129c1fe86468bf350cc79086f90402505c7e784311f9210ac7e583df086a3f3421c8fd500ea10942278fd10bf213c41ff943d090a120c7e9879d1cf2074c28a85af03522d845a9841927ea2d6aa1ec41d0c5e12fa2fcd4171f9e10c47e484351f9a113c7e894331e421bcc100842b1f960f7c21c8fd500ea109476b80f709c250a473c8485083a17e425f862f07fd50cea0b8fcf08623f242158fcb086a3f3402d842502ae14b408492ed08de121473c8147033250caa1dc453250d080687a82008bf30f7c20d84c5089e1422100d4171f9e10c47e4842b1f960f7c21a8fcd08723f5402f84251b020ffc25285ed0bfa17e420d841d1f22181c39f86171f3e07a4a1d8ed702ae05840808f211f7a0cfc11288151012080418b8128a877505c7e7842b1f9610e47ea842508623f241ef841d0c2e3e7c0f484351f9a360422886110cc6106c288844f1fa2114c716807500ba04440c984e1286a0c747de815b1e4203dc08b94290fc239e43f6809301920664460543580ba017c10094350235505ea0b8fcd086e3f542178fc908523f2c2aa84250abe50daa1ac80f0fd1505e0b1815d1e42505ca0c9434a8730cfc0f48224a86f0f7c8d0863107fd50d6237805b1faa454421984851f923f4c73c81a92867114c2278e2d250e50c604280b3013a50be3e687d6a85b19f4331828b0c0150a676b805d00b6114c7169287010a045c9e4809ca82f155421294271f9a50a47e48433084e3f547e5842100ea18d4a0b84bea85350a40168555284e3f340ae8f2102c63b5c07b81691f7a01ec02e844f08a60fd4943942d0f9e1f9408a8317063a085c7c8542d82c61554a138fcd089e114c9438e2d28520fd40168027084a4bb47e5815d1e423b5c07b81691f7a01d403d805d00b60274051808504fa39e410a80c91f2206647e9831d0a3650ae08a93cf026550a6212855525da4544a138fcd02ba3c840b18ed701ee05a47de805d00b6017c22784531c5a4a1c2af83ff0bda17f47c8831d022a1f9c3e8880d013a002c1005427884a10a42178fcb25da3f22a12c4bf0da23f5aa11c085016950862378fd30b82115c2278e2d1f92109c7e584851cf20214a11815d02d2058c7908fbd1dae1554a1054239cf202147e984251b02507c2b287530e8e1d7c27b84e90e063ef476b94211e42041c0a1542180ba016c0d480f701661f643f88131067e45647cf541f810a017402d85110a523c840d480b30fb21fc409988c101ea3b5ca0ec4f7024950663ac8fd6a82f17347eb47fd81f605bc09987f10ff9485602e805b084a11bc6c08429086a10dc7e58fcf1faa01448b483df0836184c30885110a4614a47908fd308ee39e4a0d8703242a505c7b881cf01f6067ca0980cf026638b404987ef0cc61f342fb809d07fe06342798fd0a82f00fc02e805b25fa02440858199019600bc03a80e301be0c340f78fad1c5a3e44140809f0f9e1fc44608ed709f6049a90acd8108523f2c21a8fcf084a0f7c20d8523086e3f548b4861328361c0c2948f210a22184430b8051007e017402f82a128323dc4048810b005e079c138941705a2206c071921504be1fd40cc80811182058c76b541b8bf213e41ff541988523f2c21a8fcf084a0f7c20d8fd30a523c84288805d00b605b407d819f039e04cca0987ef1c5a1f340c5809ca82f109421484371f963f548b486070c2e088c7cf541582de1fe43e554138116037c0645411a55e4fdc298813d2211503e12b8216a34f469c3ba540d84b20852903c03f240d502e1e380c507912f963958789232e165c34b8be4a8131c94264850aa80f03547d85405811202caa01c0d71ce9500621a8dfaa7ff37b46d886091c014ff62708116a7f7359428a8df8a7f3133429a483f907e1fda9fbd2af0a694fd639491bf235e22ea9f9c6fb0e0214d29f8c10f005d468621d91a0a7df09ac33153ed83d207f29f5c28d04294fa66a9831f1b414f9e1ba8385070e297a9f2d0ff262a46829f1c2bf01c60be29f0c38d06f6) (q (ReplayFast.packedGroup 6 0x8e412e825f04ae09447e390071f363ea401a81e9008e509c3e087bf10121f24a14c1ff03fa189c1a98224a84f05440a68ee51e5a03f4a0e542181da0c0403d81e4a83f4ce496492db23f2197439e87990b5a418c82d8fbb092e16cc2d8905f1faa506e07392929fab059c8308e411faa077c0dd8f81030a3bbc90ac4f722a34f64092871902013f560b38acb03ca29dc03b82351542087c8104f918cd2469a4ddc5ad0a7a3eec91880ef037e12fc21e8532935b03c425f863780fe0c02291c6810e3e1e0227cc4590cc50cb61228035008a0534902420189d613e438141e7865a3eb429180f11f9a10bc7e480e91c5a038c73c8085242a10a47e581e71f9e08044d68fd30c6e507ca1349ad884a079c7e7832d1f5a148c0788fcd085e3f2421b8fd508523f2c1ef89ad137603a423449bb8bee15641ff49ad865a3eb429180f11f9a10bc7e480e91c5a038c73c8085242a10a47e581e71f9e08047e98637284e14a4a0f8f2103a63f440d485b1168118de7e9832d1f5a148c0788fcd085e3f240748e2d01c639e40429215086e3f542148fcb03ce3f3c100848f0cae1844234941f2341148e1968fad03ce3f3c10084250c6e3f242198427085e3f547e58fcd04be1b5489b80390a4612fc2418485284211ac32d914f0d06185c16c82fc8a47080431b8fc9084e3f2c2198fd5065a3eb412f9137003210bc7e681e71f9e1094252841b0a464b0231bc32d1f5a080401f86371f9a10a421b8fcb1faa097c89b4637807e0cb47d681e71f9e0804212844f0c6e097c89b80811f9601340258f211cf226b426b84fb1dae03dca1449ad809e3e7c21281e71f9e0084a0d804d1e423f442288f910eb21de43af8fbd067e269c19f89ad0aea26ea7c8c04b1cf2013479084a51fa6074c23d81a9125518de01f832d1f5a0804212915100a20f7c040825708a218dca1f83fe8c6f45441968fad084a00fc10080510102095c7c882511f3e07a412e8fbd0c6e38b47ea844f03ce3f3c02e805b00be135c27d8ed728760c74a1a811b0c521f843f387c90fa2088c04e82a10106021473c942f890a032a303d2250dd90cb61968e2d0c0e18da819c4f709da15a231bcfd5086e10cc7e684531f910cb60f38fcf0402109419686071faa454421b84331f9a3f241ef844f0c6e148c2b446378aca129420d44cb8bfa0ffa196c32d28863e4401e82db040210948198029003a03d4a17825b0102132c73c80e51f9a10bc7e485fd0c6e09f410a44cb803a109401e820104b6020407a84d70132079c7e780ad01e6132c7e584271f9213cca1444cb8996135c76b809903ce3f3c2128d8128a2149ca269287030a13d4a19545382161c0aa28c25b005200ac20f86130ea618c4381830f042d50be81980f509ae0cb4a218f91007a079c7e78201084a3f548a8843708663f347e484f3285e50a473c542f8046007407284850196020497691690d4e08ac293861ea067135c19694431f2202640f38fcf084a181c7ea9151086e10cc7e68fc909e64a1ca178077049e514473c848525da45a42a58527206612faa28cf9f1faa10cc7e49151065a3b5c100805d00b61094042944d054a4bb423780b50fb2050c3f28f21289f03dc08b542fa2a23f542198fc9086e3f34028803d04021094a178080a89b079c7e7805d0a2214a47e98f2101ee06a4a25c117279e2302a17c0e51cf23b5c0f38fcf084a12a4a1492ed01ee14a479043ef83de085a196d4431f2200f40f38fcf0402016c2128d81285e3dc4043944b09f613dc27684fd1f923f442198427085e06347ea8fcb1f9a027412d80510f9e020442583ef0c260cb4381832502450cb612d802902020cb42fdc5fb042d512ea218f9104020f5c7de8327025550f6127822ea85f510ca258f9087df135ca1785ed07de0f6ca1e544b807a22641eb8fbca89313ec09254438c0e510aa23c1150012026aa21c2810132079c7e7805b1faa45442198fc9288613ec2799287288e1f3c05154478132079c7e784331f9213cc27d92871dae135c100805d0fca045c07a80f71e4251162948142a88745447ea84331f920f7c0fc842507fe510633d943f8e2a1802a1ec54d083d50be03b86470962153421054198e8e1c0a9e4c5110ac92d6e07f81248c6f02640f38fcf00ba016c26b84fb09e63b5c94381170fce1f44051460783ce50647e745f9a792045a0f3c4351f9a18dc0758e2d01ca39e404280f11f5a01dc2fc8f2108623f2401f842b1f960f7c02884391faa017402d84251b021144254841b083a144439f86070c22185c3318f9f285e2d6c04f81e7001e07a43e78f910fe217f410a821702660ffc13787250336131401794338e06042c7b8542f84fa0a047c885fd03da085231bc5f91e4210c47e4842b1f960f7c02884351f9a10e47ea820100ba017c2128d81240e095412d826104be3e7c7c88fbd1f5a07a419f845308a238b414086371cf2121420d841d0a22181c30882250cc6206c04987f50192066409b463780b6017c15280850c6e08822fcc4311f9210d47e685f9089e3f422fcc42b1f9601442188fc9086a3f3421c8fd50402016c21285f922d211bc2428e7908a612a47169207010a095412d825f1f3e3e447d682a505025096a119417a85e027a9fac7db110d17e621a8fcd08563f2c21c8fd50c0e184430b8f9f0bf2129425c84250856) (ReplayFast.packedGroup 6 0xe0c3ba870725e62f2a5d8c29f0536081c137802e975b1b9c3348bad0e2e2f8ca4187750e0e1c2c9798bb0a9072f8c2bc838914e151ee31385f0a5ab4bcc53f4be3871e2f8a5f3c72d14e52f9637c876697c70c2c3c1838d14b209b48b28371179b05f41e64bad8cd233941c78a788dcf19a467286890a7a2eb43738be30e56165c3c288e30f722f9a373cbe5175a1a24a3d94830dce1b943838bcd070652025e6c7170a7a2f1c5e58597267a4b543c28bcd0c4a238446f92252456230c28f83471769520e3348be528f61dd42bc9481873e29d2a3dc38f28f551fe0be90e0a8f72f941c4947b14e151f68d18784a8f70c2c1cb836d02fa43de51f83b914e52f965f291f121ee2f9433485730eea1c1c385838f09d21c5c5388a7f06161794a0c92d4a1ef2f94334947b0eea1c1c385871728f20e0c1ca8bcb17562dcc34190f6a8f715e4a3cc37b14e951de1fe850ca8eb05b48704be5975a14f43348ce517c619a467285ad17ca238c3dc859717cf16e46728be6a8e7133438153818cfa4e025f3c57914f12eb63348ce50a9a1ce4a3787750e0a1c1c3858be7175a17942668703061651c653c8383178951be2b990dea8db468c35a4ce58aea1c243ba4ba197423392a35c64500c60202a0cc75328314fde0c6819b286104e6014802302724fdaa34c1011eb5519e18e81fca8cb107c7cc841aa8c7056c3ab874b28c3050c084c109020e1c0aa2fc08b01be02aca0980c728bb1ab489e47df90ba1f7aa2dc6a705a1516607081b903b5515e27b8f5aa8532c543df542581ee0462a0bc65708cd464e23086629fab0c341ad4f89862209dc1b8496992d20fa27adc15f0249213e407884e844718241114e53a3260ffa58ac7ed0f9204c411081990542031a4ddc85d0fed20961ee83e88933172c0ef42e98d461e72173c7c7104a0ba2172c3a907360e8461d40838932401424c82e52672020c17089bb05ce3fd4a1d84970b663fec90792e30b5a10845ea85871fd6146c2b2815d1e590b9e4dd808305c60b9c170849905ca1ac42d6920f25c612fc58a80e501d606647438e3b010a505c0584b159f12167458a49bb810612644dd8e52962b3e242ca8b149ca73fd489a85b3089a3fea24dc44b089201fc03e849a9377112c224807f00fa1cd43b4849b86b61c643b0408389321ac404192e30935020e041846f05ca4ce435885ad084226ec25f80f101ca415423d8e969377020c24b84991fe9126e03c807f06023eea041c49905ca1ac424d808292d703ac25f449b8b5a3eec074849b1fea16cc7fd92e3060201fc03d825f04ba394a24dcd9109361aac3cd82b709f1126e17d89ad05220a247ad408389321ac42d6808309363eec71d8ff501a63a1c4dd920f1359020e24c82e50d6225ac0418e3b1faa3a1a9e3c07b278d42ce098800f04413f560428fd501661f5c3e6809f04fa4b8c17d4fd58332068c0d48f7f23a23cb2041c499010638ea7adc6a90cc5020e07186b113760c0412e825104ae097c11c82fb04fa12648038f9b1f523f1c7ad87cf013e020c04380cb018e3dfc35481c70f353d6e405881703d250a2729c5650e2e1cd43b149bb8d560afc3cd496b9f76126617293390b5a126439a920f25c61e543cc865d216601e406880ed01ce03842108f5b092e25ac72985b113763e265ea85991625394e76290631ca60b841718085284925ae1728499241e4b8c39a8799216603b4070933900f210847ad849701ce03440cc81bb12d63e248318e5305c63b140449417280925ae39a8799037e06ec1728499241e4b8c85980ed01c24ce403c84211eb6125c07380750f2a19742d685b112d626ee1708fd5137525ae2d6896b21c215927add0c91d76416c85682e108f62f542cc851b162606fc7ad50b38b5a4a4c97186b121665156180825d04be1da2859c4990e6a1e6490782e50b5a26ec17081df037642cc2b8545182ca0792860c441084142ce7b193390df2134c3cc8423038206fca28896b21823d6c8568ebb0a2a11ec5ea496b892e16cc5ea896b2165514686490d321723dac24b851717a95136354848ea8871bbc37c8508a84f01e40f24f638d560f0c3cd4b758cae11a24ddd06320be25b62d9905a8933483c24c496b8a363d8a4b4c8510fd5126607786b10b5a12fc03e81e485cb0b9439e87990b5a077c0dd90e885cb26ec96d92c9288625ac03d82e305ce0b941708ff5200a50ec89a8497093216cc130825504b625a44b68ffb1f8e3ea47cd81e9284e1f043df88090f9207f41a9822092d7510c4dd82e125b64b2499c86b116ea3fd48029135092e16cc4b5896f1ff611343af924f01012dd6a2189bb05c60b848fc865f0cae4b6c964933900f20b6c3588ff5226a125c3238b750152119c2fe8298a88726ec17182e705c21cf496486b10b5a4014a2184bf01ca03ac7438e3b010a027c3e587d501621674a115443887a1124a19c4cd0a61507e03f8077097d26ee39e879925b64b2435885ad283e26b44dd905f089212fc0778fbaa83f4b6c35885ad283e50cc24d9442a8674b6ca0f94330d6216b424b9443a8423fd2a19d2db0d62507c2d69433284250ee8028ff50b624002a19c6b10b5a50848028ff50b5a1ac4a1082fb04fa12642d98ffb28660c0407480e31c763a1c042809f0f961f540598199034606a47bf8f2d286b041492e543380f6)))) (q (q (ReplayFast.packedGroup 6 0x1b9c54188f511e22314324864d0cda29fc2f2919d0d361a7c5408a77293e11f42018777237a120431284370482035c96b8a79098614742a082e707b153268878370a98f05f49a154c382fa443c1b948f791e623dc0be94bda21e52868888370a75b03b494953838a0e1b9c541869d27064eb439a91c8a75b29f453d8a3f03be16643d29004a7071b9c5418a718f52402a283c4cd0a0e4b0453e46658e5a465a283c50714e2530c1c48a848a0f531c54394a129862a143738a8306161ce438c94bd14f2141c46590e5242e2a042f3869b244618d430e87030822143a283c5750a0e4eb46728a7f0cca18f49c154bd8e720c2ca638a872942530c54294bd211e2a042f2921714fe19b446253838a0e15d467293ad0cde29fc9c18a58a98f1b9c54194c58f4a164aa61c6e729462a0a977c2b5141652fc12892eea76f1c4c9db54bf8d3618d436c54bd8bce1cfc84754978a16117428447ff8fb61ffa9dac6732751423e26293b48dc71c4c3bd46e18dc6195c37048c591ba1ecc28394968eef178c46246e78dce2a1c84783c1147e1ddc2668a7b14e604bc26a81470df252f43ca94bf0f4e53060ef8f28a97f16643d38a7ca97b1aa43c98a770b463daa847c777099a29ec26a84d30df21c043738a870f3a0ba432f86a91502108c1b98a77080605f497e8a3f0b46423c75981a71eaa3f9c0ac8140a9671aa48e452cb8e261e7c96550f79f623f341ea8fbe8eef52cc53e877714f61b9c54394bd14ee125c2ca90f6a97b1cd453d86a9241e47242b48571093228fc53991d1297716640978f28a96b100424a8488a9671ddc3738a8729660f04a5a54b782b60512a5aca7314f628fc09787a7241e29dc2d1857123a23daaa59c6e7150e458639a87a70f311dde3bb86e7150e1cf447b86850d0e1a2c3ce91c9150229dc2f390e9030245823bbc57125821dda8d3c7a70f29469629a8be780ea04fa3bbc6e7150e1cf45f3818111ee23cc0bf91ad0e06141c53e8777092e29dc35490df296a46742c5879d243a15cc52c8a850cca0b8c8d347778dce2a1c39e8be7030223dc479817f235a1c0c28394b314ee1aa48c090df296a1e7490e85730eee199454286b5234a1dd2a59ca7d02fa28fc2ce90f6a61b077c7f850f78a0e15a42b9858b150a19a43ba88d50f7216ea5f3c6e7150e1cf4358850711e623dc188831314e62f9c53b857102fa06041b28a3f005e15a42b992c114fa167424b90f70b16113c54283e50cd21dd420688d5097e1ee403a930d0b6d43de1d1909297cf1cf435490e906ca1e72373c6890dce29f45f18a850cd22f9c87b94b729761c04a5954b78e4e1ca43958a8114f610642a89432a96752cca5b8a7aa97743d45f18a8511e623dc8ef94b714f652cc26984d5005e0e241c68a7114b252e61039484a96f2f8c5428507099a43ac8be8a3f0eea232c8728a730772465aa59cbe3150a141c8be85710eea05f44658a3f21ca16943c254af88321cfc29850f78dce29f45f18a850cd229dc87b8be3150a141c2668a7b295e46aaa58c67d053543de3738a7d17c62a143348a770d1243dc5f18a850a0e29cc396878511ba1ecc8be8774a1ef16849378a7a97cf2f9c3738a7d17c62a1434485070cd21bcca58917d0eea232c8729197296629ec87590f6a96b18949d98a810c4e1c5453f54b38b4a52a451f54b18dce29f45f18a850cd21a242838be70f0a52be46e87b3292f1dd41c494968dcf2f9c34494a10f0a23743d986e7150a52b638994a78cfe52962c58780a943165ca508a7aa1c7162487154a18b3e43ac51f4f998bce3e62a4fd4a10cd22a0ca4f8625294a29fca5087150ce2180433794a714b152a60be8570a93f0d44394868f0a0e52a431e8a7f0cda527c44e85f303f20c641bd8a7114ea52ae38c830b066152a6a5086650cda19bc53f8a590e2a1804a53c21114e20d4c53954a58c4e2a0ca518a850cda5282a51c7130f5619cc3bd54a18a0e0dec1e8838914ea470ca4bd49714e1527e47083d1232d52761d29196a937189c34391b2a933095c17c5497861623dc479857321ba05f43c1838d14b2524e13683cd06d552065428be38e262f8a977c0f105f146ce33591b28b271a748fc45078e0a164c53e850714fe1c1c5428be38f5a1642283c59314fa1c1447988f725de2a14384870b14f229c42ac858d07fa2f8c28352ef8cf2164c53e870525de164c3d68a7ca67b18c43b3447d880646ac2d088e110be11f22c9c705267a2a14384870714f2525c2c98a8725ab1cd496a533d8b262a1c39a879f25ab47fc0418a828dcb1e7c90745938e0a164c46e86e5150a1c243838a7914fe4cf454092170b2e29ec2a692d48dcb164c46e86e529021c1496554818f562a0c34494808b271ecca4c8a792926164c542549794fe4b543ac92d68b2719fc2c99496a9331c24542867f0b16525e3828780a92b189416d86b6a9271c1c3738a7f150652461fe9274a91f0e945395481a32e1e142cb859f14f628fc8759480a6931c047c4934906e152362528462a6ef1a0c9bb548b877243f2a44c6fb0661521e0be856ca90b0c2ca424be382422f8aa42d1050662058409254838bfa142aa3cc2110cfa0a5aa38c89511694b160b392c4975b13fc19746e7975a19a467286e728e12f8e33d846308d643fc07586410c7e0202373cbad0dce19a438b94790af2) (q (ReplayFast.packedGroup 6 0x132aac8c2a90161534612794d0ab1f11d4059558d83360a94058558b83365012aabc0332aad51260e393128efb03fca24471d810a027a2c7c58f0e3a1df2ac4c15d2779561e06f80aaab0b00e40738080ab07121c3315581884e0f7420283e910262152abfc6a90f3955f61e1822eaaf70ae41618662aaf3145c099557781f20c7408a55758502027aab9c1e91036203c0fe82dd0441089640d8224aae301e403b83ff005a085aab7c0f90312054c2708879822e21e42a1541d82c65072664c079199155b6262854d0e2e142aa25c14b01ee067c0c4944aaad74f3c08b5569897e19d4235510d81e24432ab3c03708624812280c32b0a0253caa52c6810de25292ab2c129024a0c9c0b18766aa8302448d654e3a9c62bb26a5d5411b2e0c7c6a5556383320f22ab0c6b31b0d557e6a281531b11557618d81510229556e0a5953b81ee04c2a9bd5371bce10bc6fd5277aa7649dc6d05559863e4fb2aabd2050fce045aaaac0df2aa7022c0635551807a00e414e55498cc21bfc2f285eb0de20a6c14b913b2a91553e043809aa81f17942f5940ea84f01f4a13554d81ba035469c554b83ca35faaa4c333042d551e0ab80fd024955160af81e4aa870f0c3ce554186360c646a3553f8b96057c07381e4aa7b35fc1eb8d7caa77091c1208d92aa7300dc01a8d98aa6f10dc2198ddea49307a492455358f861f043e794478fc6511aa99c0e32a630afc180552f8dee1bf4298865d091235146c38d851b1253f4a8f8d8caa5b0c9ca88552b808e010c69655298116032aa7cc6b329f1549ea938dc7047a36d2a93c24b04823692a92cd891b1a16cc6c355238fe604caa90c6d52615547e2398513193554760ac951b837e076aa8cc14f0a2a545e0999515a4ce150aa89c0ff0251014e0ab8052aa2317942f594d8aa1f121420e550d8bde360aa85c049008a358aa84c15b2a0f1bdc37e8534aa0b02f424755038bce17ac11954f59b1653d46c455018bca17ac12d8216a9ff37a42718e02a9fb360c2718d8889e717942f484f307fd53ee30486b315f5220644087c6a9f30a9417348f991f223f404054f7867e355aa7ac5b51b0d44ee01d913aa9e705840954ad78bca179c56b8adaa9e3018442883f0a9df16c46c64ad795b2189c56b54ed957a189c55d54eb8bca179c54c8a970c4e2a52a74c5e50bce331c66786271995539e2f285e700d601a432354e59b2e17bc6e654e395de189c57854e182d2020412e82590531537e32186d8a49b1bdc378844b24994c7637b86f1263953762d08b40a99b05eca6654db8b4e3282a6cc259042d53360bb91aca8c735fc6bc831d1a8937fe17783c69ad337bc6ff85171ad1511617786daa70305b496fc6fd0ae144ee07f808d2359442e2f285e71d8f01f403d864694231bf42b449f380ee07924c4c4f727b11e863d091fe92d3112c36a88e781e212fa3e2c71b0f0118663919380800f01140038e6a8a5f1f142a140558cae196c16a40079a8601240238eb51d1e015430b861b000e1d843b1852928c514b60f98314882319f487f4055808e3a3c0248eb51a860154119802903e6001c296913b0285001e38b800687db0574a22405580923ad403f807b00aa3afc294841f0056050a02ac0471d1e094c12a92de80a703f409140078a5e012475a800721ce3aba003c9f31cb610440248eb50c3214a475f8ec50a2214bc0238e8f09c6239c003898900a60fb42f683391d1617bc18e8ec70eaa3a82029c04d0b663a1c75d815901de02048a3824f1d420c74745400789c6001c001805300aa0c5c4b4811893e714bc38c910a93230f7c1ff441180923ad430c85291d7e3b14288852f008e3a3c03f8411088210f421d912304663b1c75d8eaf1d1600a42d985ef07da138c72d910b1eb61c8c2ee8a1087db001c02980550a860fb4426c84d10f9186629780471d1e012475a91591d8e264475f89f300fa01fc0a1802901fa186411949f393223afc0248eb5008e3a3c8ac8ec713e653640a149f38a5e012475a802b005203f420f86199cb6012475a80471d1e1864377871921ce1c54a668eaf1d16138c2f789f29323012475a80471d1e4564763852f02ba050c07e871921ce1d5c38a8e5b1d5e3a8419c8e8b063a17bc4c8452f808e3a3c0248eb51a8614bc0ae8529087e050c01581090c36107a297ce87008e3a3c0248eb529a6011c74780491d6a350c297802b0052041c119852d00fe107a297c159008e3a3c0248eb51a86050c09f852d037e07cc756823304a2094c74b83d51d4114b6296852f0e0544ee03e807b227553660ad8768a9af094c11954d581fa055c0a154d38c2e186c3b054d183d6084a963c71d258d533e07480aaa99b085c19c825b0c3d532e188827706d5527e0af8122a653188c994861ca70704fc875814297af43842c38bd6a5a719ec1fa8604a2e31a0c14e4bd780320c2c38086f522e20fcc2868a8182c6451253fc0e901e2119a53dc7450ea21c0a53cc0ef25a5296633a84bb147f039c23448f79d063ca40d38fd291eb038498948f191e2169c2cd8b1691e32c4c2cf8bd6918b013402581d48dcf05f488894c28a8309dc283d1f30ad111f62838a7b0dce2a0c9c18a8711ee28fc2d2847d150a2f8c0ef87ab200911f69c18a8711ee28fc1d5850714f61cac2d28789071a2964472884511be48ac470922510be) (ReplayFast.packedGroup 6 0xc2c0be836cad4f5a9c1d083a316355a9e59a83a7177d5a9603d8253024a0cd28fad10f23e943e610590f8ad4748948de51f7875616948fb51eb8d5a47aab50c3a50cc95a7e13983bd06e55a7633a92c32b0e11a23ded1b30f7a22cab4dc30b2d3603fc882940d06655a6e1859485042a01ec12c812506655a6633b86dead2f099c184821f2d2b0d241569693a2ea20aaa44c6ef29114d161359344ad231a9c16894950c3d5a3e1399164a99305f4a64568da5fa033c0498370ad1752dc0a2815706655a2633a921cad0f19b438385f2ac3f1a34b0f568589a615a2b41c68308d55a06139830b045a59fe10381f6acfb19d496086fd0cc5447e25c911eacf709b414b4e2f9c5e0ad2b3cc2690cee198a906c2e1241959de33b91d4a4771cd491d56758c4e2292ad2c5e32b4917ee13085faa8d7190ca3553538cd24d4a9cbc67b272d2136218884caae70914ab94e538876394a2a2c1530a895676213959cab830534ae0454184f21502aa4c6592a9150b62f2942ca6b3165c9ac52b780a24adab36c7232cd9594621a9650ac9f10e4b27561f8cd2587a2d5c0890b554fde06b93f6ab1b0224ac648058b4a201209cc06f02714e1e07e9386a7cb19ec9f2524f80fa493a464c68d119119963448664ac9310e4b24564382a2590a925c04d249555de0a89576ac2b115cb0a558f81ae563aabac0d92ae9565e21d9596aaf3053cabc471d81ae1c72aacc23b2ab150c60699430844709041115467848a519aa1bc447286d59ce2cf93b0a6571cdc995566581d25992427c15d109d58c62209630a813047ca04559984b256623bec1630ef94fb611d93ec8eef1a443bb542381a6508a9f5c25727d5501e06b9406a8070374a01538b8b4e4e2a979c72125e5230e39488c29183052c46048bb8e5222ea45cc2511171226e3b8889a913300ec44c4a7588fa29d2b31c0df2cc5561e0459586ace3057c5ad40078086001a4c8c43b132154a606f952889e7111427942e98e760ba29b0c72326c14bb621d92eca2db07ac8b65169887645a28aac03d22a959be35680c505b14d4e9a98664ac5f0c3cb17566d84224d8422e917090f3054c43c566b85de4e92b12c7352c4959a62c58522accf317c64a83ad17f548f612e923caccb095c1468302a7bb1cdc9ee484f8a56050a281c8bd104e0d22195c16102560cacad343f1abda0ffa0ffc4330bde02ac13e83f1109e07fa278c4f10a061c0ab31c08b2826598635680c6acbf1ab4989565d83864ba2b2dc045029e1f0a9c9c213272608520ffc2410bde07a40ff56598d3e0c02b2bc00d016959562a88532aca71ab424653fd81f2054c0c493fcaca316cc23b849cac9f0934b26c1550f85592e33b86dcac9305542a4564781d2580ab22c0e3262543b6876849cac870c7408d564181de0792b1fc2c70cc558f632b865f052d58ee0fa827aac731ce429d563781de4a4ab1ac0e50195443612f910cac67025433156318c22120c20e562f861a00baa1ec1eb287958b634f962b8cea198ab14c1e12c4f05fc017524b82b2492a426c84d07d158963d291feac4719d4961957b2c43038c46d561f85c21adab0ec6f30df21d92292c5330e721494298561b8bd2179c37e86f70a62586621e841ca4f31aac93c879485af057c0ed42cf85ae197c16756178d1a0abaa45c5690de61e023e2c6790f892016a45880511ca4462b0ac459011a484cac955fdabfa118ab04c5a52c11584e10481f6a6bb4d74234561188ca11a433d8990ac1f46b487383df0e060c44017560d91a622742fa547b8bd217941ff51018cce51ea2dec8af220216f2b05c0e125d158269d8948b1006238ab03c6ef0df60cca081c15f024a2d6c081856eac0b039cb01c08d0155530e38094c2ac03029caffc26f012d42c613388369d7b3af485e8475216157f634180ab08c957ee87291aaaa7703dca9d55f9837615b2adac42f07ba11ccada544f8296513aafbc48b23421a942474e5387be394aae0c3552b8204c2afac41b2b2a107aa29c10d28a557ce0c995ef810a57baaf8c5d303c927ce03d89f2abdf034c04e55ed8cf61802145c28b0cc557ae2d885a8abd301ec03b81daabcf00dc2179204abcb10fc040558f8112563aaf1c74b0eae0402af0c0e12b59577e21e848508355776902887d0a8d15162a28116abb71cdc30e55d98332076a14fc19b02dd0a5614a865b053d5026011801d002a00a4a0455d78e921c0a4ddc13513761022aeac3170231520e0b395848bf71d7c10b85fb290515163f5887f0a89574e39b8232aba306e4a2f484d909a150aae4c1852b91573e22383feab9b110420f44118426104410b55cb81ce02aa9fac4450ac916ae06b84770b6202cc9fa85aaab93021c04e55c78e7a55faae2c2610101570e07081e2ab8320d43fa553b829655aca9d55bf84a60d6a9dec1b7277956f604280d3016556ee31e86710db5475e3d291d6ab7310fc20d55b7820a050aadac51b0809250612d9136927f250449f8080ab671aa43cd55b1811a44aaad7c0ff283956b600a801d010156ae0f78314ab53004c00d8080ab43568409255a782020492194c32906421c0aa23c7cd288d569645e88a12379568e09195a1a2c60402acfc7390e6e107aacec04907ba4c82acdd0d904d24f1aaccc321042d565e1ef91a108365656352861eab27023c33144cb888e))) (q (ReplayFast.packedGroup 6 0x3f440cb8e2cafb30f1c0e857d7824202029d4c68127515f5635680c505a55f4e20c853aafa31a542d0878caf931a5cbe444db838a14ea26cc4db09b23c02be3c5832f8d5f3e13482d2af9b5c2c20e57cb850e0a3c33157c98d2a2f7a303c5e30c0e2292be3c4b70bb542c634b90b0af8b19ecbe2802ea96309b4a584417899a1cfc9ca84170a615f161fa8462af8709b417c57c18df21e52bdfc6ad27414e562f393948ef347ec3bc57bd8d3e5c7a083c107028d55a633a803f00725dbcab457bb8cd21dd2bdcc25d22b55ede185833701fe5212bdac41307c9105e1869111082e44529cac4cd27295ece0148182817701dc05d9302af631334a5790e8ad4704240a34871ad4621c2b48c2712d215ebe2bd9352a4a7226c92988a4a6a71a249a957ad84d251e2bd5c16d02e552be39f8419295e5ea6a1a853a8e3f1c7c9cd57a78b16437abd2c58b0add5e8eb198182af43197c14d579f8cee0a62bcec68f23795aae37885e522aa0cc258bcb172d555e6e19c82d2af335e3cbcbcab92f2b0dec57945a9907e16a2bc9c73d0e055e4601f803b1de54dfe13282dd26fd5e362668535038a43a29bac03d00760cda5cdc3a92ee52996bc68a6497330b749ba4a6597360e3c5324b7796ee2e6416e8bf2af1f0e3c1bc8c86aeef5ddc613838715e55e361c6838b15e55e2e0be969eaf13087c8de57878d3e129c36e5785818a4b0abb9c697232d5d4e90997730add537625397532ee1536ea6d85a529b9536ea6d8b52962f0eac1d48b16af07074c0e7809101952dfe5bf8c27070a2e6a5bfc389071a2dfa8f7c6a123dd59e63509678af031104299571fac464862268c5350a661bf426884cf00a25c7abbfc18102fe46b2bbed6332e395dee39e87988c6f01e431b57798d5644f2bbbc38f2eeb0e245495221878205f4910569d894e5a72317c62f0db95dce26984d52e3f5c7c331556980e600fc01c806d2ad24f7abb8c675094e11a2bb7c4a708cd5db636b846696ef0b8c1708b76a7a303dc0a593d0aed706447125769ad824ca2bb3c16703c54bfe1df92feaecb1a8c30e53a18d0252949d056cf85c25b3abb1c73d2a855d86170868d0d755d7e01f803d0c095d7639e8530aa871aacaa1575b80ca00babacc58308d15d5e35083ccaeab0e241c78a9caea7561c246570988d25c24235575188725772b9bc38f1605141e283837b2e6d4626384876d09864622ba7c5510e724fe2ba6c6252e955a461169690ae970d443b357498cf6119a1f5c5ef07d5394e729848897cb1bcc5f2574782262672b9bc5070f4e135c1c785832e6d5d16356848eae870f349a65741894a47aab9fc38f14dd5cf6185969eae772e7c3138ba2ae731bd437d8766ae6f5a14561891d123e4b049a186f309aa0604b148389071a2a74a5c8a6ea2d745ac1aa5735809e01443114819844220643f9573396160b7458c57318df24e7a391c72326a95cbe10f8820ae5b4684244572b8e7a50ca52ec38f14b9180e33e8602a6cf1aac9b357298cf643fa9e8d3d102615c9ea2e8a74a77f1a8c39d82e90c3e0e5c9df5725871e2af2b8dc6191575141e28387a72e361eb41bc8b04ae47179c353913cae4308241ff51898bc6462293fc02b005a49fab8fc27504e200bab8ed45303055c6e3d68c98ae33138c7fb57178376076ab8ac6ad09115c4e9a19685222951c6a3886b4a6f31a348ba888b10424de48d951898e5e22fa306c2ad23121832b3fd17511160ab435b9379843a4de28f9d343258205ec0bb91f2a0df0c34b3f4ef58d461cec30f4ef3a0de3bcc77a5711a0063a140d48f2aacff09acb3f570f807a00e414a570d86f20ddc536570b804e00ac0c1570989660ffab83c4a508d15c1659d837716194e76391939cae0701ec03a82f8ae033edc7b7819f1e395bfe12e82f88a0f1e9c28356fd9e4a06a473f56fb9ffa13847fc506f9dea1384272906eadf32db41708b1a9d033a0479381a91ff95bde106832e9de73bc426f8ef2adeb3f0c78f81a91ced5bceb7781912de33b2477081a91cad5bbe71b8e0f03523872b76c16116b55bae1c38b22add309b49c256e79f6e3c740d48e74adcb129424756e387162c32b70c27306dd18063918600a3cb0dbc1b6865f23c948861b9865f24415b7637c85708a0f160c28350f98bc61cc410f85028a0f5b7487c87ad09ae5b7c38c96e101fe52141038a3b1472060428356e1adbe1c641858a3b1472441419982070e8a06040bf91ad005e134c19456df960a0e1c61856dd8f5a28ec51c90dcadb71ce429a45238b0a148a77bc4e51ded5b66a3886b6a1f31eb487c56d78cae118ab6ac44507fd5b4e33f948cada31114b4283fead8b5b141c5838717095abeb578fb4ad9f1a3435b56cd8c625b2e39b861ea1f35b2c5d446018cf643fc87c8600ad970e2c58256c9877a5a3ab63cf6f031638a2b62ca9d070a29ba434c06110d21272b61c07900fa076ab57ced303123dba5fecbfd2d5e2e9a093c163024d5b060288417005d5afe0759602ad7b189c67e56bb892a1192b5cc867116541f607681daa0e3097c1814bfd85c60b745fe4ef5a0fa3bd42719070ad6f013402581d2ad6b03c418156b384ae1802b58c48b088a06e42eb56af85c22dea3e2c5850f895ab61b9870328a606048f9515fa2be497429d56abad560e9c1d18bc0ad572c741d08b36ad53) (q (ReplayFast.packedGroup 6 0x5fc1b2873d2e56327438989e119d5327602884cd0e064e542f491ad00e610725f4c79b16da1e8c5ae97a72ff52c6658c8be897e746b438c870309a6131ca5c802e97d30e3c5294b198f36168c2ce8be90f36168c2ce8b1897d32d3c5f4838f15cd2fa60bf89e18f4e4ce44f04b4f871e2bc258cd0e90ada160c66a49e1899a48ec987924f027d1e6e566879b071e32da3cdcb450f4632b42cc97a7194d1c7ec5197b10f36571c39e8b4f163216744f189e1159a2fa465b871f070e305a5f4c79b2b8e2d3c58c859d071e2b325b1c5b31f992c665a7879b21d24d9c58c4723a6a20e4c5b1872316412c6658c95c717d20e845994be996322d142d692fd05d22fa423d847703be3f2c7e6843d283e26b420e8fad005a0a941188f9e97d316b40ef8e78969f1e6c86f977b17d22d74c208581169d2fa63cd90e92b8e4d9c97e8be9195a2fcc05781df30692fa687495c726ce4bf486f977b0b02172cc208c9d17d202bcc1ac3a71cf11e6e3cd97fb306a168c8b08cd4b06b1e6cbfd8b5d306a43d45a75835b08260d43cc57fb8b3a16545aa479b8f3632fc5a28599194d1e6e3cd8cad197f1aa4c13479b8f36278c4f091f5194e2d143d392d917ba2ccc8e883a72ff51e6e3c186a92afe48dc87a879b0df2172c2b88b3323a232fc2838b4e997f141c1d18cbf025e3c82bd8d8a30f062ce4bd88c7d0b32168c6428c670d5243d43cd850718e95ec6c518b392b8e1cf463397b10b3a3212c51d2210e6a2afc3cc879f31430e3c64a57d38a7a16fabd8c7830f32141c87a8c74a44305f48889220abcb144c28b8f6aa317053c3fe48a980a257923ddc69906120e64399821f0f6e22a43dd882f230b462c8c256938d021e02159c34f2d260acab95c73d099a5cac29d9657838a50d2328c4cd2fa65ec2158c0610f8621743ec9657080d0aae15886510555627e183871106a6140a9b8c3af26e16276063931326f5626e3548492b13310f420f478d8e5616943c647b78e5e1edac4bc0c10925625607183008f7b19ac3de589384b608523dbc6910f6d6246b74830b273a4bdc9bb96ecb11f0234017588dafde2b0c1c78c98b1171c6401e803b066962262549504b10f1c64198832b066d2c1e1718b06ad4b093cb5255ed8e761a8caf6861eb10b452c11a588384da44a2c40c6ab0f2961fe02390b2b0fb0d9c887587b88821072b35c6772cd561e60f6827ab0ef19d425b98758b06118ac39c289299d233646685baac1706e4b0548cd919a4d42be9c6a508325f4c0e18492b0e30e3c56a586f8f120eac1d28a42b0db104c244586ba4de31f2c34c6950d2e2f0ac33c69b0d4e2fea9d5c3a9275561963368ce4b0c70ecc8f047a98f5247fac2fc4c330bd61862b881c32585617e29f84e690e321c4290585d8d124782c2dc6270eed616624b8ce5119a440ac2bc627116e587abf8c6272fe1615620a9328b0a71a84b15585182fa5ba2c27c66919c96136209853ab097197c3ce58498cea47bac23c5070f2961162c1856eb0870f043cc58418f06141ac1fc559307b1c5c3b2583b80fa01ecc1cc6470ed1220638a8880ae4b18f437048818d3a1cd42ff462d910218b2ae2c6a909114b9e04892e6a8db1224914c43f083d446e2cc911aa3b702440c1517b8e721d9a649c68928da22ba648c3e70a0917fe338863d2b764a7c2ff86d924521d8a647c0ed0605320e2d391da98f7112cae24abd8f5a45ea446c88d19062f8c648488dae4a31ec44690e5157a323cc1b8c9325963242c1bc59718e71cac4574abda9463242446d2dd18e622342bb8abc911b31cc446972518f614fc64885b90b2e4b2c64945b7892e19a42db88cd0ee960d637c92c0ae4b5e9c648d725192160ce1838711117960c60b38081087e1124245549d8e5a5272a3cc26928f160be3cf8082b05b13142a68534b057031488a98298826445ac13c7350f39120642f8480a4930eac56150b38476492240bc7f1102e42cac12c0850161608e2b38702acb3038cb109659019960860a2813f0e720422c0fc445007e012c071923cb03b417c77784e3209d606e0af9144b0330c4c1b958178fce0462c0ac0e90605604e2838590b0235d546185201894e1a7c900580f84e64d6a936d68724da4d42c06c37906ee29bac01c6753005602e07b9556ad571bfcb5543eb88660faab86c37b2e195f46257928aaca3035cb2845ab834616aaac6c0d52b192f5e0108bd68273019c09c462f8ce218baab4c72b2fa111b623695688e471794391579d8e525e72bb7c6752edd60162e893ac8f471e8cc02559983de5662a14c04728511ed639487b4ac1f0144b075809af06038c0e958079ffa3b840c98e36b00b16143bc8657246a1e52bb2c73b2ec9600e25b86deb003129c24457ff84b60cbabfec6252fe5450e3ca91430f315fee0978f4cabdb50f4af657f98cf25d7a24fc0db093d5fde0629116afeb222cbf9c68b092e1ad2bf8c6870d695f8604497e08b271ea42c9542b81ee50aabf7c37906f62c12be9c73f2fa55fb617782d2afd749b43ba57e985de592abf3c26b045d5f961bc837515355f8e17786dca88b19dc3509444afc3066c3fe57df8d3e1232bebc4970d75545e34486b48c5f1a6c3175495829e545aa3cc619292a51e2392c7250a0a14241fc97d68cab1dc434b82670ca95f7629e85d8975b08445d69360afb7) (ReplayFast.packedGroup 6 0x179c98583590eb6196467680ed294a4d34a358a3b06f62752c62c07928a1630e3ad82610dee17942f386f126164944c5a58c1ab5202aac5fc5e50bd64e6ac5ec5e50cb217a495e8468aff7197432c86dd1b8e17942f5807701d60854bfd58bb8cc21bfcc5cd13b316f0dc4c4658b58cba196436e875b0dbd62ce32c8466a9ff53fc6aa58b18cba196467680ef0dbd62be6848d7d050235e2badc5eb0bd201b4bad58ad9af20c646bf49cb93963512c55c251115962a65d483771931629e2838cd0b14b197432c86db0ba61b72c51c6f70de21d9c3688764b14300f43308659053608340758080b0d7179c2f48529083d61066c985ef1b55542627d95eca48306649168d90944b17945128a2301e2097437b86ff0bce1bc421e9241247a542495b58358bca0e3c57c581388d203a491e550daa1a35e2b5ed6bd19ed5fee6d082811a415fd653781fb15f15fae2f285e715fe189c57c57b1afd617c2648c8b50f6622dc44486fd0de21c1c9a885f10ae63242bcec0df01015d1e6a484e31b795cee0df81e2ae6f0954456572b83ca35f2b7fc6f70dfa1bfc37881bf03764acab69c5e50bce5ac603c80770c8d58e62f285e72e7557b6222947aaac31acc6e455418dee1bf437887630ece1ec42e18568a9731d8c3b385510f6152be37b86f10ab21d9a9e0c6f70dfa1744298539b84ae085298fcd8f2ac235f297cc5c503bd49f637b86f10ec549862e89292a47f19642218468a4770414aa052098a5212228d3c65d0cc2498445651a5889a191a8afc50729d1442622484bea1875d1c48e50b58b0e438433a846308d612ecb01507f8aa24f0281ec65b0cbe1b6a729c71926ea4e6a676c0ed2dfd3386224923e99ab485c8d7979c997319f4318943e995b15343b04b5d940e3e9259cc735234d27263218645010126864d08b5d17c627224d0cb5d139249bc4d04a17a1863b0423a90b49343271c4e892dd138a2d744e48583167232b4025805116ba272464b89c11342285c2d0851b13aa1e9c85b4cad809601445ae89c9192e27044e885cd0b8232e466a89c70b42275451a8cad111a100c85b4cd596ba49bc4e44cb996ba27242e085cd13a24354656d2dd120615ec4e24c97894a122a612cebb08f642b25cbc0510096626a5b7d0c9217211d476249a1809e013486a903d1eca1d7483f833f13412da6028804d16d12d76028804d16ba2da6266963896bb16b4033806b25ba15925aac73d099a2c625a7c69f00a2012c9044b458cda485c31397f511c12ce62bd890296431cdc3188620946b1a8c39d9734942f0144025804d1ea63d5c23a8e66942b10fc2248488940f400c3048fe692835a1488a856c926f18d4aed4723807a250238fc72d074a49f22c2c71f0b0a1c8c49b8a07295a337c2cb85a519d6531c5b64a07926e33fc6708b3916de16645a78ced199e4b3c3799812926f133449b8cff29521c4c39c8b6f146a28dc26692f919da167465c90e902fe06048d68b550e0524de266926f164243a4875817f030228542cf8b6d0e7243ac874817f126e060449c91ad099a1c4c5034a15942a285c67591ad0e261ce4503ca070e052c8693790eb16422d742cd8b449643167c2d38cac96330134028853a940f2fa40288b548e47281c38f8585163249bc266973716422d742cd8b4521d21c8ca578b688e475cdc5908a5321be15cc59984cd0e721c8c46590e5074a46fa5aac31122122fa2590d7370b3e285450b90e902fe060457891ad16420e4c6124b21899a1c6439c9354940f1c7c58c9737140e2c845aa859f19a92c862cb85a516b9281e58c871f0b0a5cdc8af8a07192e4d0c87a817f030246b45cb8b210616160cb4285410ad21be42528e5317e64692729c46516ea394a8d2c4a528be580cb72848b00f21a9420f4b218b4a294c1c98b20972f2b9c5cb839318412e5e58c871f0b0a5cdc2c185690df21c049a18a07192e2b9c0c0817f072a2fcc5cb515fa2be16942d08b44a2bf2d542d38ca6940f24dc2d28a06992f24e42d28a0897d31bec8af4b4f8b3243d46764b198b0a1c7c58c8b39946e05f451a94bc922b0e3c48a4b198b0a531c0be8b19142a285ca5e4b198b2e05f48748a07141252f22c2c585169d1e6e341948c8b0b1c7c64b879b0b0a5a1458c8c7d0b4a168459c8c6721b615b45f487ad263d2fa6b69899107fe1294b584b19a4de1e6e38f8c97190a165cbd38c7c8e3f1c7c3cd83c117d2319c8d28c850b2a31f458c97a719292c6638f879b07822c628d2c71f0f360f043d18b4e97d31c7c5f4879a993b1c5464e4fcbad9a19f4318943d287d327631895ec97d30f0455f86e531412c2e3dc85be8f371e6c59c8b0b190a166463e90df0b162d3e64a8b19871e2afa585c79b16722c2c63385a330d52c2e87a8be918e91e6e38f879b0d522c6449c8937169e2c2a5f4d841241d2d3e32c86fd243a15c2585c939126e61f4354866314a60e2c3418b0a96332c642cc86a90dca2fa40bf8181193a47e45a74c9d877e1b945f4818102fe1aa43c88b4f2e56014464e8915071e28c264ed0df099a06040bf8365243a46b422a9473091e1d3c8d29448969f337c5038a09235a2d3a5f4c6a921d215c466f86fd169f0e348ce8b9696331b944f08b4f19d5278639a87a723011e6e38f879b16322fa42ce85a3193a27848744c9d99be1e8c66a49e18302))))) (q (q (q (ReplayFast.packedGroup 6 0x18245fc4cc79aea2ffe5ff87af17fe1d74a96876b0dfa1bc46678cc728f5333e3b58bff0bba141c667843b0886197424483f929d2327c6f884731c11333e3b5843b0886333c61585dd0bce37ec6d78deb071e1824bf58afa999f2ffc12c875d0bd6179410a94a52a5a1bf4378850719a2331e2c6850897ff09643ae85eb0bca0854a5295112a5a07e43b583e71856177432e86590bce1ec41ac8ccf19e233dc51d8cfd18c633bc663844308761b749ff82ef17fe087c6d785b31b6533de33687072c1a4d42678d4a50dfa1bc42b98509183d333e2f585e504b20854a528cf6999710cc21c8de09857179c2f594d6983f307c56f8b050aea2bd260fcc1f198a15ec6774c1f8af215dc6684b7b883a37723b5c5dd0dee1bc467887610ed6198437f86590f56307c0b0952d16f60d6c12e9141052e0dc4a734b7b983e54b4615803b0ed61eac6788b7b0bce17ac1ab82331a8e61046658a3b19fa318ca04821f17fe2c14177838b199d332e3308659071a333c14e8ccb3175351e2f28cf7b06a33da615c4d7183e05843b587ab0cc21bfc5ad98b6983f1dac3d58cf116f61bf437f85e50de2142c6d08337183e30ac6a38d991a9a0c7cc084d478bde351a615ccf7071230aa6a3cd9f09c6351a60fccd10712307a6d0c76b0bca19642f58da10dae4fac2334dd99a2a346c2718d029b431dac3d585eb0bca096410a951106b200f42ee865d0cc2196436e829b01d62fb425a80809aeb17749534cf18ed6177432e86590eba33c422486d899e305a45bd876b0bba197432c85e70bd617a4378875d0db21b6c3bd825d01e208ccad695a900c600bc4548a2f172b36dc3048df296f71774706875d0bba38343b58b7b172a01e43d78cf099eb5484b4f4cf1a8a2363a667d73f17512dee3b585dd0cba198432c85e700ee096412e82531b42371c6da829704fe2e245d183d3043e363c6ec8b7b314a62d41694b958ed62e542f385eb046617746da8ccb199e05946c74ccf998e0d6a665c65d0cc2179c02597ed119d331e32c86612aa2197404082f72c96628414b4b95999e197433086ff0cb22e5401d988d06d60dc490e8beda35228ea5cac5dd0bd6179410a8da10bce08cc6da8e011bce1dac37e86f11aa6142c2718cc713fe27f45ca8ccb03f62fb460f835901020bccbfd4ccf8bba38343d5876a919f26fc517821f12f51dae2f585e5119e096410a94a50bce448c01e85dd0cc21bfc3b587b11c1a36dcc46837117f218246f980512a42486a614d7eb16052fe667e838f15fd1dae4679511064e1bf43b58bf9119e544419394e922be37a4a7f8d5509ca381c2e28d9097f3233ca8883270bba1bf46f38d531c1a1d743b58e0109c630a456f4b678bca179cb5e4a2584ba5ad2467c8cf0dfa1bc43ae8a250a0a2d9c2c687b096cf436c512c8cf16ce2894bf594e90a0e1ec4a52838b2c712e9ea7e8d44944b233c2ee8de7174e2fe45128c2987160e3c9ef8b94944b196487188cf0dfa1bc45124bf9919e17746f38ba715be1bf43788bf9144b28943d84bf98cb2438a5d3c5dd1b42198437f85e50bd61bc426b8ba70a0e1ec4a5297f5301a2a74561969b06e12e9e2ee8bf909ae198437f8ba7311a1d741b88e012dda138c6a94ba78bba1bfc32c86f10f022e9c19b93e90f5a30a25fcc4d70aee38143ae8e0109c6354c5d3d6ed1aea363c0c5953f1a412d9e4678b670f6252945d3838b16052d9e4678507199e1bf43788a258eba163428248cf919e33d42f385eb04ba08cc2ee85e50bd238346f48da31b6e17bc9538cf118ae05a410f860924822fe46f98b67263a28948f5841c99eb233c2f385eb04ba08cc2ee86f70dfe179437892a70ac2154495b8e0d1bd2368c6db8df30c1217bc6784b9faa1a363a467c5dd0dee197433085e50cb2179c2f48e0d1bd2368c6e485ef144633d467886b305c60b849538dfd173e2fe40b4849b119e451c6db82d30c12543c6f9552182ea05e48d654e7a7c262a28d4c38f123d177633086ff0bca19642f386f104c21d7c3ad85dd29ce442c98596d3240e01cc1ad877b23520c9ca9084d72dda62daa90c6f10cb21dec2f385eb0466198437f865928120c0cc5c829ca813198432c8297281233441c68b94a813197433086ff281246b4c46836b06e205e404882d3079946a6378875b0cb21dec13085dd2216539cb69920723521d7c37e876b29fe33441c78adea7bf5294668521fae8e370a2eec75b0ebe62c4a9085dd0dee197437e85e7009a012c0288a2f091a14dc4f4921f141d1776130875b3162548432191a90ebe1bdc32c86f10bba4f7c9284ccb9996087c62258b1a3521d6c32e9802aa4317942f39520a35346a43ad85e70bd60984119865d0cc262c416882d901c663348928d90aa43112ca9058cd8cba198416c86fd1b2263160dc8570b16346a4330865d0bce17ac1308233318a62c436a82d301ca62d4c6458cb82b656b498758b583824492c58d8c50eb61bf46c898b502ca62c491658c58eb61bf4b698d91224a62c60dd8570a8d70a8c6e44b1d97820e8c58e51a984c21d6cc62835b316251acc6449798cc21bfc2f585e912f22f044bd839917a646a41b958b18eb609841e383cd318a0d6cc6481bb28a25ba4c5896d2b1931d6c6c858c582ca3642a35c75b0cba179432c85e7318a4c2ca3586df318f03bca28546b8bca) (q (ReplayFast.packedGroup 6 0x1dac5e087811aa926f62f28c570b22318c336849f05b6179c62e8625150e1b4c3ac8c610f621a1c35b8507192231123c0c2ef071a2e222c8c49f294a26f43c086f1093e5294c5f8b890bca315c05286ff1b4636440fd8c0b066a057c2c89166937b26f41c880a507a2374a4dec5e718ba179462b80a50dee1bc4312862718c21eac3b1449f8cba26f42f380a5072226fc2f583970cc21dac5e082d1046601ec03b849f19ee5cac0528391137a26fc24f8cf70bce19741cb86610ed62f0416885eb046601ec03b83d52a9526fe6e983d51b8d26f61c883970cba19845f682d10ed62f0224fc391072e179c2f589bd046e127c5e049bd814a0e441cb86f70cba198437882d117da1d8a3b5c9bd137e0e441cb86610dfe0b941d383732a422cda1c8c3910ed62a1e32c86f10ef635d2437c57b18891e063698ce8872321bc3b585e5014a1bfc2f586f10f020e4463194a531260cc454343918c4a179c62e85e518ae1c1c93681f907220b6c3698c610d0e3e423c0c76b15621dac32c86f10ae61e041c78c6290df179c3b58c5d0bca315c437862718c21eac3b58d759aea318a437c76b1b2e318ca5280a51ba61bfc3788a8707ae21bc1984d97814a1bdc32e86590de21dcc6cb85ad0f62363c3b3816722ce58dc36e4d978ed6314c28390f5188935d61c78ab08723029433086ff0cb21bc414b833117120e446054d6b8bce17ac6afc251046533d667a804f0cba19841de924319e93556052954099eb1bfc67a4cf78c4a02943d78cf69a8f54243b34cfb81c20b5a67bd4af22bd33c601d85eb0bd2024407f802e99d35b4c8384bf982ce17148b34bed8bce17ac12a82328ed71dac543ca87294a5b12543d7552dbd28b66ad8d6b0c12358a3b5c6f1014a1bfc19885e50bd61dac0348215294a2fb23b5c6ff145a1dac3308a8706e22fe43b9988c97f31bfc330876b145a2a1c1b885e70de2029419891230cba30a45e98c99294a62fca9e82d305a207041e44a87950e2fe4614d80d294a5fba5fcc0a50dfe622c3308bf917a60daca9083cc97f3029437f988b0de20ccc07f91ad0122179c19891230cba198416982d9317e0bb4a528c99077a4e1c16b8ba39afe53dc6bd4a87814a1bfcc4586f1066603fc8d680912276179c198912303f2197433085e5071e0e345438af914de0b4c336966b05b62c0c61486872db25a1a516c5e717f2179ca528ba30bce0e2c57f476b8bce17ac1508237145a0f1c6d4821f0ed60dec1bb8cfd294a2e8a663c35303f6365a516d2df0bce17ac1508237145a36a41e681bb1af528b666382a1014a179c467821f145a54841e68dcb067e36046af815920f9331e15085e7198e233c10f8a2d25be54841e68d811b7623d41528d32998f179c2f582a1046e369405283d71b4d21bec5f8dc68ed7223410f8bd28bbb1cc434983ad2d2d127e6db946b1bb502962ee876b093e02944378bff8ab24a9a052c49f0bba1dac37b86fd0bca0294af6947b1322110c3d7915f1c0237c46fd8bff0a623824289847319552ffe32e8488814b127c37e86f1014a1d742c6850902c21bf48a29844957b01f403f835a814b0d5c1ac875d157a127c3b5803f0dfa196437883f90b1a142408f8bff09725d6c052846897ff2fb40404abd893e1dac2ee8abc97531bc42c84abd8cb21eb455e886fabda4a9a24fc76b0bca127c43790db132121be24f876b10de436ca3d4b8582ca0d6c03b945090df127ca52876b1856177437b85e70de201e403f8443088a1d843d5830328a21b6c98f8cfa893f1dac61585dd0bce21bc67e849f00f210eca2886da96cf33dc6f546db998e361224fc5dd0ed621bc51d8b670db61ac42f38cfd18562ffc93b803f0cba1964a3d8b85089e13fc22e8d470dba22c46c48d87198e33c424f846f22d12e163b5947b0bba21bc51d8b670db62ffc01f865d0dfa198432c86f10a1205849538b850dba114c25d829901022ea41ab838518612e1636b8d748db700fc27984450db52d9e67f87b116ce383236dc65d0cb21b6cc0986dc90df177432e8659170a21bc674875d0db133a63b58b85088a57b42798c2b0bba1bdc37f85e70de21ec47068e070a9a4adc5ca8ce919f615e4bf5486f8ed62e14222950909e621bc01f85dd08a61b6c3d88e0d1c0e3554691819318511b6e32e8659097648f43ae86da970b1774953886f185617745ff92770ed600fc32e85e50cb2179c3d886b1170a10ec8b4899108de129c36e88b11a8e36246ba84ff08ba361c24fcd791af600d40238d451a12054c24f4d7584ba1bf432c86f108d21424074915a9a8f351c21c84371be9351ea008e00970b2e142f38bf8970b1ec44378c2b0bba2e146a38cf7097651446634d47985617743b5865d0cb2125436e8d47284e331a6a3c03f1162331a67bcdfb0c1236ba667c16522cd331e6bd86091b1d2e163b58b85199e51ea5c2cbff1b361ec43b585dd0cba198432c8cc704ba0d5c36e8dbf08a60a6468b828107122e12663c7b110de331a678c65d0cb21b744588d84998f331c667c07928a23612663c6fd0cb21bc42c390e10a1244ec8ad84bb08d121be61585dd0dee1bf42f3804d00a228bc50f8b950eba1ec429b8b4f141e27a42ca886e972b2e547064bff8dee1bfc378876b198e11142f395ed04b2153495b8bff0bd6179410a94a5185617747068db71be6) (ReplayFast.packedGroup 6 0x202440a87cd00da019407380e11a2a34d45438085013606146b994cd1a6a377c32e8de5091e06b423b8b128ed731143b580e7032234523b5c165185636ac05f8dbd047a089c4048815008e1dac019971703b635cc0df81c11ac234d40a593732b1931160b280bf1b7a089c4048c2b1b5620543e68c451a2a039c6de8dab1bbe197433081db038234d41698de5091e0a9423b8a7698bb039c62bc1652e2d3116543809b2a9e02146b98d35177b06ec5bdc0e122712a1e2f285eb04fa0a04a068d98817f089c3e680bf1a6a2a1c68a8d8301da2decaf78165030a5c5c6b94b7b9b0603b40b280bf1a6a2a1c68a808504ba089c4048c2b1b5620543e6865d0cc2196416c8ced060209f404d819303ca378c2e58c610db12a1e2f585e527d6366412e8c2b1b56089c40487e302221bfc3788337063e556413e94cf011a35cc07c8187022a052c4558d60817f089c4048c2b1b56205454380bf1b052a1e025825d044e1f342f285eb007a544410a93eb062e09f468a8191288e553c0a58d732476358205fc0e304ba089c4048c2b1b5620543b58d9903d208ec54382f927c6375459e8033037206f405f8d731ac203e40a5834728512cf60b2907c950f36ac6cc823b03d2059412e827d248a07f240acddf0bca17ac06e80d701b636f469a8d1527d62cf46cc827d2ab1089e6158226893f109437b86ff0bce1bc45438de0844f36ac1138d610296332c0238033102a127a543c42b2a0e2a1a40ac0d10f821dac0778d828ed71dac6ef449f844e35840a580f70fde127c0cc8c90893f04cc6638de4844f1f5c0ad82271baa127c5de8dbd16f6311468a88151a6a072415f80c7004604fa622cbbd1b7a09740ad81110dfe17942f593eb226120563eb82271baa127c5de8dbd188a10940ad8dab008e00cc0699825033205142a98de102a62052622cb7b04ba632c0df8d8296f7179c2f4807901c603c40748d351bbe3454a11846f08ea2dea5dec65d0cc20b6c62282d3177a360c0ad82271baa198432e82db188a0b4c0e4813f004603240a28c571b5608f402380330dee078c62e8de124be054c24287c1086a377a62ec65d0b9e482262bc6f701a203740648ddf1b0612140f185cf24bd31161138dd5188a034406c80d51a2a360c69a808b037e031a622cdab044e37540ad80330cba31846f38c45191a054c6c18de1037e1d740a291f90799127e1138dd502b636ac150849f1b7a0a9469a81c9027e008c0638bbd81c2360a3b5c4352a6e1d7c6f0449f8542089c6ea849f04ba36ac01986f70cba1e54b12875b18ae1d741808de71bc203440a98c8c893f0a841e68c5d1b05089e6d582270ed60a8c69a8dbd01c60974150839707420ea418091d7093d089e1cb86f70cba198432c82271b7a0b446748ddf1bd233dc3ce8c61014a1b741d28bbc99ef1acc3ad8de699d337a46c185d3318d089e1cb86f70cba089c3ce80a4844f089c6f4481599961f02113c25d072e056c6d58047102a00cc2f3875b18ae379c1ad875d048237840a987c101a233a46ef86d7144a0c0467b934d1bba182411383b1111933de33085e70bd210f4ad6841d2cde04fa674c0db01ae360c68a8d35037a449a665c24118c2379a663c5110bce17a428a851b1bc248a46ee4c91a272360a646c04704821f02630c75b1bd108866a68d6b1b561bfc2f386f106a20884418821f1b320cd418e8a9698bb06fc0de8dd50ed634d24decde9137a0d4437b86f1300a1d9a609c7af03c926f607682210542097c6f486d3060108866f4822102aa360cc028de0844326f41108c5d047e011c2f285eb18264faca078d15062e00c48b54c13808e3664a9c81e926090886110833f1ac203f46098d8298bb08fc2f285e7084a37a462b8d61067e2c7462b8d6100ba016c2128de72a6e332c21680f10dae17346ee84bf08de12146f28d35035202dc40b87d8844308846c14c578bca179c2128c45163a379a622c425199610b45c8d86b1bb908861a8883104420cec6ea833f1ac203b4a8e48318dfe1bc4199940e844335340a8823f1b3207a418e82210f9220c41aa4b4581ee4aea4dec23f01a22d146cc81e9185236f45c88d830f9226f41108d6106760564a8d8dd4985303541ea80dd1b0634d46ea8ddf1bd2302e0e085d303bd2e464038831168a366402b823f1b062e4469a80d31a2a302ca67802318260d5418b831d293e3532609c33f067635846ea8159037e04fa605c27d06324fb25c8cd8301a22e441e88dd497231bf40e082bf262615c25a2cb4517130f5c6de4b4586a21bfc2f285eb0de24faca078d1506660f4406d80d31b0637a46ea8ddf1a6a057c2e981c124592cf604594ce963b097c3698646950f4adc6ee49bf850a4fb24dec23f067e08824bcc3a517691dae2f385eb05420aa411b8daa8723166c5a240a58722127c4bc80a50ed60e646098389193125e61c883970cc21bfc1b540a5893e0e441d080a507220e5c4bc8b1c814b029437f988b0ed60e441cb865d0cc217942f385eb137a448c16882d9317e0bbc17582ed27d6012c6aa910b221a481cc5949bd814a1bfc37883308f030e8c1cc8b3c8ed75294614849f07220e5c05286610dfe17942f5836b191a2e441d08bd30ed608646638c128ed7197433086ff0de25aac19898bf05a1164637b86f10ec61d940b189c8893f26f42c88c63093e))) (q (ReplayFast.packedGroup 6 0x2594200865d015a125424692df1ace13cc6afc6f70dfa14c45c88d5e9ad313fcb384d678cb211a26b0c0ed1825357e6058ac69aab09541694d4d81ce0b5a69ac0ad1995345670695611bf933c603381e4999719742f38cc7891e45a25d4c5130b662ea25c4c03f0dfa01f403d806700ea059c5c4947a988b198404b803f0dee1bf437f86590bce17ac378805123424ab423484a5095231140ee813d282254249594c4582ce04e24b2c96525bd2e2639286fd0de20fe4284815f2b5a048a4b2c9651712311437e800308ba15a2622c0030dfa19643788c45247e51ec28484691943173cb1b4c45815a000c32e85e7089e123c8b48c2906730ce46fc84751bdd30a600184f30bce45a437e86f70a622e44605844f0bca328c6528ba90b5a30a46508627188a329a650c00309e61bf437b85e722d214c42f28ca3089e15cc2f48ca1088e4af46548c918e0e3242650ce091bf616cc7004c45800600fc6224c918cda5ec2622c9d90f56077c654952106f63192614cdfd1c1616cc7014ba99942172c5d48c289817302c6b44c29871e32a2605cc0b0a2614546b14c0b9bda146c6b34b9182b24ef25c4c96500063514508845d032234225a0c04d020a0862543c44f1b16114c0c98d0895071bdc2f285e70de2097c95486d324a2019c83e49bd8dfa17942f486f1292e573a4b2c00301fe259427f8a1092cb51ec03e812491f71bf48be4815836e077219cc47708f637aa001c6fd000615a20fec7ff02dd000e0fe800286671bdc37e804d00a214da122c34712c9089e025938e81370c5c02940038dfa15a40018d4d0136360c110c15f2c81080e0258cf0817f179c2f498988137360c05f8ddf1bca000c6a686f70cba1bf42f385e902be077c0f2819900f203849c08d35091e35cc23b841d0136377429d8d610a36328205fcddf1bca000c6a686fd0b663784ad785708137377c6f280031a9a00ec32e804d247606dc69a848f08ee2d02002c1bd2b85000e6c180030cb2089c62284628007026c6de80bf1b9a08840018d1501ce026c6de80bf1b9a05442f385eb03be06640dd81bf038235cc6b08d351bca03e466381330fe607943ed807b046656346d54003800a000c0c28d731b06080c12281bb03bd091605f809b1b7a3734110c3d51ba9080e00280030326378c0fec2271b05026e05f8dcd0bce17ac6c189bd1abe36aa002c0bf1b9a044412482451b7a20c46cc4003800a377c05f8dcd02a2000c6b080f7199604543f3809b101a205204dc0f7008a377c05f8dcd02a200cc2f385e90fc21f9c3f69205084a54dc2148ddd083e144409a833f17da36aa001c0051bbe02fc6e68151022200cc0268203066620cc3f388fb000634d402187c11012026c6cc831d2aee04546b980f5001e07f410c8d15050236f41108354843317ac2f48039311d026e0028ddf11f600cc10180bf1b9a05440018d3500861f043e683330fce0134088865d0cc2179432c85eb0bd200f44188dbd04320c5c08a80f5001203e40178d73011a345404d827d312645546f386dd1b560b4c35982a51505086605f8111106236f40218dcd02a200cc2f285eb0672540410c8dab1bce09f4a7c400386661f9c02680bf1b9a05440018d99007a48ec6b980f906360452001c3330fce2a1c6de80051bbe23ec101804d017e37340a88033063a55dc08a8d730006003c91d87c10072202468a828103f92a1e02680bf1b9a054408888311b320c74abb81151ae603d4543923a91f702fc6e680d101ba035c06d8dbd1a6a34546c189bd011606f46d582bd018d0cce0028ddf101a0ccc40ac0dd01ae20546de8d351b5618a6128849f857a22b2199c033000a377c10180bf1b9a054490280471b5602fc6e685e506660ce46cc831d11f50cce08886ff0bce1bc489183348407109421a842917223782002c0bf1b9a054408880330dfe1bc464883331ae603e40028317066a045441887e71b7a080c69a804301aa48146c18de901de174c0f2816702b2127a101c0bf02221bfc3788005066a20c46de8dcd07aa360c6f48c0b1ba900166c180bf1b9a00144de8d6b1b5500165c48d99066635cc07c80bf1b9a054466581150fce1f446de80051a2a0a04674400581de19740029615015500166de8b891b320ccc6b980f9017e37340a88ccb022a1f9c40687e31922179c13e820327da519c6d58005152e18a45f68de68c5302fc6e68151006618a461487c0971302fc6e6811110622e2267bc5d303c533a604380d90135332e05f831b1b990cce05f8dcd0bca17ac6c180ef06660c5c18e8d99042e540403d95f124f90cce05f81110dfe1bc41998335199637346748221151133a66cc8d150cc219646de82990502296a199cd831996345467480bf1b9a32440a880330bca179c2f583332a02086419c8de704fa36aca2380470f822a5c3148a94866702fc37f81110de20cca665c0bf02221bfc3788333199533a605f8dcd01b2034c6de8d35137a06e46d582bd11e9332e6c180ef02221bf437884571bc61434b018a8f294a138454d8de10aea173c5494c918bca179c11c824d0492379c6de86d50896191a05fc0bf1b0531862378404817f02fc077816503ca31162e98de8950f01bc0e1813e8ed70afca2440bf9b0602fc0b286fd03ca15a4113c5cb1bd102fe05f8dbd185636ac3b58dd50546197433082d1044e) (q (ReplayFast.packedGroup 6 0x504c04581bd03724fc205bc03f0dee1bc405b8339254e102e3b28165318601940f24339a84e02de05b8447254d02dea3d858d0ba902d600185e7016a11bc8b480b7081651ec22183389173509ca3d440b8006102c2f3846f22d20ce23eec6f70dfa1bfc378806501ce4aca205c00308161bf422786f10a1203bc2e787dc902b052ca1547dd8dfa1bc494985088c57345c23d8d1e8817000c221862b044102de2f3846f22d2361423d8d8c816b259400180b5016e36142058d348f971974247440b8bca361421d89910dfa1bc422784531a123634a1881a90332355cc3593870a1102de00180b70886113c077845328f6102c68b94310332365c315c5d31b062ffa205c4430bce45a425291a128f6114c077844f015a365c62281b70a9a541a05bc0ad000619742f38cc7015a19742f2848d15921974056848d0bca17a400180b72b9e102c3158587171118ae00184470bca179c32389050c4a481cac28a59317a15cc6ba440b815a1974330825f04aa36fc6d682d3054a29da05bc0ad0cba179432c85e7016e057c665848d1be22b2c5648627159a1b646b086dc816f02b432e8ccb091a37c405b80e708ba19742f286590bce2e245658ac90c4e2b3460986d8816f02b46658d4f1be2345c01980b7086e1974056848d01ae010c2f286590bce11a4af784f315962b243e78ded0c56054c3e140b7815a19742f38cc71bd502d64b280ad000600fc37b865d0bca19642f386f10802359c20580b7016a12346fd87cb2a122b2c56489050c4e2b3436c87670f5e1b74a1388b08f9702dc05a8dfb085a100432e80ad091a19842f387cb1bae1f746b58b671b5e0b641548bda8fbb375c6fd80ad0cba19842f286590bce1b746e082d5054e2f645ed862717b91f2e6a8865d015a12342f385eb0f9622e45b38aca8f9700cc6fd8043015a3704aa6824b0f9620546fa81530f861f3c54187dd2aae359407a81bf261d2a0e2708df708ba57bc68c481582ca196427995ed09ae11a43ee80e71aca5cec0df854b296d1f2e6fd824b006619646e7815100c221fc6fe87cb0ffa13ccaf6816709ae11a43ee80e72e7635923fec6f70de21d9a3e5c5ad0b9617446fb8df509c2592205ac6fd0de2110c22780ef28f602d4a1881990f96365428447cb82be02d4a188199017303bc0ed40b5888651ec229844f0802010c05686f70dfa348421680b91a1e035412580b50f962e443fe8d032a1214c23fec15901de1bf437881110a12173c40a47cb888651ec26b84531a0a1f2c68187dd8296602a3e5c4531a0a100432e95091a36541c28b8493158d02d606a844328f6135c229803f1a0e02d4682819b2b161f643f287f1150502d668380890496035421680ef008602b4026924b02b24ab407a80fd1a06555c0a88d11228e09646868d0b054a07a405a822310361f7205cc4531a42110ca3d84d7015a00fc3e58d07011233dc05c805701661f643f287f11506341402692ad116203f468881511a0502e62298d0719ee113c07786590bce02e415098ab1a1a18241548d130ffa05640df81e32e0e2d0a3fecd0719ee02246828d1f0a361ff23e5c45308021bdc32e86fd0f9606dc682853b0926347c28d8ac68173110ca3d84d708a602b401f8d0719ee022405c87d90fca1fc45418d05009a4ab407a80fd022e340a67bc1a31a3d1f2e229844f0cb21f2cb8385cf1abd1f2e227844328f603bc6cc40b78802111c05b80d301aa33dc2298d731a1d02de22384010f961f3c3ec95ef19ee113c07784531ae6360c6878d55016e06646cb4d998dfa1bc40f182d702ce14226aac2a1054a5cdc6864cf7888e02b432e8d548f97111c2008043015a19743e58199286233dc6aac48d1a3211745c489052b0a097c12a8d551b820a946d74cf788a633dc3688d229507513c07d8d032af236623e5c447080202b43e58a831b3e02146aa844f01de360c6cb4d9f815a100454187cb0bca17a422395cf00861bdc05a87d70f9a02746aa80ef08a6360c67b86d1224a4a740f14cf78fca17a42f295cf09ae111c2f38647261608e412d8d111a1600d4b218cf71a063666a848d1a9b2f2e240ee4d838dee17942f386f10ba612dc2e7930b0ec93556223865d0cc2123468c845d120a2e2453b8d552b092a0e223803f15051f2e223803f05425cdc3e58daf054a2a0c6e047cb85425cdc22384531ae61f2c0188d0d054a343a6b9c5e50bce35ca3e5c7cb01de0a84b9b8447008636946c18da7049233dc6d88d958b9e5d9a6c1c0ef0cba17942f381650eb64c2cc0181e28f9703bc3f28043054a1f2c25b86d51b0644946dc4d83847e33dcbb38dc299ef10acb2647cb81de17a42f295cf09ae111c37b85e70de2191c885930b2552096c6dc8d952c863524a848cf70ec9102e2f285e71b0e110c227845328f63424018808501a60274a1887cf0f9606643ea80b50542102cb9b8d7b054a35f46b9c6d52551102e3f2884709ae010c6c7842d1ae63624a848d45289e355c2058d7f02a209343e1440b9856363c21684010db6102c28894b69ae710b402186fd0de214f4b2785091afe54b46bc82472cb64e1c6ab4d6788022594056865d092a123447d8d670006362c20085e50bd22b246b98625088e4af46bacc91159d35ce2f38acb0bca2b2432e86591b1e1b6c3138acd1ad61b726b3c0031ace11745084d678006) (ReplayFast.packedGroup 6 0x12c01f86590bd6095412d8d7b1af2518c02380b71b1213cc234808b005e03d408c87e70fd24814ab9914d067e61ac6ab40b7808e35f406e8d45006614f421a89bd0b1a42ca050c5e50bd2026cae7804b007e19642f5950909fe36240508d8708d210d406f808b005e03d407e811d023e355c9039501029e08e4130825504be35e46bf8d7b1afa00d419f81e901ba50a2050c5e90bca026cae784ff1b16080c6b795091b12111c2f384530da229dc3ad8d731a12191c6c28d7f1afa16340c68239009210ac0aa87d08137012c04d844301ca028405b97b9101902de05b809b01421b5c6c7844328f6113c37e86ff0de235142848a87303e518c19a94ea8143110ca3d80e508a6113c05b8d790dfa1bc4c5782231a8a142454380a08447113c37e82030add026e6c780b71af2091c01a804b007e179c2f58d87086e102ca848d89044635f498f8a6901ba0fe4405965b1aae03f48d6808b315e535c6bd809b27d90fe606e82031ade1f3c432849f07f2362a24fc45d1a12021caba43f9aa1236242da84a08447102ca8486f70de21d9c205804b0bd217ac01f8d870446036c684808b005e03f46ab95091b1211746c585b50c52038c37b86fd0bce09748ad843b1b0a1b6c29b85170bae334a111c0b71af218a46bd81e901c6102ca848d890406363c6c38437048e00d4025803f0cc21bfc2f585e904463424045802f01ea03f46ab814f28520d1c19f8d811afe0afc12e952906020dc43d2940a844735ec0238d8f1b0e10dc6bc8247006a0fe43e3881b044635fc04c8d7b1b1e091c2f2865908d213fc4c895470db650e46ab42239b1e10dc6bc82471af6011c01a83f90f8e206c04c81e90cc209748ad843b1b0a088c150917105f10fe6a848d8902aa053c6bf8d5704ba456c1fc95468817363c6c384371a8a102c68480db093e18b40a881531afe607c6c4462d816e35e43148d7b03d2011c6c78247006a00fc3e087cd0c5a57246b7462d8c5235ec071804b0bd617a4048923b005e355c07a9429068e1dac6c0449f9b0e102c68480db1a8a363c21b80b71af2091c025803f0cba198432c931f0dba62bc14c8959093e48ec6ab8191029644b224fcd09139629aa205cd451b0e012c01f865d0cb217ac2f480df011600bc07a849f02a2052c0a98d7f1aae362491d844509e657b4c0f8d6f1b16135c6be931f0dba2594a77840a893f012c2f485eb007e022c01780f51a8a361c6c780b71af2091c37e85e50de218b406e8d7d0c5235ec0f4872505420afc19b923b1ade259454181150fc21f24111849f1b092a0e6a2831f1af125960c4845d1b150cde6c08d790c5235ec0f480f50116037c6a286610dfe1bc46ab8347162a0cdc1b587e1100e0c7caac811506fe3002392c6291af6012c2f485eb007e022c01780df1a8a35e437e86ff0de254a4063845d1b161c946ab810f28920cdc6c0831f032a0d1c54447258cba179c09e972c8c5b363c05b8d79048e00d46c384370c5a481443e87c10fc6012c2f485eb007e022c01780f51a8a117439295ed09ae04643ae94628e4b362c6a284371b1216d427085488c5b1bf42f286f1009201146c28d57093f10ec4c8986b292d02de6c7804b0cb202dc24f8d7f049a1c944b28d45106200cc0a8846901be29a46c495ed088a361c6be80dd263e363c21b803f0bce15342af91a10102361412780490db618b2534c6f70de214f43b34965893e203637b86f11a8d1c9624f86f70de213cc3b3449f9b1e02dc6c385e50bd60964a88952d042a0c5c6a287251b12054c406845d006609f421b86610cb2342414d80db0322511c646849f1af520366c48d451b1e197437e85e50cb217ac3788d8b0a1213840ca846915ae4facb254725809600fc32c844509e605a4bce8468816f012c01f86fd0886113c072947b016e0964a88808102d21c9205bc4531a1202dc13e98bf050635f205bcd7f049a179c53b8d85085a01242298d09016e54246a28831150e05446be87d181b244b205bc44328f6113c37e86f10a12080c87040a3816a02dc6c840a1aa123514a3d84d71a1200fc4b287e70fa2203405180a101b2002c6be9467303e35fa4b2cd450096198432c85e7289e590c6ab8d7f30d60574a7091470db629a208dc453088635cc2c68d091afa0364a3d84d72a121d7c6a28d7f150e054405187cf0fca046c18b950128c516362f285eb04fa624cc57440b9b0e363c21b85e701ba128443287e5022e513c0a481511aae02046bf986b04a61b6c57d40b7800600fc37b86f112ca2a0c05b858d088e102a2c6c965254d02de00180b715062b244b286f70cba1bf42f2858d132214c42448df31bfa380c705847317512b264b285d5171228fc0f24a838006110ca3d86fd016e2594378844f0a12114c6a182031c0e348c0c68d76947f19640778a3e94b317ac2f4804b0116296205bc003016e25960b3896501de173c0f24a77890a45a24b2c4f32a1257b401f865d0cb2179c2f585e908d225942a591a10912350c025808b2826296619c802e92cb039c0b385eb0bd2350c025808b005e077419cc6fd0dfe06f40dc810e816f000c05b92a70bd21794ae786fd0de20ce42278509088e360c11043398bca111c01f86f70bce1bc43b2930b31862d3c48240b7816e113c50840b788de00fc37e86ff0cb217ac2f480b72a1213cc2348d430096)))) (q (q (ReplayFast.packedGroup 6 0xd7c61c41e99af218a46bd81e901a21bfc378831706624fb412e88070e4a360415f83012c4a0f1a112d4f3174662b460440a3807217ac2f48226801f028c06c84f30f8e541c05f800f1b7e357406c8dc30a2e034c69786fd0f9203640698d2f1afa034400183e70dfa1bc42858d49243e2b4c0c28d712b0206e423792e8801f1f1c2799507017e0ce405180d301a2000c1f385e50bce127c3e8800f1ad61fa46ab8d2b1b12363c6bd86db1b0a0d1c28b8d8119b60afca8694492a5a272c572400f8fa20ce405180d301a2003c31494511a55003e3e887c7093e13cca8380bf0672015c02d805901a2000c3ee87e91b1235ec36d8d8507ba145c20489bb10b6003c11247e9893e4a9c892825d0dee1b5c5128301294a550c3d847dd8f8e127c2799507017e179c5168c0b18911f463e3849f09e61ff23e3c4f30672028c06c80d301b6034400183e70dfa1bfc3788d871aca34e46e08df50c5236bc3e88dcf067e1f1c0af850b1aa220c419a84e31b3a0c7460147c79bea359437b865d0dfa198437f81e3038206e46fc85350f3a1f1c6eb47d18c5236bc6fa8d650dee197437e86610dfe0594c5a81e31bae06e41a38df90a6a1e743e3c3730a2a30cc1cf80a489e7028c06d84f31bfa036c6c380d9300a3702279c0d106724a4c279462b80060f9c2f7984129ca0cfc6ac44f3814603640698d2b1afa13cc24f86290db6363c6c2804b1aae1124068800307ce1bdc37e85e50bce363429d851b19b6280ca86923d04ae20c40b18ce086730b5400183e70cb211ac2e485c71b210b5600183e73165028e00183e70cb234240518d1705aa119c2e79507017d0b5616a80a31a2e341468486f70dfa179c2f487c70a6a18ac21f841d0672340406a8d0f300a348a19cc0511a121bdc32e86610dfe17ac2f481c103720ce406080c51a260dcc3ce802f127602923e3cd1f0dee197437f85e70bd21bc405f8423256e346424791eb00fe10fc0e088ad1a36344c68685150b660d1c623462b9a12057c06881e48b23057c0ee42d58146345c68480d10dee1bf416a97670a690b5637b86ff0bce1bc48ee92b68147341400186f70dfa10041ee80a31a0603dc68f851b0a76164431592df0f8e34040d4847b05a91f1e28d800307ba342402b805b01a223d4974846f05aa10140d5885d1a261fdc16481351a1a0cfc8928d108c57146c00183dd0802342437e819905aa18acc628d008b23146c68180f700060f742008d0907ce16440cc82d508e618ac68c8d010b9e17240dc8dd91a3a512c68345918b5a342437e85910b8a15a22c8c51b00060f7402b805b01a20f9c37e86f11bb2346c2858b4b0a86067c0d488771a0e34044298c6125d1028e68287c700060f7468280a31a32035c68082031a0e03ec68f8473033e0b52051c0d10fa2340406a8d0f1a3e127c6908d010076100400186f70cba1bf42f285e708f614ec2498ca313b232942f786270146329c1a886d70b211f4637e87c9840615c23e3c51b1a3d026e12f80390dee1bf42f385e9057e026cae6913702c614d2392c05700b203441a38b1485ab015c02d82d489e71214279462d88ae28422c6c6fd08ae15ba279c5e70bd2586224fc44b1ae50b5616a813288170f7420243f9903204c216ac7f310ae1012111c5e50bd6549c9f59276823b43ecaad411b81c61daa05ac5e50bce02d205bc261240d02d6c5186468147342ca968d108143145c2a1409f886a127443d85428137197424495288007284404d80a1013e028c00186f709e61bc407085cb28a21d9a050c003016a028c04d809f0142046c22e80b50006028c04d811b089e34e405b8d250cba179c68081851a5234fc2478c2922d211cc69b40a18236172c22784f3016e349401f86fd0de2509c665947b1a6e135ca4b80a11a66077c0cc811d02b205946938d31067a54ea08ecd391a82197432c85e703ca01dc03280ed234e34bc36e94fb1a59046e05b8a3f0236079469e8d250cba1bf42f286f10ba6174469c8d3b0a1234fcb7284e1132234dc9e0951e82371bf4378807d02ce1424a3d40b78dfa15a42e584ff1171027e04d80a3016a000c2f285e92b9e135c04f8759023613fc51f80b702be34ec0f281db0b5a174c0cc81bf037634e46658d271a5210d460580fb292902de22380b71a5e1d6c69883d51a65046e00180b50146026c04f8759088e02dc697875b1a6217942f495cf0c4a00fc32e86fd0cc21bc44de85090ae64af40508d3305aa5cdc69682a306762efc6488bba8143172c24c81bf03765bfc3ee8cf0813f028c001809b007e1964070809f0142046c27981670ba211a452c81e28237000c051809b013e02842f285e92b9e03d637e86f10b0e1422050c0e10096111c05b85e50bd2573c330865902be13fc90384692b0e096c14b409f8136038405185d30da2442c0f2409b814602d400186fd0bca17a43788d2b0136111cae780a1016e1d6c04f844f0236142205bc5e50bce2c7204fc003014602d469580a11a8a35fc0a88d87006617942f4809b088e573c26b86250dfa179c3788d7d01ba092405b86470eb21eac6c489bd0a1210d4684858d0ae603d46bc9501062e2fb46bd80470f821f343f1809f0012046207ac6610dfe179432c86f103f20c7419a8299170632445c040b79afe35f41248d8701ba35140a880330bd21794ae784d7088e) (q (ReplayFast.packedGroup 6 0x11b448a803f0cea1dcc01c885b2e1e5db4031485b90b6253a451c3012e1d216e01f90b4900f165c3c2446d900e11b438484d70226258c1d48071002e08bc01f9275056a26bc4d8866d1db2470a403c9b508db2454236811306f60e344b3894304da19dcaa8446d8f0e23743d9803f24ea1c243b980390cea119c23680630ae61b5c3ba970f100d207e10f871e8fa30c1c48e476b915e1c6e41197ba8a1b138c2db414191c2222ca8b4113822609a401c803d22e1044e0a0850d02260c2c4ac838d20e9143642d811289bb00f401f89ba828325644ad838f11d9044e3e88113028225644ad414182261c6c037807106b61dac45688e111ba222c40f895302821cb428685e10ede00f401f83533066228c26e831f201d228e333803b007a00fc7738ef10bde136416d970e8ed7228c3b58a30915b0504b50881f8ed626e2089c1130ae61f4438d814126a2232c872881f115a5a841c4897c915b0e244cc481f914622b2089c7d10226207c456c389128d207e01c803f2d05136634486b682271f4438d850d00de01b401e803f00e201cc089894713361a0447c87790f5a26340f285771f2a3ffc3ac881e822724443e881132e46256a089c50d00de01b401d803f125a136434087790f5a1d643ad81e51de60d4c47f89ab022622e226cc92d0fa222b44ab87d10a1a1c6c38685e102821dbc037803b007e01c41ad89490e5a0e94183835323325e4446f8759117e1364841492d8e26244439b87d1115a143426b806f00da00e401f807100e60d6c94687670f5a15949d984bf08c924463e888ad0e3617b4286806f00da00ec03880730c8e24b44aa899514521a04488877902261eb449d8a12925b1f44496894712a71dac4cd492d8fa222b438d850d00de00ec01f807106b6263c3b5892d12a625224c7c03b007e28c44dc89538c4e0d4c8408ef720e522b6451895b0fbb19cc3ee47d1870a0e344ac899a8e371f444c7871b115a266c1c689468fa30e143e8895307121dac51049bb8cf618124d2c689236522b601e803f1159259610e82b48a1b14344b2894f137626944e1496586ee0e144b249bb8ed64a0c4fc8389130d26961bb894f06f61dac4fc4965930e4a0c4e149598cfe00e401f858b08d524b63b589568ca31944874491d8bc2495a486c3a321f90506286814092133b7471981851eed241e0d1819b1e5123a6741819f1cb9214e18f8f8e90330decbf2450d807e00ec38b84c70b0e14320fdcf71279a3c820a0c1fb0e6a550c39a80150026214c40c806f00da241c49681db0e6a00ec01c8015123a27ac0a089a5025e4ad2406c6691019207e01d803f103d206639a86ab00de01cc59c8819123a159240cc6ab1672206439a890d2a8623a4037806d03ba2474484853f0b323fe240cc06f0d562ce439a8073123a159440c491daa86005400990e910a74e7c0c148198d562ce439a9543273e206240fcfdd2e323b7a40cc06f00da077401d8039002a004c0c1881f1032214c43bc18b1c25214e0c284e31c6507ee037806d007627f44298877123a430c0fd895f0d02162c3bc87ad143a24ee0f288b98aee3b7a0fdc9fd21861c6c511899d00de01b401d803d03f62f8c0f28ed090ef21dc48e48ad8e2a4d7a43bc85314720e4c4ce485390ee214c51c48778e3200ec01e91050ed6274c1bb895e90b71c649ba4853871e247240dc73d27f120667bb84e31d9d20362ca9858900f19b433789528fd3107429d47dd8f561de23e8c67b0e2a5d7a3e4c66923851c6e38d97f88f8f1eb483f476b84d21a04aa847258e4a24c42d0892a8e4b16942d389d880c30f74030959d10ba135c9e484048c2f095422086170c8d18b60ba83132d3d18a61d5839d17a5181e8c093390841163606b95e689fb13b427e87028a170a249a344f390466192204c72d153d0d7eb128abe86730e2454543378e62181a113c6f321dd086638c8a8b0e26028e1c48ac081375a8454f4059a3fe2afa007c09b00b2355c00780d10432359406b8d272b0e07940af80a2843318b4007409b80b2355c00183e70cb2026c23185cb1ad9026e37e822680b31bf402c809b0432089e2e485688433016406892930136034410c805903ca01f403d80b50ff9089600e81228433026c02c80d1142207a62e494508137000c1f3865930ea016406881e5001e026c02c80d10146580c96f40a380ce1bfc01c86fd014e46b4087817703bd026e02c809b01fe4b7a04dc15f01a2000c1f386591eb64c6c0f24059801e034400183e70dee1bf433086ff0bca19642f5821900b235bc07d82251b0e035c06e8d2b1afa012c04586290146561c9f58d7b021e118c13e8d7906e207a44c48d89044e0974a79915b09ae07fc6c7809b088236046c2853706be0d1c28b8c32844f62b45d18c0107062a22112c22700b3003c02c862d1b0d0166007805700b203442f285eb066d0866007805700b203442f285eb044a08646c3833781ae03746958d7d0146080c9f5876b066d086600780d1044a580ca52800307ce1bf437884571b16086407f8d450a1a13940ca8adc8433179c10c80a300d6013c0288a2b1a561b6c06a8d731af9089611282278b1a003a112cd6f01f6003c06880030dfa198437f85e50bd6361c06b80dd1a5635f404586290146561c9f58d7b021e09f4a528d7906e207a411284d703fe363c04d8d81068e) (ReplayFast.packedGroup 6 0x2a1e00994109507004c9574a698026487252cc013256128fe00992949473004c9324a3180264942458c013116128a600990dc8993004c2644a25802646b20f0c01303c1288e00991469443004c89b402f802600ba040c013010118be0dd862f02be077c83e87af1426600a317c1bb14420384076862f0e6a1cdc50983c9079a0d9c890912305a518be51080e701da03bc07081bb1426288c1e683c92cd60d9c89082d322aa18bc8914a238376284c3d28794944358940dd83c918ae26c250ec21f1405286614d826f04da060a509c69d2ead280e3db91af2ad127f611a8c4f04aa1da24fcc5510f5e1752387c5e10e1e0c1c45e49f18dfa1be437996a293d7134c266842293cb1aac351823093a7004c2249226826305340984039886a00e22ffc5ff2879273e0b1915093970c2c72949c38e022fa24dec03530fd26ee34f94dc933b1c64b52494f8cce267204ac095129d1636021858c816b112c05a4781874a1e024dcc0e13169262e2cb898a822b052c08a493781f224da488c0e51221102e213840a80331cd400c44cf899e5ed24dac0d3304926c638c9368935f1c649aa48f5837223d24d5c16102c61da24cfc7192d352676343920c93371c64b4549998d3e588a4cac7192f6d263e01b959c931b1c64a42498b8aea4cfa4c3c1b7270d045607b811493070a34b2349158352052c07b851b122a548a01cc5b300712606b82837b071a2c2248ec38f123925f639c908e92ef13142a6936e92e30d940c14967834e3c8a4b1d2dd07fd2586028804d0a6514de266853683c7019c03281e312b114de028804d0a9a1ce429b495f8a2e3af24adcf5508ea3d624acc05100963fc474184751fcd255e2da8ff08a1f4b049a1926f25da143c21e843f229211942eb86832c09255625292e50916598c5ba495390da617a411d84f104660da4a7c01304ee589a4a5d2012432129c33a869f0bd2179c00195cd07ce1234bb78a7f2aa60bbcac349498026480490c825f094e1a7c96184892e3e038c89b86f10dfa1bdc2aa928f0a6917fe00986a122461cdc31a944529a2455438c85fe928f1ce42b2494382c6485249dc10517ce4c4a49bc1872ab90cd638c8334925b0a0c0c58ce8924b004c63d44fd82c613f48a8491d871224661c68a5a922b1f6c42b80b3001a10123dfc03101a61efa488c485019123fe0a785af0a5d23e6262873924e523ce00986f90ec25874130934091db004c88686d521b122e620c97f6915700cc0188e1289db058c27691509147004cbbf947289bb175407782d687631ce438b8cac86631c64198411381ca50ba04bc0130df61c0458c97b5005d01ce0ad88ab0e326082038c1c5262101b60a7813280c709d40618096807f004c040923d04be1d8a01ec01301e2443491e8762807719c431e943e8073054c28a81a90a8e499c46040178cae197c14e40138072004c1bd80168027044c0368071060200ec009970f129500e6b12803880770e3400b4039802e004c1d8928080274a0c00940198f4e610a00bc959076228e4009871909ba005c518867512b21e94031401792b2044c4bb82e10d62044c0368071060225641d88a390e6a28843588113002e01c403980390c8e1a8c9948959076228e400c803b0eb6483a01dc013007600f4197401992b20ec451c87350d6201b401d8019007e01cc4f2841b2ada27e4c2384bf1432125c8268eed20b6138c3ac9056807325644dc80710226005c1178977076228e477a8a290c4e087c80f4013802625641c488b9022601b40388039114501be23d9050802b1a0c2334013802a0ec44ce801312b2266c39a94b306f62602009c0391332044c4b082e100da01c41808959133619a401d803f00e6260c009898d097e125cbb088b50f66613c4c3956d1316165482c40139306004c0368113019600e44cc896105c201c418083b1133a0064039806f1d2e4ce4831847b083a415200ac0391332044c4b082e100da01c41808013018e249400a8983015e3a542d1859d131649bc4c640158762267400a806f11da4602037c3b10a0e43d44c34015924a004c089806d018e00e44cc896105c201c4180806f002a078c73a8fb7035204fc78e48ed87621cd44ce403992b200e41d8899d0f4a19d4031403992b20ec401c8a390f4a018c33b88b9870a256a01cc03f12b20ec401c9625014a19d4031838d12be0dd44e98fa70d8e119a456c21f0f6d0ec64ac83b08e0b199c1d48697241a468c8df446d830a3e021d8c3b112320ec4236811300da01c41808039007a0a541c5895a88db0ec423683a90e0a099434b82dd115a2e6c4709175055a528c10e82b51452087c4dc48ad87621cb44dc87290e5a1c1413e81130ce61eac97789b08e0b0ec4a51895b2e1e19dc16d95510e0a09b44e74705a94611b434b83b1022600ec00b803d00e20ecc1ba899b065e08bc4dc8351056a1cb4b4b8a2888db044c1d8895912ed0ec645692dd0e0a11b408988b912e2259c4b183b12f5e23ca45cc8ad1172267c1c188fe91734b7438288ed08d922b696e870508da1ac445688b9071a2524476c2e111d91c1638287090e0e13744f848ed88da19a43448039007e1e1c1db88e126a6222c2b996bb0d7522e623686b1115a044c1c68942915f1c24bd748ad822601b401c803d00e21a0c13683010531201e395880690b71a6c49b446d871a))) (q (ReplayFast.packedGroup 6 0x1fee15d83c686fb059c9fa41719182061c3f788150ff60df40b84d779ade35fc6a2866122a60dc418d8187151623a4a5288188fbf11d4ac787df081535d60e293869ae738cc0c58f769adb38dc0c58f7a837f06fc9c34c7b8e320c943814bff808e010c7394915922a2ffc125823d204d2ffe48a90170482410248ac23f049a092480f42bd857a09441174907a6f600ba476c72b18f523a69f38a8b06ee296a43bc18710ed23360fd81a1033a3972004c2a5001122d6163934e912729340418a528d331a6434ec90711d11a667368f1303523dea329ccc9252514e62148473122912065b7847708e63ad2236c46d1c810fde354986c80b30c2c02c8ac10e02162c2b440598616016455c870125810fce1f9802e80b31c04185830d14e62a7c02c8ac3090223743d988e1111645f41c6935114be2aec30c86250c7a2afc344961f07ee29d2240c72d2ee6224cb398a750b2e29145ff8ab687ef19a41c6935114be51e455d405986161c0434e805915720fdc559917d09020f0c53a9625157e19a424b9761116a1ecc1c6984f26a2297c55a93771575120618587010d3a016455c83f7156612048be8a45078a077c2ce962515721dcc4818abf092e23347f88abb071a23b4bd68a5e89030c2c02c8ab90df647fc0418abe87ef0c2c1af830b07ee0e3452f43f78d520c2c48184810e0e1c2455d8ab526c2194c1fb826f16cd1206380830b22fa2a7c37f972705c21a3433486a91f225eec31288d30c3245d4912888b15761204bb0888d092a14e49df40598f060c2c37d80591566460428390f5156901663d386fb00b2620453a405986161bec02c830b153e0c3499c888d043e1cc415082370d3211bc53986b10cd20b8481f902105f635b481b847308f65d848cf82aa9adb22342009169237a4d848c3985715751e6615083c48567087c2d1840305651a7637d91d314ea0c2c37d957f15662a7c539830d0f320ba43ce888d046e1a7410f8abf0f4e2ae41708497203226b48154bffaec62b0c481859b15662ffc2b84a73861629cc54f8d6d0df60e841d28a752a862b0a539cd6d0df635ccaa18399073629ca6b9c399073e2ac26b8c72b154935b66b6839d0732290a6b6c30b148a0e8c54f4d6b87ca00ba6b3c3232281359680081971c75358680081891dc9357e0ec82f891031e94440403d8e6e00f2492c5d90baa20ae0b280ef1249194e2f2867d0cc5120634387310c4e1ad4a5a860a856702bc34c834f056620ac32984808027012c0094201888a1d2c3ab95990e0608046874863829a03dc18d8118800310bc06d849d10ca218c42587cd000202726aec0fb086a0fe23e9c15302aa3b5238ec0332a69101e21383dd08ea1c74203885d0fa5151628b80f70a8935660b385649a0f50f412a8d069aab14fcc1b859722253546261873327110c560128314846707cc1194d4f875a2ac26a4d2b7186a107a6a3ce7d1f420a947d84d43830a3b5a2a4c4350a9135060718080862b008c18a4d3f809e09540404d3b9a764a6a69ec1911dc134ee39c85331a621d8420c930a9a7338b40c88ed69a6f1c342f94d35850a17bc4a54d338e7260b2698c7392f021d821a4c72d069132ae2ce8599195534be59f8b4916c216545ac4b3fa9b6167c2cd8597167d30d6015802d06292e7603f807b0ac9299e61a821f1795252e53394ad173925264a4894b2f7934b6186821483eb07d43314b9d871e2e72694c4cd2f25349e06780cd004a01dc1174d258b3e4012691c7030a0a0f9c001436d8e6a550a189c07506b505d6189817506d93486b0184669a3f1a4cbc44d1d832238aa68dc22f04a609543b14d1984b6098419a471b8e3660da689c26b2c2534462238d0f87c20ffa686c2692fcd342e12e82590529341e198830d045d341607b955c902f00c406c920487f3053c2a3926700d90a7e07d829e8163179438a8702801719f4a1f4009847a205c3ec80b10012002c1fc4d0382c613ec9fa4c4187823102505c257066100f63898635141652fcb9a92ab0ec211240b4803c9a0326444aa4afb8962541230ac615224523b636b87b10e2a179433d8d0111da1aa433197cb2b362beca1f48ed81e223b4b5983029a0303c44b49315097d049e3a1812699ef00c401a803700663bac70a845d1dd133d63a189ce99d318f436c4ce18e6a1d9266dc63d0c31334e7118e4f0a2e392a665c08d0305331e12c835a995b19dc3d78f731392421a653c70d2201329624a85d499471ddc8d791aa98f7169409791c518f5049e08081269923100c2d18eb2943b48ac2619189068a14821dbc3b71439323639c943298f7169488c4c618d3e60025d8c6830b064fbc5d84c47867e4f42622c14f02a63b2a009c01319c130a6009923a9827004c67a49c9802627225f9c01317e522a600988a89807004c8fa494180262502600c01330f92206009888097ff004cc154bed802660c25f4c0132ed1105e009841697cf004cbe24bdd802652f25edc01322292f66009975289a3004c2684bbf80265b02300c0130c012eee00991f29763004cb8946e780261b9a5d4c013223d2e8e00996ac9713004cb444b83802653225c0c01324952d9e009962e9697004cb144b43802648f258ec0132c1d2c5600994c28a83004c2a04b098026443a57dc01322192b5e00994cc959b004c5d84acb80264d2a564c0132691) (q (ReplayFast.packedGroup 6 0x2e743a787430eba1d6434186b1221216343c989e516160a248c182bb1c3e0f0c715977926121b6a585c83d173a1a0c053954928a60a2c19782971f4e3bcc1358703186a00ba4f2c0150d624b7405487a725262e743ae89e5230635dcbbc49e58b1a1e4c3a180151b3a1ac496e80a90f4e4424949883d173a1e7c3a7875d0eb2029c6f58dd52a7a368434c8eed165e3bac8c9458d8e8600546ce89e50d624b7405487a722124a4c5ce874f0eba1d6434180a70f06609c32f865d0d56460cb1e858d0f1e2cc422e8b0b0ace060c8b28de496635b44598458d973a1ac48c180a922124a4c6e78deb0d6637b422e858c9bcf061c7bc4d778dfe35da6c3cb6722a52796358801525ba02a43d39109252620f45ce879f0e9e1d0c3ae8759014e179433e800b07ea4c5422e92ed051a08242b2942d005e0574355879313ca3c6ca2995291b0e3caa6e7d0f71bde3ee250cc9152dea372c6f186bd0092373c019831b143137560e695431b42460ca9e4b0b9c2a074a41ec06b00ce159238ed153065e1bfc14540158f4e4b7438e81631a06159422480148e3b4b743ae8b9d19921ac438e84492212159441e83012b3651744189170907b4b7466486b10e3a1a0c14d826b04de098c14a8b9d1e624424729919d227a11242b280671ab21254c1383970f3e1d3c3a187590a7a37540b694532892060c017989b128210541ef8de70ae6608c9f283051da201641b09795161620f26eec33f00113756341829b04d609bc0f04c479b9e28666f18df7008a2d1238ed2dd0d6233245ce8f31304e1d3c3a1875d0eb209f4949868308ce57b42228da1227a198c2b2830104de09ac033829503c2514ca24802f14320fd41ef81992afa085c6ee8317106637ac48a8dbf1b96378c6f78dcf0e3a311a419cddd122a36fc6e588ab0092378c6e79205106606446ea4f318d560c047254f2b83f63bb2624d5030db7179c6c68d7f1b0a355c6bd86db0a360cfc6244f1d82c62d6a6cfc0451b3d3c6e35587930d525e0a77bc30d066916ae6f685aa9de70fc42b38b3087e311141f083f09de308bcafa4e65a65a3994bb249e583d62792776ca471492292c526880d14a93bae13581e09dd34424233478fa8a61e3c3314ee78b1a37bc0244ee39db60644718487790ee5dac7674ed986f20e3c59d4ed186f20e3c4468bd11916189c1708fb89c0b17a47024e359c6a062c7bc4eb395160dec54d4e8594aa393e1c48a409b17362c0c78d6e97db3efc1e88fcc9663029c05495fc965f2fb472749679bfa259c5988627165d39ce32c86610539399677a841b005a08ba72fc2890522198a6f6c6b31bd9394e32c86610535361e6f181951b0d393e77181951ffd392e32b97a09c27392c70981971dbd392e0ca81911c6938fe1e081d29c733b8c0c88e389c7b0574a304e2b887e1082713c1851c6136860ae8da08b573df47f98fff1d0a16ac8014df382c64bea6c3c9151be60122203c0030db634ac6c38d85080e342270fcef522ae5d9270bc68308d12fb635996ae966f56dc0e946098f022c941cf8b3689934f841ba8385171d0a4e628849718790a2e149828a885b01fc0358bed038255fa158c02f09920f92024c0491bc63fcc6a38fbf1fca39f470486bd1f4200cc0a8842d0c120ac2429c8531da20c6476a4e1582ba56da706c3a71f5938267f88e7d08f63f92024c049008e010c7464de588220fbc6f24d9f8092367a6e5cdcb1d92053476a4e07a83e5ad2702c41f2b8936fe6df80dd01b238c2701cfad1f6e06ac78e4e0186ca1c0a296cef50a5a44ca6fecdfd20ce3d1419f902a9bfb37f479f833b1e6537f619e8347204517be7a78f670bde3cba6fdc33d068e3e72512cdf90839043e0878a249bf317a493f4d49889225aa168c2d11dea1e446a44d9d81be022c6ce94129bef3c743598f2a9be73ed43598ffe9bb701146ed4def87ae3782583c2e1160d37b67b78e751f6a16ac7db4deb9f620f5c7df4ddd808a3772466c47b20ed07ee0fd88cd1cda069c7894de39bc63b6a6d5c33b1e351af66d586bc9bd3571c39e82e922d214ea6d5c0dd1b55379e208802d03d657d23e7c0370f861f3c04e800d264137962f5870284ff17bc13f894a9bc73b4c3598ee29bc33eac3598fc49bbf00d42f7843329e11efe3df87d52845377602480471e61376e02380431cbd375e02782510101375670e8e2b06aa389a6e7c4951fc210dc21495971fd1214e18d885285b309cc1df82d89b9b036c0698eba9b9705440a58f1e9a83012c6a04937809e02022c6cfb11f5e3eac769915d1ede39d40a889370b1a1f9a6e3ccbf0f610d5619f83549b87370c865842d2159370e21b84292175311e70b8e411c3e38f43ae8c471c7d370612b825d065d36fe71480db1f6136f66df8dbc92cf259c73e4dbf81b6035c7074dbd9c62034c73e4dbb840a0cd26dccf7f1d0e066c796496792ce3f326dbd89b097d36ce1e181d28d7f012c06f80808d7b501ca018e928c931afc32486bc9b630c341878b67177e0f926d7c3d71f8d36ae06a8e7c9b53014421d80809b4b03ec0cf95189b4708cc891912e9b43050c3c881089b33013c6cc4d9f8086399209ac0f702693676aa180ca9b332d9c01781eb225d365e0a9814b1e49251617182e1128936560ae81429b0707148e84d818ece157c2a681428cfb19f46bec71521fd) (ReplayFast.packedGroup 6 0xdf632b8d6119920df47744d618b8a173c5ba4d2d9d025bbc0c996f09a4311ec75b4d159eea389c76d4c4796ce44ba61ac311005d2df66658b7d0e2a514a159c3b505652df604695fd2e165b52598cb9d107a1d8ca298b3102d200bc948856496631d8c38181691fa92cbe7e38f2d067e3ea2595d70d14be0e3456041f183e208ba055d59301552ca66b08f7e964f1a0c14d46b38d664282584c68304d60a6250cc65708d525c6474881912cf4f9c1c58b7c8013035400448b5868e0cfc836433b9e9a3cdc19d8f428c070a3430148ab87a2412a419c0e9230601a401f46db857e4702274cdaf1f751326074803e885b390472a86b31c990b467778f110d663c1a163d0c720c21acc86b42c5a0c23bbc272904e821f0b84b0b40c38d62179c2f291a51a29012689a8fba802b030c00a816316b6012435480c3116a0052061d0330029018e4d78df2802b10b402486a9002a1ac403180c30892173408782c512ce15946ac875d08aa43643a1874f304e0b1ca9e977c858f1aa49cf836506ce4c4c7cc92b709250b162c3810f80c610b408782c700921aa406185cd00c6043c8f8982708921d0c00a875d0eb235645ce9685092602fc91495f5058a455c27c867b1c262cc2087c0c30b9a112421680632b12012435480150d6247c43cf89670aca35643ae90d90e86609c9cf8367262626c424980bf09f2384c23e8e8505c25b9a061c42d00c6012435480c312ce043c419875900fa1d0c3a7982705a2123c048931305923bd4702971c85a34e7c989944c858f02440c1810d0ad1043e06189670092018c3548759304e5a14247944905923bd4a3640c3885a018c02486a90e861c5c2ae982723e213a4a2680910186042c4b840c38e0644cc7024063885a012435490e112ce0b1c22485cd0eb21d7441e8b9d2ece1594c13815d0ada1154031848505a20f14061810f2c7d0b46bb291ed11b608d436d4063858e1734870856d08aa115c02486a9304e10b441e989b017e198c58483c500c609c40f042c7858e170c2b642c7a1c2259c21680490d52005435887590eba2e743a1874f304e0c0c2b6883300fa1324a26848911560b241638ef505a24f9414448ab80921aa421690e10eb2259c3a198270ada20cc03e83c509932e7435491ed289a12240638027004a3bc2216c42d02c64b745ad84c8885b4b743cf84c900921aa400a86b1085a170c41e8dc70e861d3c0e383c10786123c2b3817b15ae115445549678f4e3322216d2dd009210b400a896714320f04709875d0ad21c048a988e8943348dc0244a159c52065c7da49819c52064476944c98992012400a8967ab0e245465080eb0f1d2456ac3944c8993012435490e1099222d60b1856d1067170c50a856489931ac43cf80490ada170c6e383c1002a1d7441984c891571c0cb1d866290670124870842d8ba23564664874308591e3eb0180ab00462cba18ac67b08d101263d392dd0092058c5ad92dd107a01240b187430629116e0a68ddc862b568409285eb03f7008c0f04049a5ba332400a81fb062a194cb0192dd199207ec18a845b0e9e1e7c3ae87430eb21ac48848015173a0c0c02492e90f1e3bb46f58def2dcd1e3e7098567263e378c381819106ca5bbc4c04049802a0c5496e81fb0eba332422d86b122122e7418187430eb2550c0e38e65046a38ac0248deb1bc61e3c18d8de0809324546f180491bc20c6c419431583f64b743a186b1199244245ce883d002a1e7432b831502ba02042228d20862b005496e8cc903f6580c18a478f9b9624544558048862b4b743a1879d0cae1ac4664910908d207ec3558015116a5e0c97482e9173a1d7411a865f0e9e19743c78e2b0f3e1d6418185670e06259c0c18315164e28647764b27862e20ca4b3ccc92f060ba45ce82350d624424181883d22ca532c8f19331005e4b4c2c68e391652259a45ac6572c0a0df42334653838a562222dc1bb2ecd07ee3a781fb08b64b7c6d0445b8ada005496e81fb0f26332422d8461015615c437e959288b74b743ae80150eb21d0c3a7879f03f61e4c329856d19922e745958b27019a22d49cf845b2e5221dc598c28911d12c9e00a92dd0eba1d0c3cf81fb0f26194c5958699164d2cb632d846696574724264445babda116a264c5710e0221dc8a984c91d6516ae232802726b907ee00a92dd19921ac45ce83030f3e1d0c3ae87592212609c17486ab1c5616ac32981fb1b3a117411a89151dcd07ee96e86b119924424c13879f0ca61aaca0b84450aca05740e780cd03f62c9e43b8eec8b57609c355865705d21ac46649109173a1e0c5ba84631b3a0df40e8930903f608d459385ab1bf92ca66e786b31bc20f447d648ab9b7e22ac6234b27965a2cd45938b2b101a2ca2597cd9503992c2e0c781971c4908ce8918233066927961bc838f07162e3a037c06f1d25241e32c846285130a248a9458d923a29b41c28a9a87e70fcc1584175a99605d448342899a5a0cba00ac01525ba02a43d3875d25260a249ec8cf50dfe0cc4146953c8513005496e80a90f4e20f45ce874f0e861d743ac86b105121aa42c68a150aca05744f28b0b08ae2cbcaa480bf2a62626a597c683233a514c3318ccb04d62502585c6a9173a02a4a269531161527963548683014e043c7758662821f1bfc37e810e8b1b1d0cabf4289802a4b7405487a72526)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15e45c74b499bca28a4b3b817d183e2d247fe4c1f9bde3794b3b8a2902fa09b48f88ddf183e2cfc4ab4de59bca59e4c468e25078e3f42712c39f0752387e5e8838f14e92d66135802e96932bec59f8b590b2a2d2270ac0ff2f4537de6fb83d307a23eaa6fbcfbd07ae3eb22dacffb0b6a3fd26f2cde51bdd255e4ab8ff89bcb19dc2b4856d021a37dc66597a30cbe37926fbc5690df21c0496e89411bfa37da6f7cdef200938162d785b11fd937f610398869bef206459285790aee0e1c60e4df3a78e4c1a6f7c5af1ff537b61c7837b1571379e54983751571378e77e906b063a404a6efc6c71bc507d638c84cd03e9366e0018ddf131e366a6ddc30d1b75377675c905920f640e46ee8f589b2b02a425d8d94830b3b8471b81851ef5092e1258243047a40226f2c4690d8e198a6f1c6cd0cc5378634f84929baf000c21984271be1365633a8d949bab2b5c8744dcf809601442454dcb879a0dca6e1c3ab1fa50bc617882f301010bd617a82f7010136e61cf83a9162136c66438bf5216231426d7d2190eb2367e33a97869b2b505c36f4d7786ae02026a4c41318c11fa601297b28c3f187c3f442c385864702690c47708e639ea15bc2b70582198a68dc1a31cf10a8e87882a3054e3a3a236c46d1ddd32ae7c18e43030a3be2241c483195606740d08e6a995739c40d38f1889073ab47a6819b1f0d07d66d89394812f120c0fa809683e707cc68d4c8d8332077a275c6ff23a90fc627583f0989f09448da4afb8b3e32aa339c69f15f500f6339803c8bff013c2ff450f8b06143a614c6692fe530960a59424826b052c09a493b8aa232323e3c1c3127513b637c84ec8c831ce43e3400b8c82002a5f4c04b18512df6346967e91ff011447f4b6f8e7e2fa220bc719082d2ca6446862719152c9655a8ab90aea2b02359c6b321292c4e1d0839b164918a61d3862894330e7492449458e5a2a224a1d04b1e760cf4821442d81ca4422168ce1d03263b2214fc089053d00267b58f0f210a3b1484f9063207e052c19e8008858f0b1c16881930859224ea3885f28e431c84a3b483387ae3f0a3bcd4132aaa5efcac34753a332468c26c46538bd2179c32e946c8c0b1e6cac344f5909e0732176c2ed05d60202265c4cb1dbe063c76744cb832a379a240c365079d116612b821a81571164055400b841e002a231d47d0d750f86333866b12950df61c1837f1619086e144821a84033dfc796819f200907ee0729312807f34848544015807e005495f865d0e6a250c01f804982c615b48f88b5a807f00fc0ae804d002a4e440a18653005207ea01fc6b10402012400a83e108c2118c39a933908ae0df4aaa944d1c5615cc07488332cca0c0467b80690472097c12e803f1b962e742d68d9f1fea370c265403f89ea157c2ae803e88c74b6415b927887c3080400a8833241e0f8439a8d9d05350f8610080490d62005495f86570ef24b8c074883306fa0c046e08b311d09012600a82010e6a4afc32e939110660df41f0845708c601243a9945319960d942b3941888c7005490782010e6a367441993391c564b8c1be8db908c62c4c1708fba88c712047fa43e18402005441984630ab20f842b69603241e158c95f86570e6a3674971837d0ad213543798ccb2cf618142ed90010ec6251412c847d17520b846df4463802a483c10086b11a92005495f86570cba483c10087351b3a20cc1be846311264b74b4283e12daa580c5be98911b2a59ea449c6b11b722ca444948338402039c0b3837d03b51e3e2408c2516dd0df600a8f6304021ac439a92bf0cbe0df40749665060218dc9e38dd700d220cc37a871703ee2eec5ce44cb890221a406b8e8686fb0df426580150c0b1d7c27444cb8402132c00a92bf26721ac4907844912d62f8c075845706fa3d8ca9481cd011a197c9c883c10e6a1e3c96096850de61d8c627860520de2f6c4d08a19166325148004a1986f6246a4a2c1951dc918163b1928d04b244aa265c20106fa00547b1920f2a52073495f865d0cae4ce471587350d62251422687530996117496e98230e0261d41f2883d173a33245ed86470f1e082430244cb802a4afc1be8f630402483ca9481cd128a197cb6b92dd2d0a0f8426595b0928b25142c18735002a4afc32e837d1ec608049079529039a02344a292dd0ace2cc43ab84e8928b00541be92bf0e6a5b5c2ed844525ba15940b491fb0ec51dee06b80dd1d2d0f861f08cc886fb08041be80152bf24e421f0c0eb0bb50df62e2941a85373cb480281a91d0d036606c80db20b5080600a86b10e6a483c97192bf0cbe197496e829b0e3238f46d7877b228626bc890830b2d1a0df450c8dcf07c2080417d8d770416478c5a589451b7f5b9c475477b853636bc0b48015257e195c38c877b25ba197432f920f27221ac41e0837d143211142b28dcf1baa113c6df4dd58b062dd26e7d171042208026dfce13165536be00a920f25ba4afc14d8719065e1ac439a87632672113412d86470bfa286214dc29b002a4b74358920f257e286432f865725c61cd417d917104ae0c046ca957096ff071c97e429b802a4afc32f865705364b2c96e86b1241e28641be8b7f089e3686709858c96ff005495f8b750b06005495f865f0cae0a6c965808316fd35de4c096f3160d286632b8a1908ce17046bb4d958bfa4a8a6bbccc92211) (q (ReplayFast.packedGroup 6 0x142c8c9431380ee0c4a618c15928c1308e0b48564981352b46048c1d870e0e3c6184c09870e52b44e88f0d18120e3c6114c09a8fe0e3c60e857726b20e946044f0d870e52b4608c379071e3042149c29318bd33c60328cf09ca35c0c8b34de582b2050a67ec58b291500f63d5869b007933a63388ce899831c5431f931485ff0bfc36c4c6da4420a32281c3a92ee645cc3c543538bc60c1c10f83530742140a606c50719812eee1d0869326fd2ec69a682fb20952e0e33a846893a30a34a638de692f305f48888b828f6b141c64f428d851a103e5f18de6851b379c14689e1051a379cba0838f06f232646f3828d17a2103c4bc8c94881f0de46f3828d071e43d4207888d075227441708705191619ec25292c10b062eecc3a870118da46849728c970f6a3034ac3440f894a27442f386a531124b942078bb099a309c46f24c81841a0cd23dbc7190f6d31e672881911e1931de724909d03263bfa636cb7508ca46849724bb18b064d0c5d896032c212ca62c185d493fb1a9420786392bb518ee2c185d684531cdc31d82292b2927ae5ed81e0845708ac31d96ca821f099c1cd810e92f312bc6e7869f0b0659f45dd826b2d391ede5a4876482b7056ca304341875225e2146c3411bce00ee3d792dd0cea61dc9608583268612dcbe384d308d21754b0296d500760a34b9243419bce0d043db8379165232523dbcde706821edc1c18b2918f91ede6f3834107061db43d3873516720db499c939125ba1a1432e888d072e178c3978b29186e319c2c28bcf18ea100c10f870909861edcc4f95a5114e303c18288730e3245fc381853d13d627f481a4c6b8e2a1d82619d1490841303610e8d1296531e9c9c880150b0657e42ec4341965232045948ff316523fa46f3876f070631f44e3888d0cd2178c39492dd18da1c242bd97bb2386234c468922525822eec26084d5004a22fc61983410726230c8d88c0d0c4a180463c4b29965231ac7f48de721ea334465d8cfd080632642838c63073231dc2b9968508463facafc909098ef33442838ff098d7379c594838318d643d463b857b0a0e3fba594c38f16520de464a4b29871e3fa46f3837918d2223420185a113a2328c66a8b29043a4b045dd87011a26279233ec6310cfa46da640cce3070632027f9c37918fd3fc665d8fef8b06143c9a190b721aa146c23d8f6903863b0a7f4cde7071e179c39b90f506f227449608bbb0e0227941c38dfd18211956353822d0c4511c61cf888b22ea099c17097610caa11c4b0b4cb9842232e27f2c1f9066131c6384870718e13f863cf93909fbb22dcb674fa384c62df27a9c5150a263d4a7ced76f234231827b9c6830516119a6f3cf9d1bce05f44878bdc9bcf379c7d18f729fa31a94b654f739ee63e74bcb4fc58df61d926f3cf9d1bcd35de6bb927507ea00ba7dcc17d169e2f727dac8c5232d304e60996789f57035c87694049f471c64a534f9d9f3a3eac7d14faf877a1b9a7d5c17d21e53e8e7ce8f7382fa3dca462c3970dcf05f446286e69f3b52b4bc74f95a842441a7c7c62519453e0e35395da9efb4d8427f939c9a471bdc691467da5da19f27bcc7370e2a4cf26e3cdc72b653dde13997c29ee75ddcb748a649edf0d4c18383a121f13dae3998309117d3cce7998dae9e871a8417796989e7f1beca304f378456516a799cb4f05e9350e7b88d431c591efe37e87be9d570f1cbc14d3d9a7a38da6d8cdb119dd2b5e59b81d0862309dc18881f68f7f2b5c2b8404380861efa22dceab20d641247a5902f01ab035422d4f31a5264b746644f2b8e32454c788c6fb0ec53c1e8258f4d1d5a41b422d90308d671acc825419d833a3f4a3ffc7ff1ee206ac7894ef39f6a16bc7db4ef19b2e3b72589c7192d452c3e5898b1107322c3a729ce5318f60a52691c6f10dfe1bf46914e079c0e5de44d64def80fa01d425f4b1f9bde0dec1c48b1e9ddb5b84c4e4ed19da23fea10dc25b04353bae6cf8c61286e5dba774c1ed2735066e7558f8503363d2a244c4892cbe122a773c439086a43124d3c9a7025e27b23aac7552bad3b7e725964a9da7196c32f86dc9da340142d98ff48fff067c0d28f20853f0a7c3ff958a82630cf40984cd9a222454a658c0f729292d8659f8cd916c2168c6584459851a116275cc14f1d713b3e14580ab81d602aa75cc1551e3d3ade72f95869d6743447b48517216d06767bd819d1e513a4e73f82a51f4512c636b88e6895b12b4258915a9cf71cac738c72d15492fae2bc857717d539963a687410e053956263936e82830504c2e4e4d829a3c9271ec443087a0f9271cc2050661389e331959330f1379611682d283e3094c0f84a298cb60b4a2a0ca110a8112ee25d8de48a8352b42a08e27145205b40be8e39071e2bd45708a4d2c122a9a71cccd719de2d7cb048c509c4f5e642a0c5410f62255a6f7cb3b06ea2c8a2dac5b52001255e6f790008a8315045328957145205fc0c085410cee5a1401797770622532c5f99345040e41bc9ee94889aef082401d4b2b84e2614a4abd7990a83255c5958a2902fe40042a08de496930d646bb4b2b969227964f28b2a9c4b0d641ab84b49c0b5ce41984de59fee3ff42d98fee983f27243b0495792ae28a40bf8def097615062a08dde906720cc7db49579692307a25dce0512ad12d625d84b50101307eb868b2b0716) (ReplayFast.packedGroup 6 0x1bdc32e86fd0dfe179c2f585e9014a04e41758b190aa63fbc6b7915316922d04a6b80df091e187a175c00307ce196423380a50272108c37f82eb25be403c05285e70bd2108c9148139095a1bdc32e86ff0cb217ac37886d90ec64afc1ab94d7172a2e840618983225d0bae3ae9152814b108c37b86fd0cc2179c2f480a50aa615547f78d6f168214ec20e87cb2aaa037cac386bf05d656c412c953c814b3fbc21186530bce17a491484ad201e000c330865909921d7496f8b41001e3fcc59f80a50f4a0054624807704722e746bf960309ae452c4c78b331b5a0cfc6b14b3f967e3632264c423201e197495f8d19014912b6211900f0ebe11343ac84ad02c61324819856489931bf494c8fff0ae112b621187590ebe197437f85e50cb2179c2568fef08461d6432e92bf014a11343af900f0dee1bf437f86f11a322c642aa8d6f22a613240469501201134663298b3f1c1512b609c8d19066a469441886de8847108c6d587bf201e33c2211c4230dfe348c96f84ad0ffa0b5405a86e380f64062256c42325be080c2f385eb2a5a5bb426b8d8929ae54ac37184ad24ee356c02687bf270d356e00184310dee1bf429a800f1bea02fc60544ad8dc6179c2f5842325be4504a6b8d8906ae5bb426b952d0bca1d6c225849f0c8e356c02694d5095a586a6adcd5b1b263722371c4230006348ca968e730bca54943718d359af2342469a8d8e8dc7403c32c875b0dc629926adc00308621bdc37e85e70bd214d40078d5b2b9a302c6fa4d238846403c37b86fd25be44ec5a080511632395c6058d231402115ca92501984b60cc48a24df5800600dc6fa93c28847403c2118dab19e21efa80bc7bf03bd36ae80781de88471bf42b484231fdd1de62cb859b13b1108e96f900f0dee1bf42f385e908ae2d04a9285351a3a379c80b95cd08464a9c23787cb0ef25554ac390190f6255fc16482231b55406632e86592fc5405e07a800307ce54ba08cc4e30231404e2e98761124a1d92713c1650cba19647139138a01f1bf49604dab9ab636aa6fac14f1aad36ae007800307ce54dc01b88691bea4fec6d54d5b808e01146ad50098cba198432c86df2da644aa6b7cd6f030e35126c9c243047a364a800cd09031635ba7ffc6f70de23c74b7687649c4f41f436f96d285170a2c7134ff7820a332a72bc01d00ce0492707ce570322383a7facd2316b53fce6bf814d1aad3c7e35093029def50f477b822e960f2c1cb994c25a79e309219dc33b067a3c7a79fc7191e7d385632f865b1c293fc6c3c8ef704f5085e725829522ee085a7f7cd09032235127edcf770d9e198a7eccfbd067e3e7a773c26f238d22d681888b51e993b967738ee49c9b3ae47268fc0976703fc6654179aede13fcbb8417582ea05e40174139976604e49684f478e7215449d34f1f868e40a270cc27324712ece5d990eb08b131e663c8197032a3862789c26d268d3bc625785d49dcf061c7bf4e3b9c76064477247dfa13e42642d9909485331f7c82d405580aa0a62753cf471d4e41a481680d5208d0a8e151904b20420aa474b47dfa0aa3a5c82787df1f013b5632d927a9d930c7482147ab8e72159c29a42138f56084a758ce1d03163c4a616c6ef26d904a639c80531a6604a2055c6c701551eae2628128827330b40be81390f56116271ac17d078d24262d989089bf301441ef8bda9bab19d423341399766375409c97a70f6137569378bb2950700bc541984c827b16cc09e460588ca5b5c30296e48ddf1bbc379853496173b9c21b90ce853309a46fc82988f2f2c2c71a45278a4e1e5a01fc03f08e611dc7584d219a423822242c0e50909365e2d98fb29a3b365c778814f1d9110ce6ea8d1d217e10cc8514e919d223fb42188fd89d2310d42178fda9bab10d46ea4df9a74645b416747d38fa637e2242c4851fd137e66fc8fc09c0f11dc2398e909bf3054476e4dd5885e10dc8534dababba5d4421890a49a3b10c421c90a490f710d424e887b1fdd32ce2aa8553010130461d2872d24b65272603d5292fb1247648e9258944b36ac78f48539a3a3b52297ccb3092e33ca1a0c39f068114b6129916e8a133dd40c38eda8273589409c4459870e304209ccbb30272025e86f95c721d2071c354848f038a206c249817b02ee2d546ea874f08aa113c04b8d2882731e7c09c92211821084e02989890a6904f621a852e82731e9c09e4129825604a49ec8138827b2ecc86f8bb30e7a301c2848c2d0a5a07143ce865d027604f4a89922104261d743a78d292b56214a109d2210ace2ecc39e879d0cae0ba4a898c070a6245a41098a251afa37e4703875108b2214a7f7c4350a8d28963a684411449381e6fc87511bed37e66fc8767157a1072109d1690cba505c703941f087a392c1ad841d005a084c429452d985a2ecc86f873d0ace48840bb881b0a7610fc3a787591bf214b420e4509980e2ecc2628d330a9a1c5c0298509182e55b417481c508ba21da7f4c43d097d301e60381bb185b43a45d9496786f2259a603cbb3180e172c86f4c079766301c610c1b721d1301e6038bb2982f55b48b488f8981314cc94b853508822f92603c73d0f3a195c266881b1bd229e49494bb3981258947f48c0924420a340418f6326720e1c6078bb31842301c61687bb241e305a7f4c387181248843cf8c109e1b131c284450b81d2))) (q (ReplayFast.packedGroup 6 0x3ada145c003051534ee00197a2856f000c15b4d3580065df2698c00328c134ae001963e9a53000c6944cf5800633d2093c003024d01ce00180729a47000cae84d1b8006603a68cc0033091345e001979289db000c27644fd800613f24bec00312f9273e00189ce9a13000ca394d058006621a668c0033041312600196589857000cc114c0b800647ba5fcc0032c652fce001977897d3000cb104ba380062e8a5d3c00328b92e86001935a973f000cb154b95800659e25a0c0032ced13c600184f08657000c1954b3f800658b24ccc003133126be00189ae9633000cac94b0b8006560a56fc0032b4528b60019452943b000cad3432980060ca2508c0032bc5266e00195a0932f000c8474109800604224c9c00328bd263e00194689313000ca32497f800644f24b3c003232513e600184f891b7000c46d490780064a22080c003020123fe001919c91f7000c7d348f3800644fa331c0030cc51c0e001870291d31ce43db489386a20f62347c6890d1e33e23c2ce7b0f0921c63c292170e562b92418c3a9291d1b6632d865f0db11ffe00187911c011ff635097e8804f009c01681e0834b069469c47cf8dd607a20bad4cb02e91f2e1c796e284271bd437d821324e11efe0018161264a1d52397c003135e4bea37fcd9920dd1bf62d689d088fb46e423e46f7800655ea378d6fd1ff106960d28d3c8dc70e7c54f4665a33219946b846d7a3321e3473846619fa22b9232ec3d713011966001830b14f626c2329c5a7254106763ff819c8c57000c3a4832a84ab0954119461f85d243a4ae397cc834b06b470741a18c3e06840d281ad1cd9068630f8f7b03423a0a30fcfd31a363dc2302c2e115b517ae50c839f148917a68cb91bf0e5a2aaa2f3c5a70b4a2b1a2f2c6f51f8917361c796ea8a8b141c56f4537894a1812281c6970a0513ae2cf8dc289930e849bf44ad820e266a24fc49516150bde17b8d948847259c47440c3829a030a05ac68d016902962a980a4880f166499b43f18cee13aa1f0c7ad1e8d0d563538cd08667173c96242eb8de60fc2115c6a704550a1e1438ee885ab0c2c5f942818dde34ea126c7331439090628a88fe84071c5c6c041e98e5e21c207ac6f311e5030e11f83548003064c00040bf8b46354205ac39b22f102963778d3080c303c42248b4280833b6452a800f86f62912001ca110082003c032800324c201840018ca100810186020800f00d2000c052865d0cb22fe436f80c3122d0106007833300a201340528422801f000c05a80bf0082000c00780ef11f651443fe849f00c102fe020800f00061bdc37890128083000c02080b59942003a020c0410006003c07781e8801f284400780030b8a506c16a400f801e2842030cdd107ae3712007c00f00831bc437b80410ec9003e508800f0083000c2e590170005003e37b86f10ec2000c3df8e268007029400180370dfe17942f580b5017e0a046c8875901ea01ac0268041009e01440328067001e3fcc1208dd704060cc49f598bf04fa093436b85cd221244b423780611a2d093605f82810dfe080c19885e50bd64fac16a4203814a02fc14080b51b221d6407a804f048201446eb8003006e0104026800f1fe61f043f18203044b019c112420380a2013c02686ff0bca179c41883351a9625fc4c989970c5628b46e98d051aa503d605f82810dfe03d419898bf04fa02d4175816304ae274c2f285eb27d609346c887590bce17a4909820316b61f2c2ae841d05da62ac20340f5816a0bac0b180bf07c2274c11c80bf281e02d46c8875905024f640298ff301e90f8605f824d016a0bac0b1800307ce048c16a802301d257f2126c0b505d60a041f080be848312b412682411b4d12b66e9823f1b690f860b186ff0bca17ac4c4833127d6095c4e982d485d70a0405f80b51b221d6405288311a961bfc19a800307ce17945cf8a94850302d43ae8d9081eb003c00185e70bd2135c2a6898f245237c4a858d9a817f02d46c8875d2a7902d605f87fd25be03d417580b505010bae37f86e2850303d417592de81eb4b7c05f87fd00060f9c33086ff0cb212b48a9950101ea53d405a849f00ee56c423540f5817e1ff437f91532a02352c31280a50cc2196426484953146127c22b829701ea000c1f385e50bce2a5454b8a8f1532296c386921f1bb20f843438281112502fe05f816125be3fd405f85372a5a115cc64854485d70bac05282d52276549448745459ce6000c2f28d348a6f02fca9682eb014a000c1f385e51b221d6c5cf952515d9088e57b837b157502fe05280032abe132496f8d910eb636246a282231b1e10c405f8b4118562fa46848d7b1a5654ac12080d30f9d02fe0018d8908620294a838d57017e15146c244c9aa4a12b607a82eb014a088c56a42eb895a0bac37886f70eca171c50844ad8dfa0bac2b485c70dee17942f386f10ec2493425b930a8847302c48542eb80060f9c32c98748447000c1f38ba6814b108c0528ca105aa0294211900f28350296211800307ce196417580a5200256bc23540a585d6029421184571b1644ec11185371e39088e175900f0846029422b8d8b1682003c89d804f02c6112400185e70bd248a42b284d71b221d743ac8ff30446263c6c242eb814a1bf47f784570ad1037e78e95af23e1029605284230dfa15c400183e72b5e241a052c4ad0846) (q (ReplayFast.packedGroup 6 0x221c3f888590266017402b4111833e03ec21484730a3657ac44288870fe22164099805780ae127206cd06100023e04008905b20c6067c06c905508e6146caf5883f1181036683080011f0203ec00880d909c2417c831819f010e3904073816702220b1426b81890b5a22a422f818d0a2223043f7884902e215fa0c6c3df1322111420f92ed1312439c318959f0ec63f4411581f081b341840a580011f0203ec0c481170fd6220c006c5ad0af90006008905b001a3a5c3bd80d900023bbc83185390a1e4152000c2410002413c008877d0ba9036606c89f91ddd0366237824120c2004482d800d0ef63a5c06c8001209e01142d68033029603dc0c68e4101ce58142a4845f091e418c64b85d50cbe06a421d83df1b52262411c85110a9621a460d8991086e083c832900d04c23b22120c00d1d2e0364000904f0022416c2d685c51ad2418c82f8eef0352145421a8cb0801b004447a960b2e2a348c87a8001209e10ec008800d2c210366000904f0022135cb388eef001a4184270905f088a03640dc8d232c1658444aa40d989ae59c477790630022416c74b877b0a724154000904f09ae59c4777800d20c2138482f801107be036428895f72b71036626b96711dde418c74b81a90022416c23b85ad0b522302006d6711dde004482d85ad0b8a418c82f8515001a3a5c0d488c10fe62164b28400da0c659c4777905b1a46582c720846f01b214540a5887a80030f9c4fc8001303a1714162400193f23bbc0a5801120b616b4120800d1a46390406c800120c2171483188cd20bd0036008905b048210bc2d68e970ef61274432886110961f541f4800d016606a4831424188de582c74b847720c506360c985f92be500462d680ef0b9e1724831905f20c2053c28a818d209e137c21888791dde0b5ca4a80111099063683185cf20be14542e490610b5a2d4c1ef818d1dde1384a2588791f0210e422990651c821144b18819317f237140cc81a912223a5a0c6cb5307be173c82f90630b9203bc09685ad02be36a40c689f914ee577c7c08a210e7e36948f48439132218cc832418da0c6173c82f8515029e17248308e9704823e04bf0818d12b509065a980ef02be36a411c83df00a2110c2e490610b9e417c83196713036135c2298e410062034c120843920ca1144b188bf916ce13c430990df083d2d4e83185cf20be172483085ad20aa10ac43c8eef13f217242b649f9a1ea59c216bc19905ad21e628a84e101ee55bc4fc88791f0206a40c98e971a463902043c0d9031a021ca0a809c9443135c830851120be137c8278a212a8e3cec2ec85d52ce2114c7c08e41031a021c8c54a21833228849c38f3a94433eecb388f81033e418a4fcc4e11961256e2298e4090c72a2c54e90b1151116be22b85af20c1000e33b80028b5f32340ac81110ae63cec29e90630b5e14544518c2d1bce2d4a2a4c1652086056479d816720be057c7778e970a92416c2e4906120c613840d4851511821fbc3f188628a9316b40ac816702be05940a4905f1dde1524270981d08ba41822a4d0431e76218c3f5887f0a910cb607b832d063a605a466c515013d09861308a20904b3abc75d842f10491bbe3778e9f20f611d483c46ef8dde3a6c2398e9c8ddf11dc466464392b639a2307c5510f5e190c30789f918421bba4fcc5510f5e3092321c5830f5e154477886430c8a18d44fc85d917024a5a713c55112c13856398860c963319d434f92191632355ca674e0d8d8a355a1dbcaaf160a2ba456783b715f937d62c185de9a9f0ecc6a7454389c2150a662c51b0a263d824b1d12303d645bcaed45f78bee258a08ec1a7068e0474ac84cc3889a020413097fe8c1b1a4c10f860c867f3d6483d833f207132f6747833f1cd531be084925c987f154400a4c258b06176260dcc2511812e4e9879738969b04240a349ef8df61e7c8a148a393de228c6628df530e2330a56ac1df1c19228e4518de71699228e56a81990f06228c70a8c6f070e0e2c60d97431725228e4518ad5070e306a451c8a313df2e4c1c58ad4914738546378c3f06164bfc66296c9169a5ba40b6871913de582465e8739114538561bc8ad49c1f1ce46844e0b8e6a1e948c04e018b3a48ca6fec1bb2dd137d63cf93b69bbf1ce438b84c50e0529d653a94ad1bbd37c60ef84ea94fb37c46c792d514f937c653a879f1bbf0dec5424d8f9b1e520256cc30d15b1376616782e49baf0c8c6e9c4ef14f5369e38084ef22a50b961728da69ba3065cb774dc991be4ec26d3c3411b4d2d661378b589b8b053c07b88c109c255aa6e1c48f09161a949144db5992e5984972439995860e645584dad8cee23ea6d5d86d005d369e5e0839917a5366e2f291529b2b425c84484e31df92b661038330958b53548a94aa3958a2a8c3dd8ad89b270f247eb4d919a360f324cfd11d133e4f2a303c43d0c0d363e1bd8a749b1b1cd48a14d8bae16009a6c4d2cd059a34aa6c2c10524d64c3c9274d8181ca4ba2001c0031dcd35fe0018e149af7000c79f4d7980063f6a293c0030a4d142e001850a8157000c0554c31800630c20adc00302b5018e00180629ae3000c7b9475580061d5263dc00318f52c4e0018b129657000c5954d6f8006614a6b1c0031cc9356e0018dfc9aaf000c72f4d538006377a6a8c00323f9352e0018ece94f7000c53d4d458006) (ReplayFast.packedGroup 6 0xdec48196e9269a3174743405b9d0e016c72d8e5700ca014c75090f528a1016e03280531d4206547438ec30b06514201cc06700d2014c1ad8ea0800f38440298ea100ce01a492280531d42013c747801d0072396c98083271d1626fc408880910fe2144743804f1d1e014c750801d26020c9c745823b00a23ad472b805d09ae0134735806528a2001c0a78ebf0b9e13ec412400780a63a8403294510b5a00c40288eb5009a39ac00387c11b9a32840508ebe8073014c75080511d6a0134735806500b604543f087ed1d0e44e40cc80391181016e0298ea100a23ad40268e6b00ca064c7618e8728a23b142e4848b0b8a146c3c7853313b1014e0278e8f009a39ac65e805300b6017c72d81350fea20d4061405f80be014c027804d197a39ac0a680850fea04dc0cc8d4d1d0d02161128e5700ca017c033806b00d263049bb827d00b6013c747801f101e4fb474593eb00db0f5c000405f80a6013c0268cbd1d1e08fc73580511d6a019c03280071c2200c472b84d700ba3a1c02f8dcd00a6013c0268cbd1cd60534033806503ca076c65085ad03323afca8a813680bf053490287f32bb204da02ec42708563abc27d8ebe80b7016c18d8e5a80b70c5c1124053809a39ac0288eb50073146c76240019f76014c7dd800120c5003609c8a748003003479d8089033200e482f816700ba3e0407d80011d2e012c0708013038222a4040905b20964154222851b209e56d4423885d110a1fdc04581311182017c830400180ba3e0401c905f02ce003479d80890002016c288851b20aa014421f88a92906356406880ef1bce416c2d8859520c20a7c27b846c80b702b402e803920be066402d8449088a10fc14c405b801a3cec02e8f8101f600e482f81670112066402d8081290632840688e4120b611dca0293f70fb241843f881331182053402fceef20862844a2b405b80ba003479d8f8101f60664000805100ca415423d805b0fe602cca28904280b71f6c42b95bd2b1e102c02d8e4080bb00e482f800100ba416c02f8eef2b5e41842d88de680bf06e474b805d20b611dc3bd81bb209600e482f8167001a3cec04481990002052c07b853920aa014421f88a929063904ade87d90fca1fc409981310a22410c664831309ae575202ec1bb209606e474b803920be059c0068f3b011203bc22489370102408416782a9048900e60068f3b0332000428a806d1f0206e40dd8e9700ba057c0b28eef118200e43f787f320b61f343ed805f1c8216bc22b84530589017e777904b1e7602240cc808501a626d408e82a12042027477b813880bb0004a138cf100da3e040068f3b0a2a053c022808900ba017c0f295852ce208840688e4109ae416c018813c80db003479d85150332036482d800d1e7603ec03687ef0fc605b429e80010442021c77793fd289e4184227981c81b314542d98d5c80bf017c0dd800d1e7614540a781990002017406c8943026e1fdc43f822112da151a06cc05d00022264806824704764194810804f1056416c2d98de680bb06ec82581b91d2e003479d85150a7a022477780f70072416c077805d010224dc4b09021059e0aa44b940b3801a3cec0a681990266146c831408b833257ac82a847320c502260448fba80b7016c82d4089800227ca043cf811dde0624236845720c1017677784250892110c21e905f209e607482a815307ba11ec289840510aa1f8c08b8119062e04e202bc7390eca439c292400d8002056402981e5001a3bbc0db8f8101f2418c07380ef08da022482d400582b20012029c00103bd00360069043037e22aa006c00d2a8e014c191897c801b03f46f2400180023cec006814900ae417c0a98eef01fa050c2c1808702e5015e7dd80871f02003402e80011e7616b42e7905b20c6022c0cc81bd00ae3a5a045c583010e05cc00681490002051479d4087801a05240008f3b010e3eea006c00d1f75011e026814300522502006c58300023cec023800d036e05ca006c00d20be000479d808b286a3e02045c0470b065eaa023c00d20be418c2e7905b00023cec2c1906117223e040238eef031203e40458089833206f474b877b011211dc0fe80b2808f0004a6a8f3a801b000479d800d1dde5354023858300023cec0068eef130e05ca006c53d0b061764006858320c214f40008f3b009a16b4492906508720364288956f1f0204140db930e81b3160c83080011e762e447c0818927fa03e43f087f9296e06640de816f01123a5a006c58320c200349fe8f81008e00040088f3a808f160cbee400d8a7a160c2ec9043022239042c1906109c216b43f5887f2c9241943f380011e760564073800d01b2112c5c08d3f04724084023956700b7114c827400d80023cec2c1906109c216b43f5887f1106016c2a1851117223e040c48583001a4182088c58320c213843f588830b0641840c9800c81b314f4594408b80024f5479d4087836e49aa02bc4771f55004608281b726c500067dd80570b8a417c2d680011f0203ec83185150022416c21a819f07f1015e00885d501b23bbc0af906100023e0407d801120b616b4831819f010e3904073811120aa22a40b880570a22022c7c08e970ef60a7c0c6c9d103b5022e454808b2b0e57f434184fb031905c6073905b08de11dc74b808b1326561ca9481c104d23cdc8b495fc80af067c07d95eb110a)))) (q (q (ReplayFast.packedGroup 6 0xe2c42d8b6912ba28345a082c488171014a519625009633c402681cd2d6e38d41a983bd13c9101620584052946007400d804b009a10640c186991279106620285ad000e183c146440ba9460144025840a880b528c028804b080a102e24889e700ca001c03381db0b5a0144025804d13a214cc65085d10f1d1016a51804b080a24f4be889e70816528c2d385a31476164c506440b896e2562202c17d2946012c02683f9039a24f21fcc04b009a1a621fbc68908c50fa633397f087bb24f42ba892e875b014402690d32bca42e2156c697055a0f5c1a4435384d20bbc35092a4858b0b144f34339815e01440258c90866f268c4b783ad13810b764d48973043e28120f1ca3500a2078c49a8b551262165420190ab092e1e9449c42d98806289a0f1c59d03c50b5e4af90aa858b100c51542ab941214fc4fb42418482414a154c269052e0a74160850a800f001ca56891a800f0aa448b82c5000e247c15588eb07566174471880300ca019c0ed877300a2012c026829b0f62595448589010096013434e890c858b0aac4758007123e167c2d285a7121e242c48289611b9e170486f42ab858a0e2447e837b05ae240a154c007123e0aa44878051009e012c0268cf1055623ac2cf829b1e523e947f3885b16d2244c4858a070a2e1d6437842ab855233c4025804d058a0732154c2a905560e2447e817d05af5ba41c688ee858b0dec0be8902855701440258491120a001c48f801d0036013447585a7053e1a640c1890107723f4c50983672cf90a7e033806503b5001e0039625122d001e003806700ca079414f8a7505c20aa403280690d62019c0f2829f0602012c02682ab078236fa155c06700ca0794025804d1c0638fc475429f809e012c35582d9003a006c025804d053e060c34c88ea800f001c154c37b1205001e4f089050f4e1cd4025847d003223ac0578006853f012c0268db285331a2cbeb42618e62347a04ad0e9030205fc34f86710cc6346c04a8277082636ac0fd8de08163133439c80b0848f042c61a8182848b26646d7403f807e285a120ce9508ea416211dc2fb17fa000211bc6cf0cc508d616e8a6a83ef0b8453a41c99de63eca0c9c38b14e905d6358816f8dca03020a4c1391559050e1468a7c81831aa40e4800b24421aa44f08dc7172e0f0c060873b13fa050c64a8377174a62241ba820f031205d46174143a5ba27846e383c301823274005922106f630dc63e8c75190a322439985850a7e619446888d524561ee48bf819322050306005922101824ee464a40c193c2371c1e1839725ba002c910837b0eda30dc5e78c7d111a31d46428cdd0b0a14fc261821f0e120d4c6078735241e03043ae8cc9173a08d4180902507ae4072060c719043e40ec0b78237046a0c14014899c801703041bd80c10d5207dc00a8149048216b40418dc7072e1e4438a800b0d1a099c170837902860c240df8afd15d25b347bc8733043a0d44b4a41bf85c205ccba685dc828708ec060400b8482020c2d68dc70f220f0c5cb814903ee03043548245027206fc7e5800b26c208d48d0906f312e62240a14245848216b46e383c314e909064f08de6829303040a4823b86f22aba0a4d2dd0d52609c1cb87352a8607dc060877124420c241bc822315ba2a1457485e10cce1c340b884c304ce0b84399814915f9089638c8b670e05083e341826b0cc507f60128b67169238e20fbc6a90393025c8fc41bf86ee2de20dec419236d05d6c2a8b4902e90626341866282df43e4ba683368287330438a9361169208441fa802f16ce040419a40c18e6a050c2d68dc707860e5c91086a9018204e438c8189111a28d44fe81bd05c20e3c0df884307b227941a8816f1a0e46ec311841502ea1a0c4c441758e3209bc0ba8b58837f0b849bc8b8f1f961a0c64586630cce3e8a0ded221037906260a180c1027216b46e383c3072e48840c481bd871e2f420c9c401092a57120c4c38f187205c464581730c4a18644f241738e620b84452860d230e193c7ee40c1a44203045604171acea5ae44a7416f8e6a4ecc00a876682932df437640c1a4420ce439a8171018201644cb40c182e2050c0a486690e6a16b46e383c3072e488453a80c1156a339446988d7111621140b740c18e32483c39a87590eba26840b980c10056008c0bac1011b0d05ce3848c710c320e345c540c1a41e1d649d9888d13421d74170868d0cd21cd41e183970d525eec7c888d30c4e45d44459761092a0fdc24780ad039203041558a8316ce299c105833082e3050c33487350b5a371c1e18397244200540a98ab519ca234c46b888b108a29d40b7c71905c2587c31288930ecd054e02c8906829348842b991f10b5a2c920a1d22113c22ae4907809713a104f613b81f6826f124c02582b0826b206409841338b3e2362098c11d08b22b0208ec45907120dec54541198b3e485a08bce2b21821d8208ac6f109be3f7a088c12f0c85042621e896a81f3222cbb08a7481ef0eac61d40d99d8e5ce2061c0e10b2102ce17d800081431c4cbbd8d2921d20d944f7409d818a0ef4316982902e9022e9b193d501131cf4084408798de14ac98440858a9a005202ed4ad00b9017e1df982680bb2d7c1c78a4c80b7379c52640538bfa0c9463d84f11a2100e695c8000800f019c035806900ca001cc6080531d4200e49d4805b1236) (q (ReplayFast.packedGroup 6 0x12c028801d0916283c035842916d2012c028801d09162764678895880d7001c00d8b69066d013601f804b00a20074245801b009a24ac4f4806b0f5a006c0258051003a122c495806b16d210a408a8b6905ad04560258051003a122c02787590e8618846788b5d13bd01ae01f804b00a200742458b690036007c21483ad258e20f2026c01d00a2012c026878e803f001c09c803f27522da400f85ad051a163c4cf404d807e1eb4162806b146e006c2058339009901ae01f8b69003a006c028804b0b420454035840b031a3af486d883c831b2da416292dd055504562d0803f0f5a013600e801b00a2013c026840b092e078c855875d0eb21d0c201833f0c4226ca035c7ad007f012c028801d09162da400d800700ce0194034806b031a0774205829f13a224c4495893d127e04548d5803f11ba1ecc2c097bb0e1224ba14fc29f05b10cde37e893085b3001c5b4801b03ba102c0258051003a122c37e892a853f006c0ee840b003a0144025829f127a04542c1803e853f001c5b48c6d03bb063414f81dd0b5a012c028801d09162da416c89d9092e33c470442d98096014400e848b000e2da451a81390e32005416c85951346277c910836d0e6a270419b81bf12dd0b665b480150b5a0b5e0258051003a122c678842a83c70074028804b009a125c16b864283bb06345b4829f002a16b40258051003a122c00d806700ca077449581e31da10a7e0c68b690036001c033806500d201ac14f8139124e24c449e893f0e16045438d429f8672012c028801d09160b6414f89a2867316b40258051003a122c5b4801b0852283c2ca89e885b306340258051003a122c5b48007053e27644f489e70e6615e43b58707072a0e0c4ee894d3122270214fc2c50b5a0074028804b0f621e3a0c6c04b00a200742458b69058a28244f1878f031a16b42ca87b10043012c028801d09160b144f1804d0c86006c49c8b69009e28d40108a27136e40d41a3821f250a0f0c4ba418d858a001c00d893916d2274208ac01b000e15ec96e892e803b1254162806500d6007408a84bf031a2e5c00381390e3205f496e8b69294e0b14003829f139a0e0c519429f800e006c205829f14760e0c4ea429f800e0a7c4fd838313890a7e00385771aaa271c1c18a0c831b0b1408a806500d612fc24a801b00ce0144025804d00d224e402e989b127e4b7419c94ad07ba24bc2998d551261045608a801b000e52b41c7893c822b00742d6800702fa49bc146401d800e019c0328051009a007408a85ad0b9e14cc0c6411599e2007608a8067003a43840924115800e21dc22b84ca80430b1450482d913c5006e0cc806500a2006c08a8db5004204546e7819900ce01940ee92dd1cae0a7c22b84248043006c0328051033204546da811500a201340108533172e0e4c2d28599143d0e4e500859f141d0456028804d004214cc0cc82c500ce0194035811503ba12fc20c8393084e28042028ed0884f168c2cc89da8833019403582c5022a12fc033819903ba014402680210a6610aa14fce5700a20134010853300963a0437896f109c2106208ac19925821bcc2c192dd00a20134010853300ca2f8c08a829f07261e9c67091390bb10a7e0038e5700a201340108533053e109c7818ecd1e123c2c28b857b1419109e14f80210332019c03281db2df50a7e028804d004214cc4f689d713ea100c4d38f54822b066496086f925ba160c028804d004214cc027804b146a18841c986311a220a7c3788115083327b47f385171e510456010804b009a0454740402183320194028801b25ba0ce46da80208673019c0358b690ac9008619c926f00420e4e0cc84188043066496e858300d6019c5f18007003a006c9a1818300ca008403484272bfa0ffc33d8469318210c4c4889e707262612218c067033201940ed8958884f14f4025804d0b9e4d9414d4339a5ba0b14028804b146a626c5aa8015107a289c59c86ab058a005450489750672278a20cc72513d2168c50742c580ca0b140038067083216b4937818c883333c4162435389fa454a162c2c5000e2d3c1a985730af215ec8f8803b11450d4e0288353127610641a985ad084e001c4e8892b1262014442d893508063f9a20cc3530b5a1064003843113a21c92218ce2706a7109c96e8352885701440268fe71e523fe44ac926286a710641a982c500a201345b4883d08523fe41bd8fe71e52145c4e3817d126110a63bc840a884f1064162804b009a3a045a78583084e10a422b92dd12b2276c4eb898b16d22762214c01d00ce10942c38124884f167c2d389da884b34f40034419ac4a2d3c4f48007058a106450f8579084a437c50785951ff9109650f858713fe2da4507883d0b2a14fc7fc441986a65894033806500a2013c00e801b009601a40358b4f0cea12dc4f48419030624fc9378583141e11a468c98c112f623fc057869b145e100c4678e8c883316b400383f9a4de27421a9d62500ce0194034806b08320d4c1fc893e86a71064025804d0d320b144948353000e15ec870892e86a70b140038425058a001c13e835312461e1c46e87b307264d44499892719b62482212c39512411066025804d0399102e6f3805c880b0664028804b313601340f189a329762762162d625000e102c026840519e2012ca51893d0d32007400d81831436014451d859f1fce) (ReplayFast.packedGroup 6 0x125c55b8ae3158e19e468d446f8d4e2bac23788e11116012c2cf85ad0d12077c27585892742298a2c4c6a723660b8c3128fb70aff0aecb65446f8096167c344878485ff129c34f867505fe48621b1c2ef04d25e7a1a0cb4d26124e1ca214227ae0641f2034c36300d1050e24b87290b36324a04bc79f190d00f607391388017002c5e98097007a2f1c2bf8bcf02861534a518bd1044e232c8728a75068204e48df837f1119089e0a1857f179e089ca488bca844f00f45e3946f26a1050e2bf8bcf044e2f245e2858917a211bc465814288df002c5e9846f0e3215fc5e7803d178e1ce404b90e521d234245da817b05ae0d043968d4930d2465a2c4c57f29462f3a2bfc589178a002c5e9803d178e15fc5da8a75115e5e9c5e84589807a2f1c86f85891c3d15fe005834117a511be0068096807b089c5e48a75007a15cc2bb91f1178900f60058bd3044e2f2401e8bcf306e238c3dc85a917a2165c2dc853f21b62f1201ec227179216a45e8800b17a6165c3ee803d0ae6223490b88e30f7216e429f8589178902ce35882e30165089e113926f178d089e04b85ad0a220a3453a4143871261945d5838d08de2f2a04bce1f1622002c5e98227178e16941e5857f02862c440058bd30796025a237ccdb16e5089e00583cb17a62c442668a75071e2f44967809682871eb484f40979be22f22005c46f2c4a2f3c04b982f00162f0c11392dd1789025e04b814308dd089eb128bcf012e089c5e3446f9622025c5e385af0e6a58945e783c52afe45845e18bc90b46125c84992311fa5089ec17880d17a104c63d38226812f1cd40988bc32afe4b2404b83c4826353145e7846f026216c45e487a7187e24ecba790e9267201c40e28769092661ea2d8c13125ba2f14a628bcf0e6a125c53a8577305e2f44c2788d50f72380458897d32f1904c696e8bc5298a2f3c8b082e91fc22f244468bd1092e19a4c27838d11a62dcc4458c292fe218945e58619026116be1cb8fe11c3d16a61c78a748b27060416241dd814e07722c7cf71030e3b5a2bfc6291b7115f65168cca8ab709bc33145579f823efc2d98fc28103118c04043a7874e2df22a5c30b0a931c6470745439cfe16cc74145139daa11b481e43818cbe196c07288da814350ec6f3404b8702294ca568a55001e232c87280a10096295a1c0c0a114ae0e0453a94ad14aa003c46590e50a250e062a18a3d295a29541c08d191489150ea568a55001e232c87280a114ae290c3c396a114ea2e5452945418d2e618a289c7871485142e35396ca88d7171c2e585c30c75012eb508a42801f028452b87730a160174289800f149e0e347428041147a1a0c136804b148e2cfc68d8f9914a629d43828a5080970c2cb748a4f0cda1c1c2b980a114ae012c524899503f2081c93791df02fe292c16a802f0e5646ac2d086f911c2237c44e922b0bea0f9c26f83e5080245fa025c30b0e32293c02581f9041a11ac6ef8a4a88d71a0c0508a572356238444e85f507ce11ac05484c70a0a155c2ad803e809709b438c9883295644848b880e904ba012c2ab9318801f003c1c68a3c801f003cc488e4e8a271dcc289450b8ee6142c289c38d26a228f45278e4f31220102285c5750a251376680853687631ce426e83b0848f43840c08bd7048d12de5d38a74814302842858a55071a3a140208a3d269a1e4c25b4539a222241a25bca5500820e3425b451785c2000226ec4c50e2e4a643df897681434b7405042278b02089c2ec84dd1e190286b128a5314920284041805c8a171cd428587a114a5142e3d1850a8a274b74524450bb05e017225bc8ff147902863c185070d621e8c52a8a43267229446c690111b1e0e24170817114820004527989105f502563cf80a0800f001c04a4247800e091a112c007044907f600381fc896b001c661409d800e027224ec00716b1124e0038d8a804f001c0134061800e0182248c00711d111f600387b688db001c4154463800e32ca22fc00713d511460038978888b001c6bb4443800e38920fac00703e910f60038c1e8873001c5a44431800e1502215c00709690bc600382f085eb001c17a42ed800e0bb2214c0071b0d109e0038c468563001c15843f3800e0fca212c0071ad502de00380b68833001c65640f5800e03d220bc00713a51016003948287bb001c4e442d5800e0b521e1c00718050eb60038940872b001c6004393800e22021bfc007082d0d1e0038be6867f001c5ee4339800e2f6a19bc00717b10bf6003860085bf001c5d442dd800e2e8a16cc00717110b5e0038b66858b001c5a542ab800e2d0a14fc0072b09078e0038b1483c3001c4e541dd800e2b320c6c007159504560038ac88103001c543406b800e29a2034c00714b1019e0038a3e80cb001c51c4051800e28c2027c0071161013600381e08097001c8ad402f800e00ba01fc007010100860108dfb1fb100865128f20803f1c64694401da4421e7c35880c1071e0de4634401b9f6e365c7d84007807e01343cf804d007e012c028801d0916006c003801f125604e462093a913820dfc4a6401f809a2da400e801b058a019c03280210816007c49c8015264500860268b69009e1654010801503c5013e0268a35007e2da400e801b058a001c032804f00d224c450481391ec6125c9d482fd12e60b744a882df2035013600d8b69009a))) (q (ReplayFast.packedGroup 6 0x66c02d89931a86312c8ee81592bc24d8a0cfc1df0339066e9c3819d0b2203840cd82b30346067c73142b39cde06a478a4097812e0ee41da8bf6812f2ee41dd8c52812b0eac1d18c5280170254266873d00b60acc6f38095012e571c3cc800a812b379c04a4097899a1cf402d8097056726bc14bc387071e309a115d3c71bed025e6f3800b0542133439e80970a6a14ec2a983c50c3d025e6f390e903be002c15092fd00ba016c9c38ff7078a0692005cde70456002c14b873d25b64e7c04b400b8456002c8f38bf3071a2e32005c22b099a1cf400589af07122eba14bc09517e908ae1bc805b8456016c104d4ad14c9016e23c820908f25dd414b8af500b62bc43448aa70e5a0e5c8cb88e11116227423c866931222bb438382b305da538c35b85c10be50bb635388fe8567379c1e64297954e016c5788479052e0efc53a838915266244576817115de1a8c47f429788f208269a6977480b708ac02d8d1914e9016e23c977500b658941048ab906160a840cc94ad29262992115cab904130dec23c41e385da09a43418b27052e02a4106803e837b169c2d18aea81670acc09785a308061f3a04ec07314c1022e38c90e9036e022a04dd6a1013a1a240de80b301360e7c8f096a11542166c9378aa6816706f4b5080b2837b5a8434487830ade1cac8cb8397073e06f42f540b38dc6194434485e8813b1a2404e804b07564cec3c68aa515421a2402583ab0ca217a204ec68902fa3ed48748e7a80e70e3404e80b300e622cc872833680e702740598ae90456012c207809d01662ba403986250cd60b8c10483f5053229d473d8aa522ea2b1c1d485032e5e087433040b38456099402d866b05c61cac2cb83f7092e125402580b314ea0e9c1de91eb02fa078cbd28ace874f08ac02591eb06ee2aca059c27d0d621e0c15080b3055f52b43d842658456012c13e8265055e02cc2359486855f099411585e284cb0ddc5f18ac08457027434483ab0456210487286d6845702741158265071a2ba2132c38d07561a243c6826506ee0e1447188030b4a08ac0cc878315362b0402c924702da2432132c2af045708ac3e2826485030f242d2909e84cb1dcc0cc858908f108ae0cc82e304fa1ac43c1822b14ea0bec05987ad079a148a115c377070a08ac02c87730756066404e80730c4a0b8c13e86890f060994a7693db0bd205b4471880317c611e42cf846f121a2aac3138aa884cb1a9cb65915511260cc2115c3ab013a01cc312868915222a5439585a50f1a189c46f8a97105248ac39b822b14ea1a9c9998a892d961004097821d0a421bac1a7422b87561a2404e8a910f1a238433582e304ca18041d386a5151902763c186b105c601cc312809d00960eac1158627237e2394422838d295a2bdc38a889307c108ae11580730c4a52b4306409d845601cc312809d27660ddc55983850a962a3204ec09d06ee22341c2854b152d027604e88e111160ddc3449195092a45d41158281099229d48f590eb15650a061bb8280813b08acb50860f14ea17e41cf8aa1013a2a7a2fcc22b00e618948df85f90c8218361c6860c8bf346fc34491e10c1e29d4b50822b0a2217e4553460f8d1201cc312822b07525a842f493b31541183656793b315f9180699d9173173108ae115804b2676238444582e30cd60a6413e94ad24de29921f0c73929710abe1c68aae845743ac115838d2f4e2aba115c0730c4a19ac171827d0d125274470888b05320ddc55c864113c901ce33582e309b20ddc45990e52d4201cc99d804b04560a068758a9e845746ac55240738cd60b8c26c88b321ca5a841bb8073072e0eac02581bd8dce2a7a039c2af0cd60b8c26c88b321ca5a84358875330ba46fc395838d0bf211e45528551155e2aac55081bd0f5a0f8411588b900e60a022fcc59f066e012c55088b9155511e6a568af2855f19ac17184d90c0222cc8728a7507522e6c464821d103a1a2413282af27561dbc37487bd08f25a842fc85e88c0322cc8728a7517361cac19b45f9a3762a822f1cfaf0095019e2c180668b532b7c72a456f8b5215ba2eec4d5005d082610483f48b8f077c69245c38d5223fa2dcc58301e2177a291cad5009513ae275934d072e148c47086648b5f477c16a452391162274275989115c6199c9a686890b5e0ef42c48ae10a462ba42dc86b72d0e170616d85bb83f2620a2dcd89115c65ba438c86250c4e2b9435387372d0218744d78a2d07c616c60c0802e8b5f13acb74934d0f062f322b7cae906f62ada275cab709d60dec57444eb956e0ddcb348a6288ff0e24574838514c61a0467e43f591c20cdeb508aa484130cdc44592250b122b9410488bb08020fd453185af2fee2b1a1fad22515ca230c10e888b10be16243448ba7158e125c2cd97f30c92193433382db08fe2b8c05682cf077a2adc1ba97ad152108265528ae50e52178c2c4876f0c4a189c57192f123225a8446e92d707ea2b4c2758a630c32082454898330982162c19c856e8b5f1a2424b9194866f19fc34486a70b16198c19b826304e605b455b8837154913ae1bb8385156e5b24548446f88de13aa2d4cab706ee298c1ba966915211626a56804b0b3e1e0c2d686b10f624762275caeb0d12012c2cf887111c61ee4470888b15ca13ac53186810b1215cca4545898b3e16ec24b8ba7158d13ae8ca83772936) (q (ReplayFast.packedGroup 6 0x10e2b6804304ca046c1c84043808609962b6818102fe048ea659685005d010e2b69487008611d476581232c8e38840c8804b06de2cf47404123808611d42b694871e4e41f40b2836f076638841488d57056e048c3648f68824703a40918300808715b421d8265054a3ce4733856d030205fca43804b06de3da4793960503be315c7b296851c421d742e9974f06261e9c3ad81bd1b323d747ab849f00863cd2152c4751d9613c479c856d06ce399c79383431c420a54a588e4b03225e6c15244f18ada06040bf923505a911d6132856c887715b41d98e2106863c9a1d9c1911d9609961328f26872315b479c83d71e4e2ef47a0436f9e823b2c4d8831b000d0a9653a943d054a3cd21a1cf3918ba0f5c7a04265a3e259c20cfc19f1e79091648e858c825315646fa4119864613c2060c38d160a099458040198c4e1d4a003c019153a04640038a9b0e261f7454c80732d26296a003c119000e15b40be811c800f04643b981291532001c02d80c123e22a3a003c00721be43d4252853712aa10ecafb89932c2104a601d8019153a4b74122411980322a742c58a9b023200ec2c382448233160c2c58a9900b61434060ca9b0cd2001c00c8a9d19ca208c4658a9121ca19442818a970232012a003c007295a2a6a003c0c102522a4493780070b0e437a094c0c102521c243838a8f29222a52094c019153a2a34094805b2356238c3dc88df245623848ba85a10e56030434a876f06de193c325866f14b62e5453a92dd151e440c2618c59239a22fc23a8a890686480a1b7c019153a2a34094805b235623743d98ce506dd04a601d80c1951a0304094811c86670f9cc3a41438986147429e84e109be3c1415c8f00825349bc5488583298e15b40b68019153a012c54486951009030654c8a8d00322a7402d859b0182050c54a83910e0e2a5c39b824702522a3a123d47f048e241a0a1c143151e131c2c390e125e62a04390414380322a742cd8709025315d44a2876a81832a3454c805b092e006454e859b0cd21dcc545897101822a541998a752e462a5c90b814302522372199c66900322a742a083b311ba0504094c7b30c4a339429140c195162a3400c8a9d0b3619a41c88a972e4629d42a088dd0f66339454790e102da218a00cc36f00321e0c283805b02522a443d2879f15322a6c4068575309e2a3446a80c10f72446c02540198a6a589454c8129003200542a392c10bb21754b6183328a8f589454c920f0a6a1dfc54d8735151a006409480151522016c0ef85b5101a37bc2d48a8e8a6b589454c81291522006400a858300b6077c7fd853f0a1b161c54740198032483c546401982522a44286805b1ec64ce45448a75152e1eec00c8a8a8a1b14345444523a5ae2a3a286cf6314ea04a454885950e66143454b8403115a229c4398c5906dd143691783c115160dec9658a9a86df4b745474129a4de016cb1297a715360dbc5468523009616742d681df1532125c09492dd261a437c7708a8f089e15cc384850d1fbd148e9108a8b06f65e9c54d436faf4e2a6c08e85c31231091602d8a8f000e262c5484007a9462a6c547805b0e72531454e836f151a140c911804b152e167c90b88dd0f6643a426698652586091429a8a95000e0fca1b7ca9b00b62a742cd857506f62a2c8758d19009629d41d593bb071a02bc4018a5b03620f34136816d06dd140e54d87090a06194454b85230aa215542a9805b0aea470c3e4866f15323ccc52d452395122a6c28187390e12437c26685730a6a4d4cc308a988a070e9454445018076016a264c73518d500e617d8038866703bc19980f4890f36341e4423585f600040fbca7503ee08d2052c0a5087111e60dc81de88df1b3c15b4453819a1a7c46d444d89a60f9204bc05d012e00c2223c6f51e210e060b2838083e71bd40f9432d8ee23daa0fec02d03f905ce1d08172829b0534196440f8f0617aa128c6f304a104763b9811c87f3111c2fb43f7849e258a1fac1390b99018e276806287e7070c97341278e9e049a1dac2890c7a3caa1d3c55d0abe00fa1c0c16730750ceeaa3929929a90cde19d88b4863321bc63141879f0e061c77f42bd9c92064477f413f8e32263c66c4089827e02240a242ab890e34ac1c08b0a84a31be42628a1c847b1be44c741ff831638820a8c5ad07f1048e12b8f2f04fa094479a825d1e820c6412f8f6700f601dc0918ecb1b8205440ff8f5704ba3d0412b8f2f0632097c03d807708a6180c2f78a950272076c79341ff886e26f406b8e671e4e06e4aaa4123811a3cd479780ff16b6048c26b833120de07fc16b83f307be3d3a0aac44d0555010e11e82a52846010c3ec87d7188a055440587cd1e820af4c0d892d1e2d0bb618981da857b0c5c19389bf1e5d034e276856a813f034c2d98477013d0ae697691a121ce50dca698fd084730c9c99341e7889612a401f41a38d62507a0cdc58300b500c602e938703be00c406dcfd31e4238b40d489931cf100c60ef9387033603fc02e80311e4201140d195af1fa6079c7e781a9029e145473c8547012221f40c185670472577440b80d101b6380c98992e91f9a0ae4159c455174108e611c82b31f7a14046b388990eaa1c0ca6595d31f150ace124823f2996380c15e8f9e8347016c0ef80992fb5067e83581a91d31066e02e819f0336077c0d0419b80ba) (ReplayFast.packedGroup 6 0x3ab406b90948c83227c97e819c8c67068466581a4811f3b5404798728bbf4b349e985de8c6352b452e8b868c5b1a640d08791162518aea56862b19de1664671462ba95a167c2d28cd68c5352b44f24621a95a04e40038819014500e6a5687b10071187e583801a8c3b01d403c839705ca1a8417880ba8c271a94aed42ab85563622307d3c715bd183631b8d4087df095c1f74609956a223454f87111edd0626354818885630ac4265452d86ae14b468686628c0b4aa4323820d2c79180e1868d5a8c03077c6c945f995f62d82138c5cd0cc634ec13a8271009917de6c883c88bdf1bec3a591528bd729ec8a9447b8e72104a1cec15d1a610cb6261870d065903de3c08609073a03da239d28508e63a9423d908c8bd3166487e45e38612087c349918480331ca400c45d9871601ca04ec09d15b50906937856e80df01bc12045cd8052008c516804c80df381c03745c1ae022dfcb7345b5805e160c34180a72e1115e693782148aef1aac9cc80168a670e2456e4509a00a06ac79644fd80ba15dc2bc8b50897b391c72185b31c8912be77d8ef90b663bf2209d43308261334874845382f6089220bc60514e905260a48b3287cb3eb47db81ad1ce90e9e0fb8e028743384c025835385f607dcb73431d8272016a179c4ed0ae10bb61918dd32dd90b663a182d38eba0d4a162d2dd14c10ac643b84570a110a1e1868e3884ff3a7c72c831d1d1109e600e8c6684a7472c7c242219af62b1210ac015184907f6554838f295a31520c6cee10b663b72094c6c10d96198a019c14b0065028600980a1025219d436f41298026028476a9165025216a4509412980260c2c370875f0741028600981fd042a04a4110818d0db245940508a131bce16a4ad7943a8143085400993b502520c2c27a8dad01420e9c7688a648143004c0c686d922ca0854110871905e602843b08735179902861798013031a1b648b28215044207f4094830b09fa56bc39a80a10799063610a81fd0242004c18583dd0c7a0bcc0c691652c4a0f342d4874709f90636185818d050e1d54198422180260c2c1b881150cbe1b643aa8ce9050e0cc210ac1fd0616004c10a83710cbe1b6467482870c560cc210ac1fd061613d45ad807513563ddc36282d922c907f6805830b225e004c0fe821506e107f6185912f002607f48b282158cbe33a414342058e961c0a0fec17d026f34641e6411f8002401c7cd827f1fc5044e2ec843081fb0394605845280ff024448885328027004c38c807f00fa01d41ac811301fa1244368917a82271e9467040fd80fe0d644d8830b0662004c07e811313561b1c47f411380fe0d6418583310d861b546a5839081fb01ec07e86c30c7a08540f68b9e81fb057c03d89ab00761b342188d53089e09dc9c9407f80260c2c38c842b00fe01dc27a835703fa191409b89b10ed245ec01d8be5056a1e9407e82791b3e10841108431089e0f9416240fd8c8a004c1ab8d530ed1004e185871901fa044c8a9912f02d2018412c80130e961d7c3ae8703207a17fc8b28a1305a65f041e641138616058c08f8112826f094c1278330823f13d420b4113823e0c2c3a583310e8617fc39c87470e6a044c0b180fd089240f41b880ff14260f3416980911b02244400984af040a15946818136823f0c2c27e411386164d348b2968f09fa1d2c3a3874306620bb481e40fdad5205f407e8ca12d92112418596e906e23e2432f8279097a058c27e8947023e13ec42782b10226073225ed153225e018412c82150eba56ea07ec30b089212f42da84af0b9e5b2427e80fd0b8113d612e8a0a81fb09e41b3963509ea03f40e645c18616473a2dac43922a516a66128ed11bcd0e86370874706a50bb6078949885c70b8c1cc40b78c3202dc9b042e385da0e5cb47883105da29cc1cb83a107322ac49a68273074629bc1b9804b037216a416d82e31c322c0a2d4cab10746012c176839707324d3453983a104e60dccb0281b902ca0d5c16f803b191e00048c6846b16e90bb6176839987320e9437143a194ea20c41d08ab085db059446282ec806701140198b44863f3bfc18f90148b230b3c1518a748b1715ec45142ff8ce61a7c59f978518c2129c58c82ff041e37e4596458989de1efa2b5c7cb0095157e02583f5135e01021fdc9af09260892086d26f02190d1e46888df265d04362c1867b26864b04a468955094a11a4b42808d021a0fec4c483472bee09c4aaa455d90d621b487288d1265d151e3588dee8a831c643b38737046514de2e58e2288ef4f8ca9982bf0cee3122239c47708e63a8a291c1ad0356399a0edc5370272076c07796c32bd20a7c0ef852320fa15042e5876908b21c4c88e94a30eca1cdcb5845418272077c2ea87ad08b324741c884588a6f04e4b6195e9053e077c2ac812b0272077c2e892f918f114d632b8a288a4704e4176451da13606a4754450da996085a281c165198d10ee19f850d09e206ec1c8850309325a140ef85d32d86039c13695b1079a25fcb6b92dd2e4210ea286c4f10a06141e3c988fe8a070e4407384f10376077c0ed81672d86039c07a92c089e309b49ab870124164b040ef443b88764b0224fc46b0f6111d639b91228877478c16285672d090ece6e88e80872309b4593436f86ca0cfa1a1d4cb0fd10a967e78b631fa50a465828ac121622aba132c37b196d))))) (q (q (q (ReplayFast.packedGroup 6 0x3a4a13cc279044616548018f9707d63f7a111c38f06f21bb2078c75b0b1e02ac064874506b20d5c1aa87a50eba1d440f682370b9a029c53d830d0d0614b477a8bf325ba15c40b68329078606142b98619002e0a7414a98271a6a098c180860d0c6e0e5c6f3816f01e229fc21083e7044634f4690827982de0de413c4223860a01642b78a7504460d84551870d12a620e2053c4c709a6159c301849d17e61774b0080a70c1a2c9a11bc359046e266cb428603075a177466891e30ada048c048804b1d025bc4378879909c20dec36b458f86aa07b43ae858f0b5f437c218458f86aa032415780ab03da0d5c1ac87450ea21d742e68b95030a0f0c1e382e50b1e10ac152458f85ca0f1c02d858f02da37b43d143c3861616ba0c2c0c906b2375c09240ab81921d143a8875d0156161c11b40ab81921d1405581ed06b21d744cd86c7093e1bfc0c284550c520f0c1ca87930cc51bfe1aa8208830b127c31489af23ce0f0c1ca856705f61e4c00d8967030a07da363c0ab01921d143d286c7026e114431441859a2a24240c24137826e0f22363c629078726bc2b383c281571d743a280c903da0d542e087a5015615b4b428b830d8e1b345fc86ff044902ae3ae81ed06aa170405587c58976082237fc4cd086117061aa81ed01920d5c1ac87450ea21d7415787c519a2266c2e0862923ce384c17d805b03ee07222e0c2af302a561c2b68a2d2d7e332c25d891523ce01745bb85c107c917762ee82248933009401486fe86ab03241ab835905be1d740f6863a85ab01cc3754237920e0c8c78641ed85aa08dc24c81ed068615b216ac23709321d443a280c906b20d5c7ea89070052009401681ed0f9e0b540ef9139167a572c4c787a701c20f342b68355132a368c10585352e111f3e1e487cd8f4e077a24cc1ed093108de0f68499046e5a142b685930c5108de0f681df0ba644e40738e1683db08dc0f6826b075a032411b81ed0cbe09bc13587cb0eb60d642e5849f28a2459c0778ed28f97609c0dd804c83db08dc06483590eb607b42e5945122ce03bc769849f0f8b488431441ed846e03243a28569098e1c0468281ed075908de11b856d02fa18a411b83ad0e8a03241ac83571faa241c301423781920d5c11b87c48f930a54314423781da0c0411b849e86031e941b683008f8b032422885cb284e0d5c1ac829f164e18a227ed4ad09f90a46a568290893f52b424f455fa95a157a132d4ad04c90306a5680c08ad752b42b54459a95a11621f0d4ad07c10c66a568318852f52b414b47bfa95a20621dbd4ad076d0df6a56837c8ca752b4329468fa95a1a3a3ded4ad0f950fd6a5683f48f6f52b460e4041a95a0102111d4ad04451ec6a56891c8a5f52b42974293a95a0a4a3d6d4ad314d1e8ea568db08f4352b45f5479fa95a2c7a3ccd4ad16491e46a568ed88f1b52b4c464785a95a619a3c0d4ad2f911dfea5696f88efb52b4b53477ba95a599a3bcd4ad25711dcea5692548ee352b462d476ba95a30e23aad4ad18991d1ea568b568e7f52b45f7473ba95a32a2398d4ad168d1c96a568c188e4352b458d4713a95a2cd2388d4ad19d51bb6a568c7e8dd752b453646e9a95a2aba372d4ad15d11b8ea568ac08daf52b456e46c3a95a2bf2352d4ad159d1a76a568b008d1752b46174681a95a2d4233fd4ad18a119eea568ce68cf352b45b84673a95a2c12338d4ad187919bea568c628cd752b46434665a95a335a330d4ad1675196ea568b6a8c9f52b4657464da95a2fd230fd4ad1969179ea568b6c8afb52b45ef4533a95a338a281d4ad193112fea568cde888b52b462f4411a95a33ca1d3d4ad196d0e86a568bfa86df52b465d4367a95a33fa1a9d4ad19290c0ea568cf885eb52b4591428fa95a2de2122d4ad1619085ea568b6483df52b457b41eba95a310a09ed4ad199904d6a569543172a127a091c4cb0afa384a064d4ad026a0cfca568751048a048c24f80c904b21d6c2b38a7b23ce07bc9988df30822117410b41238ea215b43a28a2d23c6048ca43856d262203242818abd06261d443ae88991e1a1d14516824523c61d6c1b78a7b1a12134c01781eb2bea04f414794ad290e15b498983cd0f4e626c25f84bb2eed0a3ea5683bf0f6218ec14796bf1b410a3ea56839113260a3c1fa804a851f52b474086f12de206542708533000d04f618982591be60c0c14782b6819309143a28751062603242b68a2d05ea0d4c1b78c4f027a29ea1a9d1e302450bd6a5680c90ada4504a438245062644e417a82732b620a546d042f5a90e44e42b6931126260bd41b395b107220e8217ad4870ada44e498887450ea228b48f194cb005e134c53d83692b620a5470983a70095032619f94ad048a0c4c235849f2442449455e91e30e8a1d443ae85670ffe4c448a08a7b2afe609c8f38369097e032432b8df32cf656c417a81a506a50bd630f805c827b1c0426a84d323be04f4017427b85ea0bc413d42458bce1e943a287510eb60c4c325864d1da6091419f817d145a0234ad896031ade11141e694cb29b1193618986c904ba35e2122d4ad0bce1d6c76f82448b1b52b42c642378d9208da325d4ad0269179ea5686cd0d8e04d447d8244834306840cc819d21d212b20dec5e7037a2b420d0c1a10332264c0ce938710ee028ea568007103216349eb80a28587504c1618e4a81af) (q (ReplayFast.packedGroup 6 0x1cc01d81bf0f7e1a743398629013623849128719045209340f78ba70d4a616c361873726561c643b2835903c5093630c8cb90c4a1b0c6518ba70d4908a62b0856303c506fe08e807300ce49bc2b786e913c21a94971933914ea1eec3614073823a1e9c33987af0d3a01cc3758067045206fc31286190f7d06fe08e87a70ce61ebc34e80730dd6019c1cf8229037e093453a41bf8e2a0dd40038cb90c321b0c3a08759037e1ba2126c11d0f4e19cc3d7869d00e61bac341826924de5c8c5d0856f0d86328c3524229823a1e9c33987af0d3a01cc375868301362384445889d0d1211ac03381ef0bc2199c87a86d70e1a0934352847114ea08a435a85f104cf125419942298c4e08a2126c1ef0dae1c34333879b07ce264465385f10d8618943094229ae461b0a10cc7a70539075e350826906020d8c3a082f283372fcc3144189816e0aba0a9c3770dd502de08c87a502a602dc53a41538732019c133811d0ce61ba439687870612238446f91751052178c15689650d8504761bd8066823318a4b1280b714ea03e60338d4f0cee0dec13386730dd21a5c396878711c2237c8ba88291c5e178c36140b7972a18a2033c0f900b6019c5618a7100ce2b0c39a80f900b61e9c08e86e3016e2afc00a8df5097212cc23e811880cf019c08e856f03ae1cdc446818902a62acc2018a9f0b4203e402d86e303362afc6398ca319aa237c312824d25c22ad20ebc0f900b6075c01d8abe83af019c0a98ab3023a15bc37191ab11c2222c07c805b0b0608641c48073000e297c02c81d72d0a4bdc8a98603020216d20ebc0590dc619a408e856f01f2016c10c8559307e1d9c0c48625111a5b3c8a9863914ea04840f140678dc603e402d80b703362afc1c48073000e297c1ab835905be1a0c00b97590152019a0cdc0f90a0102de07c805b048203e402d80b70f4e2b0c3d78abf0136238444e86e30712001c02c807314be06244468cb91576066c312875b1fca5a1a0cdc0b701f2016c0c4888d0e6e174410c8220831303e402d87a715861ebc55f809b11c248940398a5f0dc60e2400381531566328cc2d86252e3502de0a98ab301f2016c10c8189016e2b0c8b0873524de589499c81c1022e2afc3c78015014d02de07c805b0312075c0ec86290c4201640cd80b70aa2158406980650872320205bc15315661a5407c805b04322a7ca4e88e1244a222c114932b111a0a0401d80b7157e2aec65283e88503054c55982190eca1da439c86250eee15ba114c153156611f421c84910e6e1da42b78f8f1119066e07c819a8313012c0a98ab32bd25b0c1148ac31432169c0c4422984321cd4971962500a229d428b8abe82a703e402d89e1158604742b7834702a6012c207828083130f2484f415381f2016c4f08ac30dc60d1c31482290312054c0eb86210baa106402c8573157e2a7c1cc93530e0e1c2455d8f7d15690d1e11480f900b61b8c1c4800700b211ac87a80170206454a114c18901f2016c0a9863a831304742b7815301f2016c371876d0ab2158c2c18ab5098615a4b42856d1b861354276809128b2060c01785db23d602f400b8a7500ca36ec1148609000d054e07c84a500b503e607c83471586054c7058abe82a70d1c561873501f205d410c86e30b9a124c1c68a5f093a062207cc34715861b8c39a835f01f21c2c384800702a62ad21afc6e30cd219b455f8393157503e61a38ac306be2acc07c804b0b3a0d1c561873504321b8c2198575309e16dc469853d11165ff411040f995660d1c56186e308122afc334849725ba2ad4406984f0ade234cbb180f888130d1cb128ac2868f4b7437185ad156a1e643848409023a15bc2cb871b098614fc447855d22060d1c55f84e7092a48ac1f38c59080219d4236846714be561c9c697df119657ec559446d8dc62ad438485ad0f3204742b785970e36130c29f855d157e139c5ca83e714ea49d434b8abb09e6201a08ec2190dc6383c02c811c88674b7455a4417a6ce29d21fec46b05350fae38c808687b715dc72543738b06177a1b0cd0b0a190d5625f8b330bce0e841d380b3060502ae05592fd06e50c0635082691e8613e41b142f389f21ff214ec00f098e1512007c673001e04661c48006801f003c3a089af0f19003e2a2846b0ab24dbc38b8505001e04643b3400f8a8a1564558846b0e2e14141f3936f0ce61ebc58187270e721cdc57594d515fe1a1c14e8af90e0e189c0b89101071a29d444b888914de1e34433880111a25ba4b64860b02da003c662890c853b0ff42a24279a88a18a2125c4df1ea102ce10f8693016508de076945484431d9c00b876083db53548a9822102ba5ce20d4c1a91eba3d4c7b241a98352433428d90ae83533d4c9b541859bfa4d32069c0d309ee061407380ef09f61192069c18501a633220c2d5450ab2034eb3885c501a503c6ad782f2819306a473c40ab84e64d3a053c76508da1d82038c3530612111200bc7450ea203243ae81ed06aa02ac2c787a5046e17341ab8359014e0ca42b880f1103601c4c139367002e460cb1e40f183da1d143a880c90eb61d741aa80ab0b1e1e9411b85cd030a056c68e835906ae029c53d830d0ae20ca41e1857325ba1a0c5f98cf70a5a03c422b808d2306332c22e80a9086608946f3816f01960f6c00d8ddb0d7a092c3e0881304f215bc20b8a750a7e) (ReplayFast.packedGroup 6 0x1d74798874b0aa62e14027977b06ae10e40f0829f01c218a402a829505ca50f419382bd0b2101a63ae806928a10456007861e80d32e1438c816700f2077c0dd8229061608141b886f9022a01a42b2422983be08a407380ed01de26e43148e4b091e1d7c5c280ed01ce18a414a83211c9601e438c89b9078e1d2cbe783f706520f8c293841a8453039c0768c410c52392c95f420f801e1baa087c10f1bee0f4c10740b5816a043c6fb8239052a003c1e982291c5108e612c82388483017c33c42299f1a0a1437540b5821e37dc1e980012d8e285405a8980841f005c000410f9f5a38b4141810f001e37dc10782278dd60d84039420f9f5a38b4141810f001e075e375934d00e5043e7eb8e2d1bee34e4bed818b1ee202d6b768dd72281029e18580a109ea357c113405f814e02d4b12805f0efe075c44585e700ba15ac08781dd092e1924312861903f30bd41c3804a821f15acb12805f0efe075c44585e70e4202d48ba86a90b86198408780ad03f218948cd864883f318643cf40b5ac4a017c3bf81d7111645d42f387210d1a085c333894f0d6e1aec32d86251dea087405a866103f21e9c02e849703ba170c122877d104107e6b1285e700be1c840eb888b129e4ce432d41d783ae0174053c7a7014d075e0fc96250bce075c24b81dd1076012c33086a900be1c841be820f0d06156c389889b02da01320fcd6250bce075c24b81dd0b8609141c5804a83af1cd42d692dd03ae1a0444885bf0a7e1d1c266855e80bf1aac02f8bf30cc20ddc12241e38d620abc86441dd801e1cc20ebc4fd009506fe28e8f48831314247eb41739ebe092c7b2413f84ca319a098c7150e3230941c095e92d860d6cc1c40a7ac4a49bc95f86850cae4b8c99c920f0e8e1dfc398865b0bce30fc1b98c2502621a0405382170c4e199cc2d88a1230e225445b8ca704ce1ae2053d3390e6a483c26487150c7e430467080a7009e01ba05bc71504421d9431e82ae813b160c86a40598ba6029a021c1bb0a7204fa007c17307120e3c1bd800700b2010cb74985102fe012c1e186f9001e02748fb88dd0f6602dc8be9350816f010c1c48173071e001cb74837b00b2003cc28804b013a05b4c48960903f9003e9ab85492dd205fc1e1873515d6624437c985100961cdc55891d1079a04bc68c800f1e5a0a74157400f95fe2be4581862703be57a4b61800f0c8e3db204ec17300860e241c7800730a20dec02c93570a9213ac5738a1311fd010e1c6838f02e60e24003837b00b2010c537809d14c202dc53190e10c6205b40be9609009502de1c78389000e0dec02c8548813b0e341c78389000e0dec02c8719013a383c531409d813a08241c6838f02e60e24003837b00b2010c4c58a6e813b160c1c7838d071205cc003926f14c60dec02c804314de521c02591f711c2237444e87b324de298c5379487009616942b6817f2d0a164c01d871914d602dc04e8669131a1c243ba81f90416252c96085f30bea1be431284e5044255941698f0e80871c6439a92211a524bfc4d7804b095a18c453184c7025e0cfc5308567008615d410487a70f5208d20b9c38f00e5054e3d390df002a17520a0c9d100e504765f28570823319a433381ee81f3178419640c58d064d140ee802e816f135c162407380e602dc0c480c50ade019c07c83970736105a07cc0c50ade047405b87a50d3a019c07c82e926ce43a43618a7502da0ddc37586e924a605043df40f9816e1e4c062856f099a04743d2869d0e6a019c87486e902a603e41ba868312fe083c0e2817702f6001c3318a750a762efc13182e10d86050470a40f9823a019c0a9897f0789031608e80b70f4a1a7439a807300b6144400a80c50096077c2cc8ff90a7e1b5c483810729761ba2062c7a50e6a05bc34e805b0d4a125c2ca8511002a550c96e8a750dae0b8429f905d217a18dc25840b780e6016c08e80b70232020c34e40b780ce1efc08e86e900ce0474339839f037e01cc3148601016e1cdc36180c50d3a03e453a827904d20bbc0eb86250bfe328cbea86a4818b050465180c50d49050631286270c3207ba062c173096d02de08e807300b619cc033839f0c020c240df872b0b2e1e2446f882911c2222c31480b70d3a050424a84970d4a078c31282290d8632e40f786672d9e136453a82db04d20314bea86172ca508a60b991eb14e9078e38c87630c320d440f78349043a3f443618705096d0506184839f0e56165c3c488df10522384912871903c61a940a086250ec618641a881ef06921784333985b043a11c4361850b14e905062cb81411946199c3618cb903dd078e1cf878911c2222c38c81e30ec2189432482e1096d078e29e85bc837f04742b781cb037e1ba20e5c07d00ea155424841bf823a01cc3398067073e18042b78739016e1a7404d88e122ea1c6431481bf0eca154c0f18a75078e0b84148810f000205b47ca41bf823a01cc02d867300ce0e7c3008199061215bc05b869d0d120c5c3148351182220540df83c70d061ce45d386a50b36072c1958f0e83971ce426283b106520aa20dfc7391dfe0c8c6ef832a80e7090408e803b0d3a06fc339809b11be20a4470917500e6019c3df8719073e144439586e9045229d41e382e1052202d4087800102da178c10e80ad278e18dc36187371a62120c19b804b009e072a114c11d00ce))) (q (ReplayFast.packedGroup 6 0x8742f384bf074e168c261812f0e6603e405784010c364564290870310ea0f8c41795b92e960d32057cb33060e1a2c38c8305022a0d9c89997310e321cd45a685e7097e0e9c2d18b33025e0e8469380af1cd1045659983070d161c64182821d0bce12fc1d385a3027a130c097873327161a5446f88ed105214f429f834d0e221cdcaed83510e062d3431c87651a1e11ac0b940f98bce168c2618b33025e1ccc32f86a70d461e141b393af077602bc3b788dd11c622f44018305036a05b46e540bf8bce2ccc09e84bf080e1c4407c83a70b4602fa07cc5e716660ebc1ae84bf025e27841b385a501820f247a540bf90524dc410e922b025e1ccc26180bf01f21484181841108022c82087c9e10e6a1e5499c86ab06a9035e1a983790d3902c639e977b22c202c4ae3879d01b2035c06392690eb21d7435582e9001e37dc4d68bed0526043c9a68619024e14bc0a4813f022a05c42be414988e60f4437741278c9e1934335839b08e5043e06383f502131b9c03940d7aef602c43ac875d0e7a571c3ce80d902120664355865f0cae035c1748619310a50d4b88802103fa2ccc313800f0ee104260cc977b01621d643ae873d2b8e1e7406c82e901ae0534355865f0cae049c325836b310a50d43809711018637a46be802103fa05243138c0481b3367408740b18e7a1e74355865f2b8e458400580b1097626b459384cd02125d72058c2e90e7a1e74bbd80d72866052c00b87ab0d56041432f80d90e2a4e5c05895ab04564e0a06cc73d2ef6005c06b81050f3a197c174864b06d603649c1414b8cbe1c64b36814b0441053669984c51bbe23e42a68717182e04148b485050426359c5d6820302971104302411b831a3b6a06bd0e901ad043e1ed80e31c95035e06b91d702de07440e791e50e6a3674a6a814a81af0684063c783001e0902061d6f506365bc2059d1d1286a1da46c286110a49029e78e8ed081474bd4848409f8cca193c059867a80db38f4473403d80da00f400780732996028c04f8eff014e16340039357063e0c6c37a86fb0e02095c1f7906d251a17f418981550bf6422c84c84e30dad029e16d89b1269a5a3c5d88ced0141028e9be80a2813f01b4039803d05b63f5cc0d815f22ce4d34b4780a7176101b67eb806d007a027c0b3815f02ca056484c8eff030e41b47a681951a46260c84e845708ba035c80a9095211610d4271814c813f00f483e815122cd01b601e8e49057a062c0cb8fd71f0e4274076815f2ce2261cad7945903ca135c7a690991d5a172484f814f212a145404f403d801e00040368fd702ca00f406181db057a0c9c14a862922ca5a3c28987788187000401e8e49050601b400781d7044d019e2d18532807b01b47eb816501ce07940338fd701ce01b401e80c302a201ca061cf1322c9019e0368fd702ca076c003806d1fae05940ed8375070a019c278820e80db01b483640b5932621dc049d387132633ec0878093016a06740718eed0f21024e4c980c301c61b6c15f8477018e01ec12b8023012604940bc917105f5037e22a82aa8187264c0878cfb01be03c46b980c308b20cfc3148e4b052a0c944bf8d6d0796145400f8222821f037c04880ff030607dc04880ff0306037cad78cfb0186264c08d81d9054a07841c887bd08b206acb47810e83c356bc768809101fe060c97596451a3632fc367849e83b3160c04880ff03060764b22968f052d076604880ff0b0607640c1418f9c6e38c42d98e32823733ec4c9811b012203fc0c1839101be56bc2c1845904123b4400d82ed07ae155a06fccfb13261e5cb42809101fe00bc0c1834302360e440c780df0bae1f120c7ccfb13261e5c04880ff2d0a00bc1a1811b030609dc6b281fb1222354c164856923e2116418886f909da2d6cb768be50416195476340c3a70e264c0f080c313f2063c0c5856d0b963c620c7c0c31c36063c29b81fe83c34e1c4c98e1d270e264c75881971e4e024407f818303c207de0fd8d8104e60aca0f0ceb1032e3c9c7948f232b5e160c79285b300ba024407f81830f56078498991e7001e18aa0f0c0e303b30e44104415bac0e0fea0a5c87700e5043eaaa814b313a038c087414baaaa052c0d08b0f04a6012a0a5d5552c8a043a06ec023018d03068e889f10ae101a6244806880130cdc0048bc10b2e2eda034c5f91a5d00d666585aa806701a42e885c502ce00d406080332bd20a7c86f80d318f201ca019c069006a030401985c502ce07643108a2320de0eb2060c5ad0a9e0504b614035806601a401a843a80cb0c441d6403380d217440b3803304b2158414f80651ac24afa032c0690ba2173c3af8561009e00cc12c8167053e154406985c50dc231e4060820e808b194c1b74033806649bc034403380d217442e7875f0ac21d2c01980d30b8a16b40b3804500ca16341ab89af053e0bac2324065a242076a022c073051a121a019c069006600d6076825d00c900ce0fb82a100d2034c2e885cf040a078480a8eff0002090c01a909501ba1d5c3a5875f02b61acc8508f4d086e01140a58033070a0b9a102c1f700d216b40b389d12d8657a45bd8629053e35848c641f780d2458406985d10b8a173c2d6816719da07dc4e896c32bd20a7c3af803b058e2ccc0008c7704760ee458341f799da01a42e88001007607da0f0c06922c20b8a034c16700d2) (q (ReplayFast.packedGroup 6 0x1c2178c51300e1004e009807085df1ac424f4129825201c2176cdd500e10286050807081fb03f403842eb9e3e01c2173c2ff00e10b8e35883e085bf1b6403842d988de01c211ac6b104690b4e1da807084771ac411d42c99c1a01c201dc03b00e1000e0018070858f37fc03842c59daa01c2161c6b11fd10afe3588484856b3e7403842b3982601c2157ceeb00e10ab6945807085573b4c03842a9965601c2153cd6f00e10a762218070852735440384291887a01c2147c42b00e10a366a48070850b0bc4038428185ee01c213ccdaf00e109de6cf807084cf1ac421642658d6225aa131c6b111cd0986358910884bb1ac4b5a42598d625ac212bc6b11d8d094e1f88070849b1ac48c1424b9a3201c2123c62f00e1090e1ee8070846f216c038422bacd601c2114cc0b00e1089e4dd8070843f25240384213973e01c2105cb9500e108265a08070840b589403841ff967e01c20fed4bf00e107eea6f807083ef1ac44d641f38d624f1a0f4c6b128a9078694f807083b3475c03841d7856a01c20e4c6b1246106d631e807083671ac415741b18c6a01c20d7c7a500e106a63d7807083431b5403841938da601c20c6c6d100e1061e367807083071b3403841798d9601c20b9c6c900e105c6362807082df1b0403841558d4201c20a9c69f00e1053e34d8070828f19dc03841458cea01c2098c64500e104be35886ae825b1ac417d40dd85de01c206bc4a700e1033636f8070818f1b7403840ab8dc201c2037c7350f52006a006c00f001a6144066401b8156003c063801b0e6a01c4037864d0f4e4584937812f2686160c6c180150e7e181c0d4406f80e2035c47f806f0f26020a06bc01b0199031e00d87352442091c055807114ea031c3d3812f026204b2063c7a10b161932055c3bf00df031c0cc87352afe035cc1382c30d5645840ef9357269a4e4400b8df700de183c05540d7a3ce006c00780cd83260a3a063c0c70036609c35583f514e9031e39a984b22c9027e14b805a80370a8400d82fb013e09b4a50409fa442006c150809f05f6141c00d82a1278e027c39a82fb269a2b7cb2287a704da0dac9358df30157508417d807101620054b9c825f018e460c06181a5000d006e03882e10035022615282a70a8639f2037c1a10162474200dc14f0332027c3d381df00de053c0cc809f0f4e0a8439a97012dce555497e81fb2afe0d941c880f904120b6400d406f829e066404f87a705421cd43e680890f26021c055806f0016006c06681c880df066404391d10c5a01ba066c45501ad02ae06e800b0036037c0e440878e9e021a044c19901120f92037c7a705422d340a281470e9a01f403d8075005600a411795f51b6e122c00d806f182a0e24327408981ba571c05580cd0dea01d404440dd828a051c03a80dc829f4884063409f854201c404f8c3f05c20534000413180e230fc02c93390261053611b85b928a9027e99c920f27220f040388083001e017433f800b013d05261038b088033199c00c413f874617a209ec7a7181904ce3d387b480b3173c02c40c983560322097c58302a504b63d38578824f159c02641158df607ca087c7a70f590436007824481f31ec42c640d7872a198a05fc3971bb1020639c8080815f1ce460440ad8b06043426e4071801e035c05784cd0ae205b405f836701f20e9c34a80710bce2ccc88c88e3100602bc93783b9036206bc056812d055e077c14d40f981f20e8405f8367015e194434790df0ae643a40b680710bce2ccc93783b922321c444718803036202b4ba28495026503e605790e902da01c42f380bf06ce19441818729275e238c40188e1244a0eec34790df0ae62ccc93782610e2210040d880ad0916125446c40bf8d3a02fc1c3868a817f02bc266869d0e7a26bc08740718d3a03e409c807106ce02fc087c37906a501c605784cd0e32035c910873d2ec643a468b835300e228b41d0877b02da05ec18692111076489408786a316dd043e1d08445015e0c0c8c7821f04c240bc20084da81f349bc05740d78d3a0de42c240af888a035c05785e701f248841b340f9815e179c07c81510d3903e606b80af0bce02fc09c869c817f05f43c198512e7a00e2057c4bf025e02bc1b38199017e1c442cc80c1298102fe3d3810e815f12fc2d280af07721e0c097819901820f347a540af897e16940cc80f9015e0d4c6e4922b017d02be25f85a5276212fc07c813d09860ee42d2812f0e66237c471922b100614840d98401015a445c3c184bf074e02bc201830281f303e425f84c701ae26bc39b868f28ea201207cc4bf0d164f142d288291b9102be1d383672716237c915876f097e04bc2d187330e6e02bc09e80f90a4210048db84110fa21a2c185890681f30e9c1b3938b11be20a425f84c1135e4f1434540af8e6e12fc09783a70b46066439984d7098602bc2908401236e188c20885e10e1a03e2057c5e7097e0e9c2d1813d09862ccc0978733043a045418180af0822049c1b383b927161a5446f88ed105214f41a683511ef1049e0578411097e179c599812f027a130c1d385a3043a045418191e7193902be2f38b33074612fc09e83a70e1a17842f38b33025e130c2d1821d022a0c0c07c8733015e0d3c413882d117a21cc3b7840706ce2ce4388411588061a440f440af96660c1c3458719060a04f438685ed0bc2) (ReplayFast.packedGroup 6 0x581407384052bfa1d9447f83c30ece573c2fe8f791a2604bc16580db013a04cc09e83190b46044204ec01900fe027405683ab08e502b61c78724813b006403f809d021a0eac6f1409d8b4e190c23981a704fd01e6023811f02fe060401296c32bd249bc0b6801900fe4b7496085830de61be426980590092040cb0280e7080a57f43b283c30ece573c10c80070c4a3de423f80b9194658245554025a4de009403f8047023e504c9748d8100f2012696e92c10b060c546878464808f02749a140258092011c05680250031011e3d38214804b00941fe80c1004a1a6402385591e39011e0a080250d325a14023818125ba065421480c2832b009402482fb0535050601286992d0a011c2c985591e3a050400b829a82832b6406140478d3206640398141008d030601280490c76160c0608c248283037c5d996f081835a1434c80170182164c0a08ad9050e0974b7396bf2dde0ecc141820e82831a6406192dd2a250306ab180c8809302b40248018815b009404e81cc809306a4012829a808f01cc0248d2c804b16b406080251f5e0502012c583004a18ec0ae8047018100962c180c100fe0eb40129635015a02740e840ad818207149a1409d82a2027203fd34321ea49bc056817d00fd05a600c83cd028759140644103802e00cc2ea409d82fa01ca022c00f0dd201141c58168808b0114007818303be00643378d250cfd01160c1801924de003c33786e90ce201143aa83ab19061cac46f838b245618c40ca809d03d61d5433885732e461a0c3b88c3308063fac0818142832b49bc38b85590b020d0472a933525da3acc98b8d4d032e334a0c1c00f040a006c3b583790dd105a65d386308193032447b416587f6192a096c11f033a075407086e725ba192c2b8871922221be44c7864b00cf51448a94045808a194c033411fa68602d207ec18301f902d62b884cd13e20cfc0ef80190d3202d403940c9825a032479040d581aa16cc75340d59e8a40ac752904501aa419a082c089003606ca044c1a903be047c0a3826d002e198c0b9883280cb00641f28231020a02245ff8064823f06bc0d48019013e09b408f9164813f027c2cf87b7001e19ca08fc1af0227082c1e640c381865bc406f800681d7006407581131f7a06b473b4113802260649b140eb833e06b40d58e6081bf065474040b987121a9203fc6fd00e5019635e87c310ca12846a3404f803601ca01ec03d07a23f1a01fc04f0346151c1ad803f007206640e4829b1b02080201fc04f007e1cd495f92e3093607dc1328e4a807f013c01f805d03ee0b044bf403f807e013c2a381a306b603ac13080a528a2044a02ec68300c100fe027854703460d6c22b8455318e017424d8263007e039414d80391c964afc030405d809e151c0d1835b318e115422b873500ba018401c819901bd01861c893a5078d017622a82b703ed013e0308165017201840b280ef01ae06640ba81bb00ba00e4b7483c704d20194255804f14465f52032d8c700c1017603080d702ca03bc0198017260e56fc03283bd001a0174a284065838205d41e386ad2f9e108a030c4a500c2005c90780d70952128c21c806508aa17dc03f83c7174e108a03fc3bd001a07a428b4065a41e255c18e80190536080403f843080c3005c907816900c211242548a230872073c03283c7037e108a032c017241e11242548439023e073c0b48cc7144601920e7c3cd174e03e208fc169089212a401f843900c2005c22784570ebe05a466394411a16047a06fc0df053506fe13497d4833b06740e78018820b006408288f10b4e16949378bd4820b2f842d1859d17e249bc5fb40db837e148c76081a71ec9026600c8633034a041404c80da837b0b44793414da86645a4176412d819206b472e410f8e6a0214c1e410da4de006402292dd037a15ec64d85a5193d00e6007801900720ef4314403980320434096810f007216b40a689d105a905369378038821f140c1de830b007208ec2d6810f1bbe2744339412d86ba18a2086c01b0c51017e26697a928650176150814d0a2d012e3ad82aa8033003c00c4041843a075a00cc713008207e410b85e100324b74340870d00961d1c2618241074a1cb43b7814505fe238446f9225245622fc01d805d0a7e165c8bf851f08020d1411b865b1406230c0ee862502a6035c68d827717d21232025c0410a960fd4025401983f2085c3898241074a1cb43b7919911ba006417a870f0982017c32d87370abd017e12083a50e5a466446f882905ea0d2c46e876f0e1e130447092250c4e22ec28c87470e72157a00cd2dd04821c4c39683a523322384445889d03f2085c33380410d020064096865b00be18944d2810c825b199ca4d8627021b04342dd8d3680bf08b4020830b00be04b4923422d8082017c12083cd269a1764122412d8e6e1c64516830b0e061a9c7c196cb07c608b42d8401980820c2c38c805f04821c4c39683a52332238444581f9042e199c34482db00321d4c32d86250e6e0c049a6812d04e65a4416e4301879a0b042bf41f983f215aa17fc241074a1cb4bb982290e4107e6020989103f101c67dc807080371ac400d414d8d62053201cc6b10071036635880d881671ac405940b18d6202c20a5c6b1029501b6358806c85f71ac42e04137826e01c217bc6b1312909ee13d807085e71874038408f811e)))) (q (q (ReplayFast.packedGroup 6 0x13e2c380b52a26192c00380412cae3b4414b4041816a013c0034035801602d42b38027000a001c01a89af0e7247440288041009f013c2308e3a80a302d42b389af0e72474439b80190b0e56bcb768b5b0ed201f403d914f0312013e00c806b079a0b3414d4035801602d438c8027000a161c24a8493006a4e1cad796ed16b64a6c3b2807d00ea1cdc20f8069200900d600580b50057001c07b83c90132264c69c40278016009c05a8567006a00ac325801703660a9c6bf827502b5010e00c800702b6023404896f2806b00d40058027000a161c02180b500320f3c8e880c9009e19044c981b3055d010e01a800b004e02d42b38005008626bc3a091d1003206cc09b816904ee19040644043820a03e201ac027016a159c0028043006a002c05a817f0302125439c80591326014458e805e80b3002c05a801900b21d3c0438e0f0902032202cc00b016a060439c817f020a1254b6d9433163a0144b018075270501460d982ec806b002c05a8019079e1ce40b2808d012200d2021c00b004e00ac3258719036605140aa873904e100ae0d9824a804f001c09c8719000a161c00584950366005c01386e70052379c0158cc9173a03c43ac874319b217342b3817b0e060bf41ce830d0512074c105822f2f06075c13c81531a8a0ad2015c1b3054a18a410582e480531b9c00b81b3000e04e438c858721d21ce4707817b05ae0a3401493f306fe45ec1f99547025205bc0c9813105d6053438e8ff0805306cc874817b000e04e438c8e0f05ae0a341868177099a1b9c07887590aaa154c01482e51a7254a422e9269084900a615382850555009e00581b3028a125401390eb0e720f1cbc682b7054e1d6415540278016005c00381390e32161c0118b9d01e21d643a185cd08a233640bd82fd078e04d41444023802e06cc011839502fa04a408e4023836618a410583c6800b001c00584950086077c09c8023004e005c00281bb19b1001600b8587284e356400381df027227cc002915305121bec05b400583be1b9c00b81b30b0e509c6ac80070272379c4f9820b05ca3bdc25781d7005604b400280288057001c0ef813920de161ca138d591bce11e419c82ad0842113422e81910979009e01180430b0e509c6ac800703be04e44f9800b092a009c373802b0ace2e4423c80510df618a402c806680b7035422d40598d06356407380ed00aa29e417295f7057211cc051805880a31c6423e876500a2039c19487c88057356400381390e3215c437c80f5186203840ea4027800e077c09c87190332509c4f981bb004e15c437c80f500a2039c02e803903c20ffc17640298ae2001c09c81d52c0205640939167053e0522011c1df0b0e3d6c01580290046117a02ccc6507061cea021c00b092a007c26681df21d206dcb6d401f8066133400381df21d205ec0bb8139036e03c4214929328361c6401687390a7637e45df82ed2e920964171400b892a081400d80590c96002c00f849700b6022c9f9803303be081400d864b000e1cf400e80432ef5016e39e82050036192c38c85cd0016001c87492dd00de3c7402d80070032476c66594352de501be39e82050036192c38c85cd000e43a496e93f91da2551c00e811b199606440c7405980b208140038571002a12540378de7092e00749c881bb0b5101be102801b0c961c6439a85cd0ae200648ed81df162603240cd83c480b3081400a801b092a1bcc37c84d309aa0884037811f1996159c02c406f840a001c6f3849700b70074041405988d20fe4232404f82860062024d807035606f2020c189003100d60cc800701924e1c0d24007801e0124339804f003201640278019001e012433980070dca1cac2d2806f00fe016cc3788df11c648ac3dc8803006a1b5c3749475027d00d601a807f00b6013c00c800f009219cc2d2872b0082316488d84010ae6089a037c00f000e1b94039804f0032012433980410dd600d4352956911c245d45cc824b14e9001e266873900e626bc003405987721ba2027c073001e1ba400780490ce6001c185978b14ea0ea401a802500e21e0402086eb00b61a942cd93ab11c245d43c5821d1776075c3614007800e003c02083850dd50106039800f006a081433982090d4a009402d859b008243ac0274041801e00d4102867304121a9437291ab11be20a402c98510566001c53a86e9076e010438f4059804a016c0078035040a19cc10486a50b36013e0ef8089200901261028035801e013c039801b009200d402c83bd046a09b453a867301360b84470888b0d0601bc3618f990cfa1a9408c8299298e016a037c073003619cc04d88df105200d402c86e900920ef411a8a750e0a207c0f79891000d01660848035809e01cc00d8019001e1b9433982d50136237c4148059269a00d202cc04f00e6006c00786730136237c41480190dca00d4039801b079a013c039801b001e19cc02482d500321b942d2809b11c6200cb74816d121a0112027c00f009e19cc937805b009201cc266926f2952171c00c4049809e01cc03c81b2808f00940ef403b814203e201ac007278a1ba2012c03b21ea01243258719008e047c3f4970b004a5b0c96085830df213542ee80590069012603c8047023e05fc0c0806f004a5b0caf4926f172201fcb05801925ba4b0428785832ce21bcc38086f909a601642c980490206) (q (ReplayFast.packedGroup 6 0x231cb9c402180020b141788ca11b350076012801d023d00363a7800c803b00742b696dd0ae213bc195401d8002081400e856d01e243a42b894d5033a008cb0e401d82721c64870823d0ae1006e1028001804a0002004c2cf0546002200ac2e5078e3f5a007cde7012d00363a1810128390006000802d001a05848b1800f003606cc00a801d00c60cac2c48760803b00b4000800d001e006c0d9873929aa0074870817d00ba006200ec01b02c25bb4095802726f900560b09163002a1ce43a58430802b018c39782510861003e0068017001a00b411c83510002003c1bc866b01060de4007876b0c521e343b996a11fae23941e3884504d20f6416d9128801b0004016800d03660cec00a8fc7001e13a41bc83d10ed63f5c3fd8b2e802b0054016800d03660cec00081392d9252aca1e8317033206cc7968fc7165e3ea411f95c101f605f47bf4015805a00340d9833b00023cb47e38015165e0cf47eb83cd057613a200ac045079a00f2006c001005a006c39a864b0e32005401a8767001a4e1c00d864b0306066c1e28d070041003639a801b0c961c640168015006a1d9c18b800102ea379c006896904be00dcaa1801d0c5212ec12681f31a0e125c13e802f1b7a266c27784ff18f600e47ba8fa11d223e4c7f68d751d7226f201cc18b1c6100de39a801b0c961c640168015006a1d9c006825f06da0bda006c7350036192c38c802d002a00d43b38001001a00dc31481751b3a006c32580d91ca61e746d381c70f2d00de0ba801b0c961c6408081252a8e01d42a38f1b0c963674314829500a635c201ac08519e9005600d864b0e321cd4670810f139d003639a9543001a379c0ba8199005a006c32587190202000400e8497006a073401b80150ece341c01c844b04ca03142698e528073393435e8ddd0b2a088a01bcd331e3a2d6c3d58547097500d60168001001a1cd40ba801b0c961c6408094d52a8e055c101825111f2394c22082651bd500be0e980b129a9003600d864b033200e46fb8001805a057c000873525ba266a000c00d005e00b40af81e501c20344a1389f3053e077c0cc81db22ce06cc19d8001007201840c28535078d000600083d31e0d0036017802d02be0794070942713e60a7c0ef819903b6459c11c8035052a06cc01c862905460b3c006402fa84e00b40af89f3053e077c0cc81db22ce00bc11c8295007218a48b296c903e100d6016815f03b60c8c39a8907065500be016815f03b6077c8b180350e6a266c042802f2a86341a01ac02d02be076c8b181b3006a034c2a68739133500d62f287650ed21854198402f8ece11d4702402d805e077c0cc8139006e019409c802d005e00dca1389f3006a079414f80e12bfe013201ac13906b200d201bc139005e06ec0be8629006e059c1ac9153065e1794b9c821103660ba412b4037827205f40178629005a27cca13817b006e06ec0dc9167053e392c02a87cb05ca0bbc15e4037ad0a0eb421382070c5100be02c8005005e006401b864b003600fc22b809f03c500fe325801b00cd00de02c8005008200bc0348567007e00da020c45508c23b8a01fc0190ace006c4d88659262201040c44037806e005c6c6802a806f5c2c8a9804302b6042c08383eb1fee2e4c5fc89c32c623b8a017c06900b2159c09c817d02ee05ec0288629005a00bc01b845708ba11342d480170bd61c7437d97390c22052a01bc06902ee05ec09c817d0c5200b4017803700a2016400285671dc6113c9b0842500ae071402f8017007d017e8a9816b065e214cb9c825b03ce25a432e4057857e2b5c0e983590a8e07b420a8256806f014409c871900d205f402c80050ace1ce4298841306fe00dc11083df081a015c77182c304b24d8431440578c5202a40a584390e390146034817b0272066402c85670bde01bc948805700be1174028806b2b0e00e40e9406b815210e4b7b846280bf159c09c8199000a3b8c22784cf089a099c0369269130200e414a832907ae214a02bc01500ce04e496e806900b2159c0bd806f002a115c22e844d0366015a02cc0691c26023402c81990272437c205805f002a01aa02fc9572d0a005c214405980b216bc00d873500bd01667098993003201a4a1a805880df17bc112406b83662cc2034c4cb000a0ac2033c1b31c75019601c937d0c5100b6016849880bf192c38c81df02450176049829a80b3037cb7840518a5614a42268036806b001c08f8cd90271009eb7493db033200e2005c3c7054e0b641554005800a1254013800b006a16a2027c0a90c5100d624a8005004e002c00381390e32161c0788035087e013c0be817b02ee0fb402883df0bde30ac02b81cb03ea016422380a50c5202a471d405983321d7c25a8077229e119c35f80a903a600e41694057800e04e42f7817d087e1c6461185651e560cbc31493611ae2184408b825705cd0146acf8036809f10fc07880070272161c87491111846454a01ac0f1000a009c0058007027217bc01a845d089a3b9401bc56708a500d600380f1000a009c71d400b806a002c00c8027000a161c24a804f0312192c00c800b016a05fca89849523a250d498893830a4a015c76887d30ed201f403d8075114601440a281fd0496087c1768b170f8e10740479603059236541f28fc9005a03ac1248037085e0192028c0b52622192c05988ff01f1) (ReplayFast.packedGroup 5 0x6340c9816f0362000c1218179002602ec00781c301e60a2c197400f8002192c38c917b0006090c0d881d3017a02ba005c0050012000c325801300020044123847922ce07940778de70332192c00091532e7206c412a82f300b50016002800983be0032002c64b22a60c341d685870c96454c1878013061a1c041978003000205ec19c800525221594004842500161d6401382810e45002e325800322a61c04009830d06724a442b2800500120004795800f2836115c0058028801f192c0008145065e000c233828f041a18a2004c45d089e007c77140038c520094000801b0006037417282c70c960d6400a8171001e059c0b18008801f000400180150326004c32581a10036037416383590bca454c0af8121014e003a00ac01b0c960d6400a973922a6057c0ab8018802b192c001835902ce058c79580010036037417282c70c9600040b980098e3a34e2001c001003601ec012800303ae053c68682128007000c03a8001001a00240ae827904163aaa004c003001a0004325835900f6004c0048de70032070c0e282eb05ca0054152818d03d900660068de700ea0064006801302f6007417283c70002074c06580d70549007600088f304550066006800102aa054c75540098e7204ec9fc40038c960d6403a807b00260004008824702ce057c23c81df046641bc00480af00060202004c64b06b2066400081d9017e116c6f380d5001206345f297390bd5003600683c9001a004c00e80ff23b64e1c0648018803b004c015800d801a008c00e80250026041400c8021019249ac03a9603034900860068023003a00644c9802f0062008400080fd002602442b380350452033c0a98663018e0da46b14031802649ac3e3807504e62e84b2e402f80020512006c023003a009400c8001270e00bc06480170062003401a80fd1c06155c1ea82a4806b004c0009645030e1bda018c01300465a141a18592805f006404a80308047000409b401d8002007408980010075007600c801d0026000407c820b26ae094c97e80c90df61bd4009928f24d500860249286803b00040504013804a0004011801303be04e40c28021028e08141e3801d14f200bc0f2401d8046004c0ef8139030a0084000820505ca0f1c2b68005003a11742278caa805f056409640218046000410540138036008c08f81392dd2004c00081ff005e05546038020805f00040098212805b000414e4027836a086a011c01300464e1431440238272047a009c01d0026132c2c18068804300741e382e51a85004e009826b04de0132009c01d023e04e400081510046008431489b10026012a011cccf1ca203b49d69153065e))) (q (ReplayFast.packedGroup 3 0x34e407480aa801f006c0128005002e0f1c172864b06ae00240018013000256dc6f387df00661d7c56b80ab05be038c17c82933011002e00d8025000a002400180010e8a1d2c3a485a922ce02aa002c001000a002c00785e503265ce2007d1530c95002e0008005002a075c004800b1bce000c3258011001e0064121973922a5006600080e505e60a92007c009000a002c00780110026000c59b4011802a004c0e38010802b192c00080150262093cb9c8334802b192c000823303621502008c001078e0554be78628801f192c38c801300021ce48bd876502f205bc00783c7038a1342007c0010c961c648bd87390eca) (q (ReplayFast.packedGroup 2 0x4b740924005803600940028009001600040aa8003002605145fc8017054e0aa406681fb04f5002e00d8025000a00b4325400980360094002864b00020a7400d8025000a0024001864b0e3200040058017001e383c08a81d700220a4423d804f0299004600d83c705ca192c012800506ae0004019875f08c6) (ReplayFast.packedGroup 1 0x70006004c0be80050002081400640058026000c0be80468007004c00280ff0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40133 : (runProg 6 (evenMask 217) (s40133,get4 s40133 0) p40133).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h64 h78 h91 h96 h102 h109 h111 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u101 := (R u117 (R u109 (R u102 Z1905 102) 109) 117)
  have good : Claims4 f s40133 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,(R (R Z7485 u16 16) u64 64),(R u1 Z4 1)⟩,⟨Z888,Z4596,Z888,Z888⟩,⟨Z1765,(R Z5313 u91 91),Z1765,Z1765⟩,⟨Z2608,Z6682,Z2608,Z2608⟩⟩,⟨⟨(R u68 Z174 68),Z3743,Z7728,(R u68 Z174 68)⟩,⟨Z1088,(R Z4779 u78 78),Z1088,Z1088⟩,⟨Z2003,Z5558,Z2003,Z2003⟩,⟨(R u117 Z2788 117),(R Z6942 u16 16),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z3992 u78 78) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1233 u96 96),(R Z4899 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2181,Z5954,Z2181,Z2181⟩,⟨(R u121 Z2944 121),(R Z7151 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u109 Z645 109),Z4258,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u30 Z1509 30),Z5082,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u109 Z2375 109),(R Z6314 u16 16),(R u109 Z2375 109),(R u109 Z2375 109)⟩,⟨(R (R Z3209 u94 94) u125 125),(R Z7342 u64 64),(R (R Z3209 u94 94) u125 125),(R (R Z3209 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3540,(R Z7577 u64 64),(R u65 Z27 65)⟩,⟨Z938,Z4686,Z938,Z938⟩,⟨Z1816,Z5386,Z1816,Z1816⟩,⟨Z2663,Z6760,Z2663,Z2663⟩⟩,⟨⟨(R Z253 u38 38),Z3786,(R Z7796 u64 64),(R Z253 u38 38)⟩,⟨Z1129,(R (R Z4802 u78 78) u91 91),Z1129,Z1129⟩,⟨(R Z2056 u38 38),Z5718,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u117 Z2836 117),(R Z6991 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z482,Z4052,Z482,Z482⟩,⟨Z1316,Z4948,Z1316,Z1316⟩,⟨Z2215,Z6022,Z2215,Z2215⟩,⟨(R u121 Z2980 121),(R Z7193 u16 16),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z719,(R Z4316 u91 91),Z719,Z719⟩,⟨(R u32 Z1558 32),Z5183,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2418,Z6394,Z2418,Z2418⟩,⟨Z3292,(R Z7417 u16 16),Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z88,Z3614,Z7641,Z88⟩,⟨(R u4 Z980 4),(R Z4735 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1854 68),(R Z5469 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u124 Z2707 124),(R Z6828 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z322,Z3839,(R Z7836 u64 64),Z322⟩,⟨Z1164,(R Z4824 u78 78),Z1164,Z1164⟩,⟨Z2083,Z5760,Z2083,Z2083⟩,⟨Z2890,(R Z7031 u111 111),Z2890,Z2890⟩⟩,⟨⟨Z541,Z4120,Z541,Z541⟩,⟨Z1352,Z5005,Z1352,Z1352⟩,⟨Z2246,Z6094,Z2246,Z2246⟩,⟨(R u124 Z3083 124),Z7244,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z739,Z4380,Z739,Z739⟩,⟨Z1595,(R Z5221 u91 91),Z1595,Z1595⟩,⟨Z2491,Z6470,Z2491,Z2491⟩,⟨Z3352,(R Z7439 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3689,(R Z7684 u64 64),(R u4 Z158 4)⟩,⟨(R u68 Z1016 68),(R Z4758 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u102 Z1970 102),(R Z5505 u91 91),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u117 Z2748 117),Z6906,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3884,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1191 32),(R Z4869 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2149,Z5813,Z2149,Z2149⟩,⟨Z2910,(R (R Z7079 u16 16) u111 111),Z2910,Z2910⟩⟩,⟨⟨(R u68 Z586 68),Z4190,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1473,Z5041,Z1473,Z1473⟩,⟨(R u124 Z2285 124),Z6202,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3099 124),Z7285,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z4538,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u65 Z1694 65),Z5267,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6610,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3412,(R Z7466 u16 16),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3489,Z7499,(R u1 Z12 1)⟩,⟨Z897,Z4608,Z897,Z897⟩,⟨Z1789,(R Z5325 u91 91),Z1789,Z1789⟩,⟨Z2623,(R Z6702 u111 111),Z2623,Z2623⟩⟩,⟨⟨(R u1 Z186 1),Z3756,(R Z7773 u111 111),(R u1 Z186 1)⟩,⟨Z1105,(R (R Z4784 u78 78) u91 91),Z1105,Z1105⟩,⟨(R (R Z2024 u101 101) u111 111),Z5573,(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨(R u53 Z2808 53),(R Z6956 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4014 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),Z4907,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2185,(R Z5970 u16 16),Z2185,Z2185⟩,⟨(R u57 Z2952 57),(R Z7164 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z659,Z4275,Z659,Z659⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z5101 u91 91),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u109 Z2380 109),(R Z6330 u16 16),(R u109 Z2380 109),(R u109 Z2380 109)⟩,⟨(R Z3234 u64 64),(R (R Z7396 u64 64) u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,(R Z7587 u64 64),(R u65 Z31 65)⟩,⟨Z947,Z4702,Z947,Z947⟩,⟨(R u4 Z1825 4),Z5402,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2669,(R Z6781 u16 16),Z2669,Z2669⟩⟩,⟨⟨(R u102 Z270 102),Z3792,Z7819,(R u102 Z270 102)⟩,⟨Z1146,(R (R Z4807 u78 78) u91 91),Z1146,Z1146⟩,⟨(R u102 Z2060 102),Z5723,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u117 Z2846 117),Z7005,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4064 u91 91),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1329,(R Z4956 u91 91),Z1329,Z1329⟩,⟨Z2224,Z6038,Z2224,Z2224⟩,⟨(R u57 Z3010 57),(R (R Z7199 u16 16) u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z723,(R Z4336 u91 91),Z723,Z723⟩,⟨(R u32 Z1562 32),Z5192,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2423 u45 45),Z6414,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3298,(R (R Z7422 u16 16) u64 64),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3633,(R Z7657 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z987 4),(R Z4741 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1862 68),(R Z5476 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2721 53),(R Z6855 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z329,Z3868,(R (R Z7841 u64 64) u111 111),Z329⟩,⟨Z1172,(R Z4853 u78 78),Z1172,Z1172⟩,⟨(R u121 Z2117 121),Z5779,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2894,(R Z7038 u16 16),Z2894,Z2894⟩⟩,⟨⟨Z546,(R Z4130 u91 91),Z546,Z546⟩,⟨Z1363,Z5011,Z1363,Z1363⟩,⟨(R Z2268 u60 60),Z6122,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3087 124),Z7261,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z748,Z4396,Z748,Z748⟩,⟨(R (R Z1602 u91 91) u96 96),Z5228,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2495,(R Z6490 u64 64),Z2495,Z2495⟩,⟨Z3359,(R Z7453 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3696,Z7700,(R u68 Z162 68)⟩,⟨(R u117 Z1053 117),(R Z4763 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 (R Z1974 u101 101) 102),Z5540,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u53 Z2755 53),(R Z6914 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3974 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1205,(R Z4874 u78 78),Z1205,Z1205⟩,⟨Z2163,Z5846,Z2163,Z2163⟩,⟨(R u57 Z2920 57),Z7087,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4209,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1490,Z5047,Z1490,Z1490⟩,⟨(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),(R Z6222 u111 111),(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125)⟩,⟨(R u124 Z3103 124),(R Z7289 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u1 Z814 1),Z4552,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1734 u38 38),Z5273,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6626 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3418,(R Z7472 u16 16),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3496,(R Z7521 u64 64),(R u1 Z16 1)⟩,⟨Z908,Z4651,Z908,Z908⟩,⟨Z1799,Z5338,Z1799,Z1799⟩,⟨Z2645,(R Z6730 u64 64),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z212 65),Z3761,(R Z7781 u64 64),(R u65 Z212 65)⟩,⟨Z1118,(R Z4790 u78 78),Z1118,Z1118⟩,⟨(R Z2028 u111 111),Z5579,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2818 53),Z6975,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z440,(R Z4030 u78 78),Z440,Z440⟩,⟨(R u121 Z1279 121),Z4923,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,Z5986,Z2189,Z2189⟩,⟨(R u57 Z2956 57),(R Z7172 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u30 Z669 30),Z4291,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u30 Z1518 30),Z5114,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u102 Z2388 102),(R (R Z6346 u16 16) u64 64),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3244,(R Z7402 u16 16),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3581,(R Z7604 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z966,Z4714,Z966,Z966⟩,⟨(R u4 Z1833 4),Z5417,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2694 124),(R Z6787 u16 16),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z302,Z3823,(R Z7824 u111 111),Z302⟩,⟨Z1154,(R (R Z4812 u78 78) u91 91),Z1154,Z1154⟩,⟨Z2066,Z5737,Z2066,Z2066⟩,⟨Z2859,Z7018,Z2859,Z2859⟩⟩,⟨⟨Z514,Z4088,Z514,Z514⟩,⟨(R Z1336 u94 94),(R Z4961 u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2236 u111 111),Z6058,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3014 57),Z7220,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z729 u16 16),(R Z4350 u91 91),(R Z729 u16 16),(R Z729 u16 16)⟩,⟨Z1566,Z5202,Z1566,Z1566⟩,⟨Z2456,Z6430,Z2456,Z2456⟩,⟨(R Z3314 u96 96),(R Z7428 u16 16),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3641,Z7667,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4746 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u102 Z1962 102),(R Z5492 u91 91),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u53 Z2729 53),(R Z6880 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z334,Z3876,(R Z7845 u64 64),Z334⟩,⟨Z1177,(R Z4858 u78 78),Z1177,Z1177⟩,⟨(R u121 Z2125 121),Z5788,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2902,(R Z7068 u16 16),Z2902,Z2902⟩⟩,⟨⟨(R u4 Z560 4),Z4156,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1394,Z5019,Z1394,Z1394⟩,⟨(R u124 Z2274 124),Z6146,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3091 124),(R Z7269 u111 111),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z755 u111 111),Z4416,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u32 (R u30 Z1607 30) 32),Z5233,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2499,Z6518,Z2499,Z2499⟩,⟨Z3376,(R Z7457 u16 16),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3721,Z7708,(R u68 Z166 68)⟩,⟨(R u117 Z1062 117),(R Z4768 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1981,Z5545,Z1981,Z1981⟩,⟨(R u117 Z2780 117),(R Z6931 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z3981 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1215,(R Z4885 u78 78),Z1215,Z1215⟩,⟨Z2171,Z5856,Z2171,Z2171⟩,⟨(R u121 Z2932 121),Z7120,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z622 u45 45),Z4214,(R Z622 u45 45),(R Z622 u45 45)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5056,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125),Z6246,(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7298 u16 16),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4566,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1738 u38 38),Z5284,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2581,Z6646,Z2581,Z2581⟩,⟨Z3425,(R (R Z7476 u16 16) u111 111),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3503,Z7569,(R u65 Z23 65)⟩,⟨Z915,Z4666,Z915,Z915⟩,⟨Z1808,Z5371,Z1808,Z1808⟩,⟨Z2658,(R Z6747 u64 64),Z2658,Z2658⟩⟩,⟨⟨Z228,Z3776,(R Z7790 u64 64),Z228⟩,⟨Z1125,(R Z4795 u78 78),Z1125,Z1125⟩,⟨Z2047,Z5586,Z2047,Z2047⟩,⟨(R u53 Z2822 53),Z6983,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z464,(R Z4042 u78 78),Z464,Z464⟩,⟨(R u30 Z1299 30),Z4933,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2204,Z6006,Z2204,Z2204⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7187 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z705,Z4298,Z705,Z705⟩,⟨(R u32 Z1554 32),Z5174,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2408,Z6370,Z2408,Z2408⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z7409 u16 16),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3593,(R Z7620 u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨Z970,Z4730,Z970,Z970⟩,⟨(R u4 Z1838 4),(R Z5429 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u124 Z2700 124),(R Z6791 u16 16),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z307,Z3829,(R (R Z7831 u64 64) u111 111),Z307⟩,⟨Z1158,(R Z4819 u78 78),Z1158,Z1158⟩,⟨(R u102 Z2071 102),Z5749,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2882,(R Z7024 u111 111),Z2882,Z2882⟩⟩,⟨⟨Z523,Z4108,Z523,Z523⟩,⟨(R Z1340 u94 94),Z4975,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2240 u111 111),Z6078,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7234,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z733,(R Z4362 u91 91),Z733,Z733⟩,⟨Z1572,(R Z5215 u91 91),Z1572,Z1572⟩,⟨(R (R Z2477 u16 16) u64 64),Z6450,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3337,(R Z7432 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3647,(R Z7675 u111 111),(R u4 Z153 4)⟩,⟨(R u68 Z1010 68),(R Z4751 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u102 Z1966 102),(R Z5499 u91 91),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u117 Z2738 117),(R Z6898 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3880,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1181,(R Z4863 u78 78),Z1181,Z1181⟩,⟨Z2141,Z5801,Z2141,Z2141⟩,⟨Z2906,(R Z7074 u16 16),Z2906,Z2906⟩⟩,⟨⟨(R u68 Z577 68),Z4175,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u124 Z1436 124),Z5028,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u124 Z2280 124),Z6178,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3095 124),(R Z7280 u111 111),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z793,Z4520,Z793,Z793⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z5262,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R Z2503 u111 111),Z6594,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3385,(R Z7462 u16 16),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3726,(R Z7715 u111 111),(R u68 Z170 68)⟩,⟨(R u117 Z1069 117),(R Z4774 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1992,Z5553,Z1992,Z1992⟩,⟨(R u117 Z2784 117),(R Z6937 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3986 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1229 u96 96),(R Z4893 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2176,Z5864,Z2176,Z2176⟩,⟨(R u121 Z2937 121),Z7139,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z639,Z4250,Z639,Z639⟩,⟨(R u32 (R u30 Z1503 30) 32),Z5071,(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨Z2364,(R Z6294 u16 16),Z2364,Z2364⟩,⟨(R Z3205 u125 125),(R Z7303 u16 16),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z864,Z4582,Z864,Z864⟩,⟨(R u102 Z1749 102),Z5302,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2600,(R Z6662 u111 111),Z2600,Z2600⟩,⟨Z3441,(R (R Z7480 u16 16) u111 111),Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3465,(R (R Z7486 u16 16) u111 111),(R u1 Z9 1)⟩,⟨Z890,Z4602,Z890,Z890⟩,⟨Z1782,(R Z5317 u91 91),Z1782,Z1782⟩,⟨Z2609,(R Z6686 u64 64),Z2609,Z2609⟩⟩,⟨⟨Z175,Z3749,(R Z7729 u64 64),Z175⟩,⟨(R u30 Z1090 30),(R Z4780 u78 78),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2009,Z5567,Z2009,Z2009⟩,⟨(R u117 (R u102 Z2789 102) 117),(R (R Z6943 u16 16) u111 111),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3996 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1234 u96 96),(R Z4900 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2182,Z5958,Z2182,Z2182⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7155 u111 111),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R Z646 u78 78),Z4270,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u30 Z1510 30),Z5086,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u109 (R u102 Z2376 102) 109),(R Z6318 u16 16),(R u109 (R u102 Z2376 102) 109),(R u109 (R u102 Z2376 102) 109)⟩,⟨Z3211,Z7364,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3543,Z7582,(R u65 Z28 65)⟩,⟨Z940,Z4690,Z940,Z940⟩,⟨Z1817,Z5388,Z1817,Z1817⟩,⟨Z2665,(R Z6763 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R Z254 u38 38),Z3787,Z7803,(R Z254 u38 38)⟩,⟨Z1134,(R (R Z4803 u78 78) u91 91),Z1134,Z1134⟩,⟨(R u102 Z2057 102),Z5719,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u117 Z2843 117),Z7002,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z487 u78 78),Z4056,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1317,Z4950,Z1317,Z1317⟩,⟨Z2217,(R Z6026 u64 64),Z2217,Z2217⟩,⟨(R u121 Z2981 121),(R Z7196 u16 16),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z720,(R Z4328 u91 91),Z720,Z720⟩,⟨(R u32 Z1559 32),Z5186,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2419,(R Z6398 u64 64),Z2419,Z2419⟩,⟨Z3293,(R Z7418 u16 16),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3617,(R Z7642 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4736 u78 78) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1857 68),(R Z5471 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u124 Z2709 124),Z6850,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨Z323,Z3854,(R Z7837 u111 111),Z323⟩,⟨Z1165,(R Z4825 u78 78),Z1165,Z1165⟩,⟨(R u57 Z2086 57),Z5772,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2891,(R Z7033 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R Z543 u91 91),Z4122,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1353,Z5007,Z1353,Z1353⟩,⟨Z2264,(R Z6098 u64 64),Z2264,Z2264⟩,⟨(R u124 Z3084 124),(R Z7247 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z742,Z4382,Z742,Z742⟩,⟨Z1599,Z5224,Z1599,Z1599⟩,⟨Z2492,Z6474,Z2492,Z2492⟩,⟨Z3353,(R (R Z7441 u16 16) u111 111),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3690,(R (R Z7686 u64 64) u111 111),(R u68 Z159 68)⟩,⟨Z1023,(R Z4759 u78 78),Z1023,Z1023⟩,⟨(R u102 (R Z1971 u101 101) 102),(R Z5508 u91 91),(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R (R u117 (R Z2752 u101 101) 117) u125 125),Z6908,(R (R u117 (R Z2752 u101 101) 117) u125 125),(R (R u117 (R Z2752 u101 101) 117) u125 125)⟩⟩,⟨⟨(R u68 Z366 68),Z3885,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1197 32),(R Z4870 u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2151,Z5816,Z2151,Z2151⟩,⟨Z2911,(R Z7080 u16 16),Z2911,Z2911⟩⟩,⟨⟨(R u68 Z587 68),(R Z4194 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1484,Z5043,Z1484,Z1484⟩,⟨(R u124 Z2287 124),Z6206,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3100 124),(R Z7286 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z809 u96 96),Z4540,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u65 Z1700 65),Z5268,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6614,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3413,(R (R Z7467 u16 16) u64 64),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3491,(R Z7500 u64 64),(R u1 Z13 1)⟩,⟨Z899,Z4614,Z899,Z899⟩,⟨Z1790,(R Z5326 u91 91),Z1790,Z1790⟩,⟨Z2634,(R (R Z6706 u64 64) u111 111),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z202 65),Z3757,(R Z7775 u64 64),(R u65 Z202 65)⟩,⟨Z1108,(R Z4785 u78 78),Z1108,Z1108⟩,⟨(R (R Z2025 u101 101) u111 111),Z5575,(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨(R u53 Z2809 53),(R Z6958 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4016 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),Z4917,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2186,Z5974,Z2186,Z2186⟩,⟨(R u57 Z2953 57),(R Z7167 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u30 Z660 30),Z4278,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u32 (R u30 Z1514 30) 32),Z5105,(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨(R u109 (R u102 Z2382 102) 109),(R Z6334 u16 16),(R u109 (R u102 Z2382 102) 109),(R u109 (R u102 Z2382 102) 109)⟩,⟨(R Z3235 u64 64),(R Z7398 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3577,Z7599,(R u65 Z32 65)⟩,⟨Z950,Z4704,Z950,Z950⟩,⟨(R u4 Z1827 4),Z5407,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2670,(R Z6782 u16 16),Z2670,Z2670⟩⟩,⟨⟨(R Z275 u78 78),Z3799,(R Z7820 u111 111),(R Z275 u78 78)⟩,⟨Z1150,(R (R Z4808 u78 78) u91 91),Z1150,Z1150⟩,⟨Z2061,Z5724,Z2061,Z2061⟩,⟨(R u117 Z2847 117),(R Z7006 u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z492 u78 78),Z4080,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1330,(R Z4957 u91 91),Z1330,Z1330⟩,⟨Z2225,(R Z6042 u16 16),Z2225,Z2225⟩,⟨(R u57 Z3011 57),(R Z7200 u16 16),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z724,(R Z4342 u91 91),Z724,Z724⟩,⟨(R u32 Z1563 32),Z5194,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R Z2425 u45 45),Z6418,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨(R u124 Z3301 124),(R Z7423 u16 16),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3635,(R Z7659 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z989 4),(R Z4742 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1863 68),(R Z5477 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2722 53),(R Z6868 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z330,Z3873,(R Z7842 u64 64),Z330⟩,⟨Z1173,(R Z4854 u78 78),Z1173,Z1173⟩,⟨(R u121 Z2119 121),Z5782,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2896,Z7049,Z2896,Z2896⟩⟩,⟨⟨(R u4 Z548 4),Z4134,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1364,Z5012,Z1364,Z1364⟩,⟨Z2269,Z6126,Z2269,Z2269⟩,⟨(R u124 Z3088 124),(R Z7262 u111 111),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z752,Z4402,Z752,Z752⟩,⟨(R Z1603 u96 96),Z5229,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2496,Z6498,Z2496,Z2496⟩,⟨Z3372,(R Z7454 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3707,(R Z7702 u111 111),(R u68 Z163 68)⟩,⟨(R u117 Z1056 117),(R Z4764 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z5541,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u53 Z2757 53),(R Z6916 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z3976 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1209,(R Z4875 u78 78),Z1209,Z1209⟩,⟨Z2164,Z5848,Z2164,Z2164⟩,⟨(R u57 Z2928 57),Z7091,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z595,Z4210,Z595,Z595⟩,⟨(R (R Z1495 u94 94) u125 125),Z5049,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z6226,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨(R u124 Z3104 124),(R (R Z7291 u64 64) u111 111),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u65 Z840 65),Z4554,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1735 u38 38),Z5275,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6630,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3420,(R (R Z7473 u16 16) u64 64),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R Z7536 u111 111),(R u65 Z20 65)⟩,⟨Z911,Z4654,Z911,Z911⟩,⟨Z1802,Z5339,Z1802,Z1802⟩,⟨Z2647,(R Z6733 u16 16),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z213 65),Z3762,(R Z7784 u111 111),(R u65 Z213 65)⟩,⟨Z1121,(R Z4792 u78 78),Z1121,Z1121⟩,⟨(R (R Z2029 u101 101) u111 111),Z5580,(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨(R u53 Z2819 53),Z6976,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z459,(R Z4032 u78 78),Z459,Z459⟩,⟨(R u121 Z1280 121),Z4926,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,Z5994,Z2194,Z2194⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7173 u16 16),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z670,Z4292,Z670,Z670⟩,⟨(R u30 Z1519 30),Z5150,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u102 Z2391 102),Z6350,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3246,(R Z7405 u16 16),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3585,(R Z7611 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z967 u91 91),Z4716,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1834 4),(R Z5422 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2696,(R Z6788 u16 16),Z2696,Z2696⟩⟩,⟨⟨Z303,Z3826,(R Z7826 u64 64),Z303⟩,⟨Z1155,(R Z4815 u78 78),Z1155,Z1155⟩,⟨(R u102 Z2067 102),Z5741,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2878,(R Z7019 u111 111),Z2878,Z2878⟩⟩,⟨⟨Z515,Z4100,Z515,Z515⟩,⟨(R Z1337 u94 94),(R Z4962 u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2237 u111 111),Z6066,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3015 57),Z7221,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z730 u16 16),(R Z4352 u91 91),(R Z730 u16 16),(R Z730 u16 16)⟩,⟨Z1568,Z5204,Z1568,Z1568⟩,⟨Z2459,(R Z6438 u111 111),Z2459,Z2459⟩,⟨Z3331,(R Z7429 u16 16),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3642,(R Z7670 u111 111),(R u4 Z145 4)⟩,⟨(R u68 Z1004 68),(R Z4747 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u102 Z1963 102),(R Z5493 u91 91),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u53 Z2735 53),(R (R Z6882 u64 64) u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3877,(R (R Z7847 u64 64) u111 111),(R u4 Z335 4)⟩,⟨Z1178,(R Z4859 u78 78),Z1178,Z1178⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5797,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2903,(R Z7070 u16 16),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z561 4),Z4166,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1395 32),Z5022,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u124 Z2276 124),Z6162,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3092 124),Z7274,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z756 u111 111),Z4418,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5234,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2500,Z6526,Z2500,Z2500⟩,⟨Z3380,(R (R Z7458 u16 16) u111 111),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3722,Z7710,(R u68 Z167 68)⟩,⟨(R u117 Z1064 117),(R (R Z4769 u78 78) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1982,Z5546,Z1982,Z1982⟩,⟨(R u117 Z2781 117),(R Z6933 u16 16),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z384,(R Z3982 u78 78),Z384,Z384⟩,⟨Z1218,(R Z4887 u78 78),Z1218,Z1218⟩,⟨Z2173,Z5858,Z2173,Z2173⟩,⟨(R u121 Z2933 121),Z7123,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z623 u45 45),Z4220,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R Z1499 u125 125),Z5059,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2348,Z6262,Z2348,Z2348⟩,⟨Z3158,(R Z7299 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z851 65),Z4567,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1743 102),Z5294,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2582,(R Z6650 u64 64),Z2582,Z2582⟩,⟨Z3427,(R Z7477 u16 16),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,Z7572,(R u65 Z24 65)⟩,⟨Z916,Z4668,Z916,Z916⟩,⟨Z1813,Z5375,Z1813,Z1813⟩,⟨Z2659,Z6748,Z2659,Z2659⟩⟩,⟨⟨Z249,Z3778,(R Z7791 u111 111),Z249⟩,⟨(R Z1126 u94 94),(R Z4797 u78 78),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2050,Z5708,Z2050,Z2050⟩,⟨(R u117 Z2833 117),Z6985,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z466,(R Z4044 u78 78),Z466,Z466⟩,⟨(R u30 Z1300 30),Z4935,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2207,Z6010,Z2207,Z2207⟩,⟨(R u121 Z2977 121),(R Z7189 u16 16),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z716,Z4306,Z716,Z716⟩,⟨(R u32 Z1555 32),Z5176,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2409,Z6374,Z2409,Z2409⟩,⟨(R (R Z3261 u111 111) u125 125),(R (R Z7410 u16 16) u64 64),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3594,(R Z7624 u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z973 4),Z4732,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),(R Z5430 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 Z2701 124),(R (R Z6792 u16 16) u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z315,Z3830,(R Z7832 u64 64),Z315⟩,⟨Z1160,(R Z4820 u78 78),Z1160,Z1160⟩,⟨(R u102 Z2072 102),Z5752,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2883 u64 64),(R Z7026 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z526,Z4114,Z526,Z526⟩,⟨Z1346,Z4977,Z1346,Z1346⟩,⟨(R Z2241 u111 111),Z6082,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z3036 121),(R Z7237 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z734,(R Z4364 u91 91),Z734,Z734⟩,⟨Z1573,(R Z5216 u91 91),Z1573,Z1573⟩,⟨(R (R Z2478 u16 16) u64 64),Z6458,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3339,(R (R Z7433 u16 16) u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3649,(R Z7677 u64 64),(R u4 Z154 4)⟩,⟨(R u68 Z1012 68),(R Z4752 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u102 Z1967 102),(R Z5501 u91 91),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u117 Z2741 117),(R Z6900 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3881,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1182,(R Z4864 u78 78),Z1182,Z1182⟩,⟨Z2143,Z5802,Z2143,Z2143⟩,⟨Z2907,(R Z7076 u16 16),Z2907,Z2907⟩⟩,⟨⟨(R u68 Z580 68),Z4182,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5037,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2281,Z6182,Z2281,Z2281⟩,⟨(R u124 Z3096 124),(R Z7282 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4528,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1659,Z5263,Z1659,Z1659⟩,⟨(R Z2504 u111 111),(R Z6598 u64 64),(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3386,(R Z7463 u16 16),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3727,(R Z7720 u111 111),(R u68 Z171 68)⟩,⟨Z1070,(R Z4775 u78 78),Z1070,Z1070⟩,⟨Z1995,Z5554,Z1995,Z1995⟩,⟨(R u117 (R u102 Z2785 102) 117),(R Z6939 u16 16),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3987 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1230 u96 96),(R Z4894 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2177,Z5865,Z2177,Z2177⟩,⟨(R u121 Z2938 121),Z7140,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u109 Z640 109),Z4252,(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5072,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2367,(R Z6298 u16 16),Z2367,Z2367⟩,⟨(R (R Z3206 u94 94) u125 125),(R (R Z7304 u16 16) u111 111),(R (R Z3206 u94 94) u125 125),(R (R Z3206 u94 94) u125 125)⟩⟩,⟨⟨Z882,Z4584,Z882,Z882⟩,⟨(R u102 Z1750 102),Z5308,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2601,Z6666,Z2601,Z2601⟩,⟨Z3443,(R (R Z7482 u16 16) u64 64),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3467,(R (R (R Z7487 u16 16) u64 64) u111 111),(R u1 Z10 1)⟩,⟨Z892,Z4604,Z892,Z892⟩,⟨Z1787,(R Z5322 u91 91),Z1787,Z1787⟩,⟨Z2611,Z6694,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z176 1),Z3753,(R (R Z7731 u64 64) u111 111),(R u1 Z176 1)⟩,⟨(R u30 Z1093 30),(R Z4782 u78 78),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2010,Z5568,Z2010,Z2010⟩,⟨Z2806,(R Z6944 u16 16),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z424 65),(R Z4008 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,(R Z4903 u78 78),Z1235,Z1235⟩,⟨Z2183,Z5962,Z2183,Z2183⟩,⟨Z2946,(R Z7157 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z657,Z4272,Z657,Z657⟩,⟨(R u32 (R u30 Z1511 30) 32),Z5087,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u109 Z2377 109),(R Z6322 u16 16),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R Z3232 u64 64),(R Z7367 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3550,(R Z7585 u111 111),(R u65 Z29 65)⟩,⟨Z941,Z4692,Z941,Z941⟩,⟨Z1818,Z5399,Z1818,Z1818⟩,⟨Z2666,(R Z6764 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R u102 Z258 102),Z3789,Z7806,(R u102 Z258 102)⟩,⟨Z1135,(R (R Z4804 u78 78) u91 91),Z1135,Z1135⟩,⟨(R u102 Z2058 102),Z5720,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u117 Z2844 117),Z7003,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z488 u78 78),Z4058,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1322,(R Z4952 u91 91),Z1322,Z1322⟩,⟨Z2219,Z6030,Z2219,Z2219⟩,⟨(R u121 Z2982 121),(R Z7197 u16 16),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z721,(R Z4330 u91 91),Z721,Z721⟩,⟨(R u32 Z1560 32),Z5188,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2420,Z6402,Z2420,Z2420⟩,⟨(R u124 Z3295 124),(R (R Z7420 u16 16) u111 111),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3619,Z7654,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z984 4),(R Z4737 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1859 68),(R Z5472 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u124 Z2710 124),Z6851,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z327,Z3861,Z7838,Z327⟩,⟨Z1166,(R Z4849 u78 78),Z1166,Z1166⟩,⟨(R u121 Z2112 121),Z5773,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2892,(R (R Z7035 u64 64) u111 111),Z2892,Z2892⟩⟩,⟨⟨(R Z544 u91 91),Z4124,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1355,Z5008,Z1355,Z1355⟩,⟨(R Z2266 u60 60),(R Z6110 u16 16),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3085 124),Z7259,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z743,Z4384,Z743,Z743⟩,⟨(R (R Z1600 u91 91) u96 96),Z5225,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2493,Z6478,Z2493,Z2493⟩,⟨Z3355,(R Z7442 u16 16),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3691,(R Z7687 u64 64),(R u68 Z160 68)⟩,⟨(R u53 Z1027 53),(R Z4761 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u102 (R Z1972 u101 101) 102),Z5533,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨Z2753,Z6910,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z367 68),Z3886,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1200 32),(R Z4871 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2154,Z5843,Z2154,Z2154⟩,⟨(R u57 Z2914 57),(R (R Z7081 u16 16) u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4196 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1485,Z5045,Z1485,Z1485⟩,⟨Z2290,Z6210,Z2290,Z2290⟩,⟨(R u124 Z3101 124),(R Z7287 u111 111),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4546,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R Z1706 u101 101),Z5270,(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6618 u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3415,(R Z7468 u16 16),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3493,(R Z7511 u64 64),(R u1 Z14 1)⟩,⟨Z901,Z4616,Z901,Z901⟩,⟨Z1793,Z5331,Z1793,Z1793⟩,⟨Z2635,(R Z6710 u64 64),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z206 65),Z3758,Z7776,(R u65 Z206 65)⟩,⟨Z1114,(R Z4788 u78 78),Z1114,Z1114⟩,⟨(R Z2026 u101 101),Z5576,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R u53 Z2810 53),Z6964,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4022 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),Z4919,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2187,Z5978,Z2187,Z2187⟩,⟨(R u57 Z2954 57),(R Z7169 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z661,Z4286,Z661,Z661⟩,⟨(R u32 (R u30 Z1515 30) 32),Z5108,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R u102 Z2385 102),(R (R Z6338 u16 16) u111 111),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3237,(R Z7399 u16 16),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3578,Z7600,(R u65 Z33 65)⟩,⟨Z956,Z4706,Z956,Z956⟩,⟨(R u4 Z1828 4),Z5408,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2691 u60 60),(R Z6784 u16 16),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z281,Z3801,(R Z7822 u64 64),Z281⟩,⟨Z1151,(R (R Z4809 u78 78) u91 91),Z1151,Z1151⟩,⟨Z2062,Z5734,Z2062,Z2062⟩,⟨(R u117 Z2848 117),(R Z7008 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z493,Z4082,Z493,Z493⟩,⟨Z1334,(R Z4959 u91 91),Z1334,Z1334⟩,⟨Z2230,Z6050,Z2230,Z2230⟩,⟨(R u57 Z3012 57),(R (R Z7201 u16 16) u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z725,(R Z4344 u91 91),Z725,Z725⟩,⟨Z1564,Z5198,Z1564,Z1564⟩,⟨Z2454,Z6422,Z2454,Z2454⟩,⟨(R u124 Z3302 124),(R Z7425 u16 16),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3637,Z7661,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z990 4),(R Z4744 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1864 68),(R Z5479 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2724 53),(R Z6873 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z332,Z3874,(R Z7843 u111 111),Z332⟩,⟨Z1175,(R Z4855 u78 78),Z1175,Z1175⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5784,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2899,(R Z7050 u111 111),Z2899,Z2899⟩⟩,⟨⟨(R u4 Z554 4),Z4148,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1366,Z5014,Z1366,Z1366⟩,⟨(R u124 Z2271 124),Z6138,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3089 124),(R Z7264 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z753 u111 111),Z4408,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5230,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2497,Z6502,Z2497,Z2497⟩,⟨Z3373,(R Z7455 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3710,(R Z7704 u64 64),(R u68 Z164 68)⟩,⟨(R u117 Z1058 117),(R Z4766 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u102 Z1976 102),Z5542,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u53 Z2758 53),(R Z6917 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z3978 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1211,(R Z4883 u78 78),Z1211,Z1211⟩,⟨Z2166,Z5849,Z2166,Z2166⟩,⟨(R u57 Z2929 57),Z7112,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z599,Z4211,Z599,Z599⟩,⟨(R (R Z1496 u94 94) u125 125),Z5052,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125),(R Z6230 u64 64),(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7292 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4556,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1736,Z5276,Z1736,Z1736⟩,⟨Z2560,Z6634,Z2560,Z2560⟩,⟨Z3422,(R Z7474 u16 16),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R Z7538 u64 64),(R u65 Z21 65)⟩,⟨Z913,Z4658,Z913,Z913⟩,⟨Z1803,Z5366,Z1803,Z1803⟩,⟨Z2648,Z6734,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z218 65),Z3763,(R Z7786 u64 64),(R u65 Z218 65)⟩,⟨(R Z1123 u94 94),(R Z4793 u78 78),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2030,Z5582,Z2030,Z2030⟩,⟨(R u53 Z2820 53),(R Z6979 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z461,(R Z4034 u78 78),Z461,Z461⟩,⟨(R Z1282 u91 91),Z4928,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2196,Z5998,Z2196,Z2196⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7179,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u30 Z671 30),Z4294,(R u30 Z671 30),(R u30 Z671 30)⟩,⟨(R u30 Z1520 30),Z5156,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2406,Z6354,Z2406,Z2406⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z7407 u16 16),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3586,(R Z7615 u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z968 u91 91),Z4718,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1836 4),(R Z5425 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u124 Z2697 124),(R Z6789 u16 16),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z304,Z3827,(R Z7827 u111 111),Z304⟩,⟨Z1156,(R Z4816 u78 78),Z1156,Z1156⟩,⟨(R u102 Z2068 102),Z5745,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R Z2880 u64 64),(R Z7021 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z517,Z4104,Z517,Z517⟩,⟨Z1338,(R Z4964 u91 91),Z1338,Z1338⟩,⟨(R Z2238 u111 111),Z6070,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7223,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z731,(R Z4354 u91 91),Z731,Z731⟩,⟨Z1570,(R Z5208 u91 91),Z1570,Z1570⟩,⟨Z2465,Z6442,Z2465,Z2465⟩,⟨Z3333,(R Z7430 u16 16),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3644,(R Z7672 u64 64),(R u4 Z147 4)⟩,⟨(R u68 Z1006 68),(R Z4749 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u102 Z1964 102),(R Z5497 u91 91),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u53 Z2736 53),(R Z6883 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3878,(R (R Z7850 u64 64) u111 111),(R u4 Z340 4)⟩,⟨Z1179,(R Z4861 u78 78),Z1179,Z1179⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5798,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2904,(R Z7071 u16 16),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z566 4),Z4170,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1418 u60 60),Z5025,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u124 Z2278 124),(R Z6166 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3093 124),(R Z7275 u111 111),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z757 u111 111),Z4420,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u32 Z1611 32),Z5259,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2501 u111 111),Z6570,(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3382,(R Z7459 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3724,(R Z7711 u64 64),(R u68 Z168 68)⟩,⟨(R u117 Z1065 117),(R Z4770 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1984,Z5547,Z1984,Z1984⟩,⟨(R u117 (R u102 Z2782 102) 117),(R Z6934 u16 16),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨Z387,(R Z3983 u78 78),Z387,Z387⟩,⟨Z1221,(R Z4888 u78 78),Z1221,Z1221⟩,⟨Z2174,Z5859,Z2174,Z2174⟩,⟨(R u121 Z2934 121),Z7124,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z637,Z4240,Z637,Z637⟩,⟨(R u32 (R u30 Z1501 30) 32),Z5062,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2360,Z6286,Z2360,Z2360⟩,⟨(R Z3179 u64 64),(R Z7301 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z854 65),Z4572,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1744 102),Z5296,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2585,Z6654,Z2585,Z2585⟩,⟨Z3428,(R (R Z7478 u16 16) u64 64),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,(R Z7575 u111 111),(R u65 Z25 65)⟩,⟨Z917,Z4670,Z917,Z917⟩,⟨Z1814,Z5380,Z1814,Z1814⟩,⟨Z2660,(R Z6749 u16 16),Z2660,Z2660⟩⟩,⟨⟨(R Z250 u38 38),Z3780,(R Z7793 u64 64),(R Z250 u38 38)⟩,⟨(R Z1127 u94 94),(R Z4798 u78 78),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2052 u38 38),Z5713,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u117 Z2834 117),Z6986,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z470,(R Z4046 u78 78),Z470,Z470⟩,⟨Z1302,Z4936,Z1302,Z1302⟩,⟨Z2210,Z6014,Z2210,Z2210⟩,⟨(R u121 Z2978 121),(R Z7190 u16 16),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z717,Z4310,Z717,Z717⟩,⟨(R u32 Z1556 32),Z5181,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2410,Z6378,Z2410,Z2410⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7412 u16 16),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3595,(R Z7627 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z976 4),(R Z4733 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1851 68),(R Z5462 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 Z2703 124),Z6806,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z316,Z3835,(R Z7834 u111 111),Z316⟩,⟨Z1161,(R Z4821 u78 78),Z1161,Z1161⟩,⟨Z2076,Z5754,Z2076,Z2076⟩,⟨(R Z2884 u64 64),(R Z7028 u111 111),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z532,Z4116,Z532,Z532⟩,⟨Z1347,Z4978,Z1347,Z1347⟩,⟨Z2242,Z6086,Z2242,Z2242⟩,⟨(R u121 Z3037 121),Z7239,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z736,(R Z4366 u91 91),Z736,Z736⟩,⟨Z1593,(R Z5218 u91 91),Z1593,Z1593⟩,⟨(R (R Z2479 u16 16) u64 64),Z6462,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3341,(R Z7435 u16 16),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3651,(R Z7679 u111 111),(R u4 Z156 4)⟩,⟨(R u68 Z1013 68),(R (R Z4753 u78 78) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u102 Z1968 102),(R Z5502 u91 91),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u117 Z2742 117),(R Z6902 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3882,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1184 32),(R Z4866 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2145,Z5807,Z2145,Z2145⟩,⟨Z2908,(R Z7077 u16 16),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z581 68),Z4184,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1447,Z5038,Z1447,Z1447⟩,⟨(R u124 Z2282 124),Z6186,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u124 Z3097 124),Z7283,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z806 u78 78),Z4532,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u1 Z1663 1),Z5264,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2505 u111 111),Z6602,(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3388,(R Z7464 u16 16),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3729,Z7723,(R u68 Z172 68)⟩,⟨Z1076,(R Z4777 u78 78),Z1076,Z1076⟩,⟨Z1998,Z5555,Z1998,Z1998⟩,⟨(R u117 Z2786 117),(R Z6940 u16 16),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3988 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1231,(R Z4896 u78 78),Z1231,Z1231⟩,⟨Z2178,Z5868,Z2178,Z2178⟩,⟨(R u121 Z2942 121),(R Z7142 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4254 u91 91),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u30 Z1507 30),Z5074,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R (R Z2370 u38 38) u45 45),(R Z6302 u16 16),(R (R Z2370 u38 38) u45 45),(R (R Z2370 u38 38) u45 45)⟩,⟨(R (R Z3207 u94 94) u125 125),(R Z7305 u16 16),(R (R Z3207 u94 94) u125 125),(R (R Z3207 u94 94) u125 125)⟩⟩,⟨⟨Z885,Z4586,Z885,Z885⟩,⟨(R u102 Z1755 102),Z5309,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2602,(R Z6670 u64 64),Z2602,Z2602⟩,⟨Z3445,(R (R Z7483 u16 16) u111 111),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3488,(R (R Z7488 u16 16) u64 64),(R u1 Z11 1)⟩,⟨Z895,Z4606,Z895,Z895⟩,⟨Z1788,(R Z5323 u91 91),Z1788,Z1788⟩,⟨Z2613,(R Z6698 u64 64),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z180 1),Z3754,(R Z7732 u64 64),(R u1 Z180 1)⟩,⟨Z1103,(R Z4783 u78 78),Z1103,Z1103⟩,⟨Z2013,Z5570,Z2013,Z2013⟩,⟨(R u53 Z2807 53),(R (R Z6945 u16 16) u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4010 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),Z4904,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2184,Z5966,Z2184,Z2184⟩,⟨(R u57 Z2951 57),(R Z7162 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u30 Z658 30),Z4274,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u32 (R u30 Z1512 30) 32),(R Z5100 u91 91),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨(R u109 (R u102 Z2379 102) 109),(R Z6326 u16 16),(R u109 (R u102 Z2379 102) 109),(R u109 (R u102 Z2379 102) 109)⟩,⟨(R Z3233 u64 64),(R Z7369 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3574,Z7586,(R u65 Z30 65)⟩,⟨Z942,Z4696,Z942,Z942⟩,⟨(R u4 Z1822 4),Z5401,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2667,(R Z6780 u16 16),Z2667,Z2667⟩⟩,⟨⟨(R u102 Z264 102),Z3791,Z7810,(R u102 Z264 102)⟩,⟨Z1137,(R (R Z4806 u78 78) u91 91),Z1137,Z1137⟩,⟨(R u102 Z2059 102),Z5721,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u117 Z2845 117),Z7004,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z490,Z4060,Z490,Z490⟩,⟨Z1328,(R Z4955 u91 91),Z1328,Z1328⟩,⟨Z2223,Z6034,Z2223,Z2223⟩,⟨Z2999,(R Z7198 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z722,(R Z4332 u91 91),Z722,Z722⟩,⟨(R u32 Z1561 32),Z5189,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2421,Z6406,Z2421,Z2421⟩,⟨(R u124 Z3296 124),(R Z7421 u16 16),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3620,Z7655,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z986 4),(R Z4740 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1860 68),(R Z5474 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2715,(R Z6853 u111 111),Z2715,Z2715⟩⟩,⟨⟨Z328,Z3866,(R Z7839 u64 64),Z328⟩,⟨Z1169,(R Z4850 u78 78),Z1169,Z1169⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5778,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z2893,(R Z7036 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R Z545 u91 91),Z4126,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1358,Z5010,Z1358,Z1358⟩,⟨(R Z2267 u60 60),Z6114,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3086 124),Z7260,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z745,Z4388,Z745,Z745⟩,⟨(R (R Z1601 u91 91) u96 96),Z5226,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2494,Z6486,Z2494,Z2494⟩,⟨Z3357,(R (R Z7443 u16 16) u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3692,Z7699,(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),(R Z4762 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u102 (R Z1973 u101 101) 102),Z5538,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u53 Z2754 53),Z6913,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3935,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1202 32),(R Z4872 u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2157,Z5845,Z2157,Z2157⟩,⟨(R u57 Z2917 57),Z7084,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4198,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1487,Z5046,Z1487,Z1487⟩,⟨(R u109 Z2328 109),Z6214,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3102 124),Z7288,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z811,Z4548,Z811,Z811⟩,⟨Z1712,Z5271,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6622,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3417,(R (R Z7471 u16 16) u111 111),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3495,Z7514,(R u1 Z15 1)⟩,⟨Z903,Z4620,Z903,Z903⟩,⟨Z1797,Z5336,Z1797,Z1797⟩,⟨Z2639,(R Z6716 u16 16),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z207 65),Z3759,(R Z7779 u111 111),(R u65 Z207 65)⟩,⟨Z1115,(R Z4789 u78 78),Z1115,Z1115⟩,⟨(R (R Z2027 u101 101) u111 111),Z5577,(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨(R u53 Z2817 53),(R Z6970 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z436,(R Z4024 u78 78),Z436,Z436⟩,⟨(R u121 Z1271 121),(R Z4922 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2188,Z5982,Z2188,Z2188⟩,⟨(R u57 Z2955 57),(R (R Z7171 u64 64) u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u30 Z662 30),Z4290,(R u30 Z662 30),(R u30 Z662 30)⟩,⟨(R u32 (R u30 Z1516 30) 32),Z5113,(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨Z2386,(R Z6342 u16 16),Z2386,Z2386⟩,⟨Z3242,(R Z7400 u16 16),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3579,(R Z7602 u111 111),(R u65 Z34 65)⟩,⟨(R Z964 u91 91),Z4708,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1831 4),Z5413,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2693,(R Z6785 u16 16),Z2693,Z2693⟩⟩,⟨⟨Z301,Z3806,Z7823,Z301⟩,⟨Z1153,(R (R Z4811 u78 78) u91 91),Z1153,Z1153⟩,⟨Z2064,Z5736,Z2064,Z2064⟩,⟨Z2857,(R Z7015 u64 64),Z2857,Z2857⟩⟩,⟨⟨Z512,Z4084,Z512,Z512⟩,⟨(R Z1335 u94 94),(R Z4960 u91 91),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2235,Z6054,Z2235,Z2235⟩,⟨(R u57 Z3013 57),Z7211,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z728 u16 16),(R Z4346 u91 91),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨Z1565,Z5201,Z1565,Z1565⟩,⟨Z2455,Z6426,Z2455,Z2455⟩,⟨(R u124 Z3307 124),(R Z7426 u16 16),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3639,(R Z7666 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z999 68),(R Z4745 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u102 Z1961 102),(R Z5490 u91 91),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u53 Z2725 53),(R Z6877 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z333,Z3875,Z7844,Z333⟩,⟨Z1176,(R Z4857 u78 78),Z1176,Z1176⟩,⟨(R u121 Z2123 121),Z5785,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2900,(R Z7053 u16 16),Z2900,Z2900⟩⟩,⟨⟨(R u4 Z555 4),Z4150,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1367,Z5017,Z1367,Z1367⟩,⟨Z2273,Z6142,Z2273,Z2273⟩,⟨(R u124 Z3090 124),Z7268,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z754 u111 111),Z4414,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1605 u91 91),Z5231,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2498,Z6510,Z2498,Z2498⟩,⟨Z3375,(R Z7456 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3719,Z7707,(R u68 Z165 68)⟩,⟨(R u117 Z1059 117),(R Z4767 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1977,Z5544,Z1977,Z1977⟩,⟨(R u53 Z2762 53),Z6923,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z3980 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1212,(R Z4884 u78 78),Z1212,Z1212⟩,⟨Z2169,Z5852,Z2169,Z2169⟩,⟨(R u121 Z2930 121),(R Z7117 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z621 u45 45),Z4212,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5053,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R u109 (R Z2346 u101 101) 109) u125 125),(R Z6234 u16 16),(R (R u109 (R Z2346 u101 101) 109) u125 125),(R (R u109 (R Z2346 u101 101) 109) u125 125)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7295 u16 16),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4564,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1737 u38 38),Z5283,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2576,(R Z6642 u111 111),Z2576,Z2576⟩,⟨Z3424,(R Z7475 u16 16),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,Z7567,(R u65 Z22 65)⟩,⟨Z914,Z4660,Z914,Z914⟩,⟨Z1805,Z5369,Z1805,Z1805⟩,⟨Z2649,Z6736,Z2649,Z2649⟩⟩,⟨⟨(R Z225 u101 101),Z3775,(R Z7788 u111 111),(R Z225 u101 101)⟩,⟨(R Z1124 u94 94),(R Z4794 u78 78),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2038,Z5583,Z2038,Z2038⟩,⟨(R u53 Z2821 53),(R Z6981 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z462,(R Z4036 u78 78),Z462,Z462⟩,⟨Z1288,Z4930,Z1288,Z1288⟩,⟨Z2198,Z6002,Z2198,Z2198⟩,⟨(R u124 (R u121 Z2975 121) 124),Z7184,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R u30 Z672 30),Z4296,(R u30 Z672 30),(R u30 Z672 30)⟩,⟨Z1553,Z5161,Z1553,Z1553⟩,⟨Z2407,Z6358,Z2407,Z2407⟩,⟨(R Z3259 u125 125),(R (R Z7408 u16 16) u111 111),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3591,(R Z7617 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z969 u91 91),Z4720,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1837 4),(R Z5427 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2699,(R (R Z6790 u16 16) u111 111),Z2699,Z2699⟩⟩,⟨⟨Z306,Z3828,(R Z7829 u64 64),Z306⟩,⟨Z1157,(R Z4817 u78 78),Z1157,Z1157⟩,⟨(R u102 Z2070 102),Z5748,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z2881 u64 64),Z7023,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z518,Z4106,Z518,Z518⟩,⟨(R Z1339 u94 94),(R Z4965 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2239,Z6074,Z2239,Z2239⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7226 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z732,(R Z4356 u91 91),Z732,Z732⟩,⟨Z1571,(R Z5213 u91 91),Z1571,Z1571⟩,⟨(R Z2475 u64 64),(R Z6446 u64 64),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3335,(R (R Z7431 u16 16) u111 111),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3645,Z7673,(R u4 Z152 4)⟩,⟨(R u68 Z1008 68),(R Z4750 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u102 Z1965 102),(R Z5498 u91 91),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u117 Z2737 117),(R Z6886 u16 16),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3879,(R Z7851 u64 64),(R u4 Z341 4)⟩,⟨Z1180,(R Z4862 u78 78),Z1180,Z1180⟩,⟨Z2136,Z5800,Z2136,Z2136⟩,⟨Z2905,(R Z7073 u16 16),Z2905,Z2905⟩⟩,⟨⟨(R u68 Z574 68),Z4174,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u124 Z1435 124),Z5027,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2279,(R Z6174 u16 16),Z2279,Z2279⟩,⟨(R u124 Z3094 124),Z7279,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z791,Z4516,Z791,Z791⟩,⟨(R u32 (R u30 Z1617 30) 32),Z5261,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨(R Z2502 u111 111),Z6578,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3384,(R (R Z7460 u16 16) u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3725,Z7712,(R u68 Z169 68)⟩,⟨(R u117 Z1067 117),(R Z4773 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1986,Z5550,Z1986,Z1986⟩,⟨(R u117 Z2783 117),(R Z6935 u16 16),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3984 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1224,(R Z4892 u78 78),Z1224,Z1224⟩,⟨Z2175,Z5862,Z2175,Z2175⟩,⟨(R u121 Z2936 121),Z7126,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u109 Z638 109),Z4246,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5066,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2361,(R Z6290 u64 64),Z2361,Z2361⟩,⟨Z3196,(R Z7302 u16 16),Z3196,Z3196⟩⟩,⟨⟨Z859,Z4576,Z859,Z859⟩,⟨Z1746,Z5297,Z1746,Z1746⟩,⟨Z2598,Z6658,Z2598,Z2598⟩,⟨Z3430,(R Z7479 u16 16),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3539,Z7576,(R u65 Z26 65)⟩,⟨Z935,Z4672,Z935,Z935⟩,⟨Z1815,Z5381,Z1815,Z1815⟩,⟨Z2661,Z6752,Z2661,Z2661⟩⟩,⟨⟨(R Z251 u38 38),Z3784,(R (R Z7795 u64 64) u111 111),(R Z251 u38 38)⟩,⟨(R Z1128 u94 94),(R (R Z4799 u78 78) u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2053 u38 38),Z5716,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u117 Z2835 117),(R Z6989 u111 111),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z476,(R Z4048 u78 78),Z476,Z476⟩,⟨(R u30 Z1305 30),Z4938,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2212,(R Z6018 u111 111),Z2212,Z2212⟩,⟨(R u121 Z2979 121),(R Z7191 u16 16),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z718,(R Z4314 u91 91),Z718,Z718⟩,⟨(R u32 Z1557 32),Z5182,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2411,Z6382,Z2411,Z2411⟩,⟨(R u124 Z3291 124),(R Z7414 u16 16),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3613,(R (R Z7631 u64 64) u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z978 4),(R Z4734 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),(R Z5466 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u124 Z2706 124),Z6818,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z321,Z3837,Z7835,Z321⟩,⟨Z1163,(R Z4822 u78 78),Z1163,Z1163⟩,⟨Z2081,Z5757,Z2081,Z2081⟩,⟨(R Z2885 u64 64),(R Z7030 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z540 u91 91),Z4118,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1349,Z5003,Z1349,Z1349⟩,⟨Z2243,(R Z6090 u111 111),Z2243,Z2243⟩,⟨(R u121 Z3039 121),Z7242,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z737,(R Z4368 u91 91),Z737,Z737⟩,⟨Z1594,(R Z5220 u91 91),Z1594,Z1594⟩,⟨(R (R Z2480 u16 16) u64 64),Z6466,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3351,(R Z7438 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3684,(R Z7681 u64 64),(R u4 Z157 4)⟩,⟨(R u68 Z1015 68),(R Z4754 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u102 Z1969 102),(R Z5504 u91 91),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u117 Z2745 117),Z6904,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3883,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1186,(R Z4867 u78 78),Z1186,Z1186⟩,⟨Z2147,Z5812,Z2147,Z2147⟩,⟨Z2909,(R Z7078 u16 16),Z2909,Z2909⟩⟩,⟨⟨(R u68 Z583 68),Z4186,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u30 Z1450 30),Z5040,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u124 Z2284 124),Z6198,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 Z3098 124),(R Z7284 u111 111),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z4536,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u65 Z1689 65),Z5266,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2506,Z6606,Z2506,Z2506⟩,⟨Z3390,(R (R Z7465 u16 16) u111 111),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3732,(R Z7727 u111 111),(R u68 Z173 68)⟩,⟨(R u30 Z1087 30),(R Z4778 u78 78),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2001,Z5557,Z2001,Z2001⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z6941 u16 16),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z3990 u78 78) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1232 u96 96),(R Z4897 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2180,Z5871,Z2180,Z2180⟩,⟨(R u121 Z2943 121),(R Z7144 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4256 u91 91),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u30 Z1508 30),Z5081,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R (R Z2372 u38 38) u45 45),(R Z6306 u16 16),(R (R Z2372 u38 38) u45 45),(R (R Z2372 u38 38) u45 45)⟩,⟨(R (R Z3208 u94 94) u125 125),(R (R Z7306 u16 16) u64 64),(R (R Z3208 u94 94) u125 125),(R (R Z3208 u94 94) u125 125)⟩⟩,⟨⟨Z887,Z4588,Z887,Z887⟩,⟨Z1762,Z5312,Z1762,Z1762⟩,⟨Z2607,(R Z6678 u111 111),Z2607,Z2607⟩,⟨Z3446,(R Z7484 u16 16),Z3446,Z3446⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40133 ok40133)
