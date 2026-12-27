import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s41216 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2089087) (lf 1044959921408114758) (lf 90117)) (node (lf 10846892702916925472774) (lf 1106040) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 140749837828256) (lf 17046683732) (lf 140749837828256) (lf 140749837828256)) (node (lf 15101321431) (lf 123152013983828) (lf 15101321431) (lf 15101321431))) (node (node (lf 1253521) (lf 3277083) (lf 140747018305550) (lf 1253521)) (node (lf 97318390292621) (lf 918836587491065914) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980235) (lf 963864884029325356) (lf 13758980235) (lf 13758980235)) (node (lf 9076843046387410583718) (lf 1144052852273938532) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14026940557) (lf 3260743) (lf 8191183119025716002848) (lf 14026940557)) (node (lf 8855234388183685070992) (lf 1135024762902249558) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948557) (lf 1035923579860729902) (lf 16174948557) (lf 16174948557)) (node (lf 8389500973) (lf 1130525562193559572) (lf 8389500973) (lf 8389500973))) (node (node (lf 12550627475) (lf 3391859) (lf 1153042462697816112) (lf 12550627475)) (node (lf 1405189058262794264) (lf 112161729380396) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 8120868937) (lf 981886981401952314) (lf 8120868937) (lf 8120868937)) (node (lf 2007251) (lf 91266109374502) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1138823) (lf 17249067249) (lf 140754334498910) (lf 1138823)) (node (lf 3825541159) (lf 94566926155820) (lf 3825541159) (lf 3825541159)) (node (lf 55531042054213) (lf 15033204832) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332555735073) (lf 138546787582036) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 10403029131) (lf 3227943) (lf 1153009475469443092) (lf 10403029131)) (node (lf 34637904994343) (lf 112156897542151) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939109294114947084) (lf 9371927868729675431980) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807751456828358694338600) (lf 1022407284762116108) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10403111059) (lf 3490133) (lf 8191345248612301635616) (lf 10403111059)) (node (lf 33538930286643) (lf 123152013983751) (lf 33538930286643) (lf 33538930286643)) (node (lf 5839167571) (lf 981883680853753908) (lf 5839167571) (lf 5839167571)) (node (lf 17114734831) (lf 140752723296278) (lf 17114734831) (lf 17114734831))) (node (node (lf 14832279693) (lf 3441021) (lf 140750776483900) (lf 14832279693)) (node (lf 34638576050203) (lf 119858445107246) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357961242) (lf 981896874993287244) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121131093) (lf 1022431476434206768) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1220741) (lf 3178761) (lf 1153012773467504652) (lf 1220741)) (node (lf 15637815465) (lf 918829990421299246) (lf 15637815465) (lf 15637815465)) (node (lf 15503794375) (lf 138554572243056) (lf 15503794375) (lf 15503794375)) (node (lf 9445746397716005126304) (lf 1135024762164019286) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 11610988683) (lf 3473717) (lf 1153006177068728342) (lf 11610988683)) (node (lf 131403519221903) (lf 119855827861588) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854107422429315212) (lf 8264952088618760306734) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007727) (lf 1022398488803180558) (lf 1007727) (lf 1007727))) (node (node (lf 1237015) (lf 3162463) (lf 8117450188125295378468) (lf 1237015)) (node (lf 134702591025301) (lf 131950321729636) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241820741) (lf 1080962874132430900) (lf 6241820741) (lf 6241820741)) (node (lf 13577312605488242360368) (lf 1022408385615937568) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1319057) (lf 12080685108) (lf 1153049060707205182) (lf 1319057)) (node (lf 68723570810925) (lf 12080578612) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555817045) (lf 9371927886321861476428) (lf 53332555817045) (lf 53332555817045)) (node (lf 7986798679) (lf 104460248924220) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 335877) (lf 3326223) (lf 8559964868217642598414) (lf 335877)) (node (lf 12550758563) (lf 98964972666932) (lf 12550758563) (lf 12550758563)) (node (lf 7047094345) (lf 9297969755648862617644) (lf 7047094345) (lf 7047094345)) (node (lf 107598678076773038304280612) (lf 9372081016405773746266) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1140973581) (lf 3277117) (lf 1153018271965249562) (lf 1140973581)) (node (lf 11215841098488869093392) (lf 131950455947348) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1071978771065159878) (lf 1008901980485746734) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1958059) (lf 1044959917650018318) (lf 1958059) (lf 1958059))) (node (node (lf 3825475609) (lf 3457383) (lf 1153030367398641702) (lf 3825475609)) (node (lf 12819161239) (lf 1144040758250029158) (lf 12819161239) (lf 12819161239)) (node (lf 118211661586583) (lf 9371864826031473524794) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445818464107209818288) (lf 140752723378208) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 55528357437477) (lf 14630821978) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325167) (lf 119860458373196) (lf 17114325167) (lf 17114325167)) (node (lf 14832853197) (lf 1144026463994839116) (lf 14832853197) (lf 14832853197)) (node (lf 2089211) (lf 17181728828) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 155655) (lf 14093884496544902529086) (lf 1022439175163199568) (lf 155655)) (node (lf 10847144907794593103878) (lf 16912539772) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5033746499) (lf 126458199326806) (lf 5033746499) (lf 5033746499)) (node (lf 17114587355) (lf 1135030259721961556) (lf 17114587355) (lf 17114587355))) (node (node (lf 1646745) (lf 3277089) (lf 1153029266276384782) (lf 1646745)) (node (lf 130304007577741) (lf 1035930177937129530) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698504387) (lf 1080958476085788716) (lf 14698504387) (lf 14698504387)) (node (lf 66527500755045) (lf 1135033558257041510) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1204243) (lf 3440973) (lf 990879885126238240) (lf 1204243)) (node (lf 3959840803) (lf 119855693725786) (lf 3959840803) (lf 3959840803)) (node (lf 16175079633) (lf 9372080992216517935150) (lf 16175079633) (lf 16175079633)) (node (lf 16175177901) (lf 720658410395402262) (lf 16175177901) (lf 16175177901))) (node (node (lf 14698373275) (lf 3539315) (lf 140749836877880) (lf 14698373275)) (node (lf 12416622745) (lf 123156845821996) (lf 12416622745) (lf 12416622745)) (node (lf 12691900401952093700120) (lf 1008908579166224442) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 2023635) (lf 1022431475763118118) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1204363) (lf 17249050849) (lf 1152999579327774732) (lf 1204363)) (node (lf 7046766629) (lf 1035922479140667399) (lf 7046766629) (lf 7046766629)) (node (lf 97926681115941660810297348) (lf 138553498501216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345490653) (lf 981902374564741206) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 11476787339) (lf 3440941) (lf 1153012774004375572) (lf 11476787339)) (node (lf 34637770711055) (lf 1080976069681348684) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082829) (lf 9371954890327439704108) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789404841) (lf 76972458213388) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14161240211) (lf 3277145) (lf 1153012775078117412) (lf 14161240211)) (node (lf 33538930286629) (lf 1035951068658057312) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107619411) (lf 98964100251700) (lf 6107619411) (lf 6107619411)) (node (lf 1958119) (lf 1022413882771505178) (lf 1958119) (lf 1958119))) (node (node (lf 120957017735308) (lf 3359103) (lf 140751447654460) (lf 120957017735308)) (node (lf 94905178124558541550600218) (lf 131953073193006) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610379350227) (lf 1080976068271833164) (lf 122610379350227) (lf 122610379350227)) (node (lf 8389566517) (lf 140752723509296) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 122887) (lf 3293449) (lf 828739301277106188) (lf 122887)) (node (lf 3959791659) (lf 95666437914670) (lf 3959791659) (lf 3959791659)) (node (lf 127008023044291) (lf 139654889193596) (lf 127008023044291) (lf 127008023044291)) (node (lf 827491) (lf 1008926171352268890) (lf 827491) (lf 827491))) (node (node (lf 13758505101) (lf 3227961) (lf 1153012774138593302) (lf 13758505101)) (node (lf 7010555477762724118670) (lf 123154362794068) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027415695) (lf 837765193840148526) (lf 14027415695) (lf 14027415695)) (node (lf 811051) (lf 1022405085873045518) (lf 811051) (lf 811051))) (node (node (lf 1252047976952643590) (lf 3375457) (lf 1153043561404153892) (lf 1252047976952643590)) (node (lf 1098979476296319124) (lf 8053882887) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 102762974726246480931749908) (lf 1035926878395613236) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507191877809) (lf 124805307662368) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2617548835) (lf 12482723847) (lf 1153042464845299792) (lf 2617548835)) (node (lf 1423205656064065580) (lf 12482936890) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 68725718605909) (lf 9298167931624653324364) (lf 68725718605909) (lf 68725718605909)) (node (lf 16577781975) (lf 124807857881148) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 335897) (lf 3277077) (lf 8560009904213916385294) (lf 335897)) (node (lf 26941055131661) (lf 1008905281503756340) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638012103) (lf 8264979109117012951084) (lf 15638012103) (lf 15638012103)) (node (lf 61029942616103) (lf 8855473106447699329120) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 2214731789) (lf 3547567) (lf 140747823611930) (lf 2214731789)) (node (lf 11216124826914660876304) (lf 138547525812308) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1071978771065127054) (lf 1144009971320127534) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2056363) (lf 1022405086275698708) (lf 2056363) (lf 2056363))) (node (node (lf 10805780631) (lf 3342697) (lf 1153022671488221232) (lf 10805780631)) (node (lf 855785096216887446) (lf 138547525812344) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 999917328870719638) (lf 102261292957754) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 958547) (lf 1022418281489170468) (lf 958547) (lf 958547))) (node (node (lf 88255274378863047984037892) (lf 15033475168) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819243169) (lf 131955086458956) (lf 12819243169) (lf 12819243169)) (node (lf 16980386013) (lf 1035945568885194836) (lf 16980386013) (lf 16980386013)) (node (lf 68727329366109) (lf 1130517868430622782) (lf 68727329366109) (lf 68727329366109))))) (node (node (node (node (lf 286731) (lf 141304358756543) (lf 140754334384208) (lf 286731)) (node (lf 11745419427) (lf 17046757502) (lf 11745419427) (lf 11745419427)) (node (lf 14161584323) (lf 139652339056726) (lf 14161584323) (lf 14161584323)) (node (lf 6510338141) (lf 8053882964) (lf 6510338141) (lf 6510338141))) (node (node (lf 1006739467) (lf 3178789) (lf 1153042460416114702) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 1135009369000722439) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 42336231399437) (lf 963864884968865836) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454243881) (lf 1144052852273938552) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5570207763) (lf 3211601) (lf 8117423164328507850784) (lf 5570207763)) (node (lf 12148170915) (lf 1080983766262743130) (lf 12148170915) (lf 12148170915)) (node (lf 132505178579145) (lf 837768494790950964) (lf 132505178579145) (lf 132505178579145)) (node (lf 1957999) (lf 82470016352278) (lf 1957999) (lf 1957999))) (node (node (lf 10805797005) (lf 3424633) (lf 1153035866164822072) (lf 10805797005)) (node (lf 12416622745) (lf 11543707692) (lf 12416622745) (lf 12416622745)) (node (lf 52233044189267) (lf 1080966172667314234) (lf 52233044189267) (lf 52233044189267)) (node (lf 2056371) (lf 140748629237798) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1597587) (lf 3195139) (lf 1153006176397639692) (lf 1597587)) (node (lf 11342766245) (lf 94566053412871) (lf 11342766245) (lf 11342766245)) (node (lf 112163408068740) (lf 983140) (lf 112163408068740) (lf 112163408068740)) (node (lf 141302345490593) (lf 1080981565830103126) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 7453250302387237781643) (lf 3457327) (lf 990873288056471572) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 1135019265344110668) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306960662733) (lf 1144008871808630828) (lf 130306960662733) (lf 130306960662733)) (node (lf 128108541313192) (lf 1022425976460066828) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 46732801155093) (lf 3391835) (lf 1153018272636338212) (lf 46732801155093)) (node (lf 93091568025198314593337380) (lf 123154228772960) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134467) (lf 8265123228703135580212) (lf 14430134467) (lf 14430134467)) (node (lf 1958063) (lf 1022431474957811738) (lf 1958063) (lf 1958063))) (node (node (lf 158331889188880) (lf 3473791) (lf 140752387293244) (lf 158331889188880)) (node (lf 1126004372998078634) (lf 102266661453876) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122610245066907) (lf 963882478497087564) (lf 122610245066907) (lf 122610245066907)) (node (lf 16980549813) (lf 1022424879901212728) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1171591) (lf 3244301) (lf 140746884087820) (lf 1171591)) (node (lf 3959775243) (lf 95666572296238) (lf 3959775243) (lf 3959775243)) (node (lf 4899528773) (lf 9371729710346070769708) (lf 4899528773) (lf 4899528773)) (node (lf 1892579) (lf 1080983764853358682) (lf 1892579) (lf 1892579))) (node (node (lf 1215980696489771014) (lf 3359035) (lf 140747555176470) (lf 1215980696489771014)) (node (lf 8781505959783715618958) (lf 9060515924) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966988943) (lf 9371783754641110941742) (lf 14966988943) (lf 14966988943)) (node (lf 1958125) (lf 1022418280012775438) (lf 1958125) (lf 1958125))) (node (node (lf 1253401) (lf 3391845) (lf 8560081975002093977638) (lf 1253401)) (node (lf 12416606375) (lf 1080990363332509798) (lf 12416606375) (lf 12416606375)) (node (lf 6376054855) (lf 9372026952319524274228) (lf 6376054855) (lf 6376054855)) (node (lf 132507057660081) (lf 1022425977802244128) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 87650737709102135901454371) (lf 13691314252) (lf 1153049062854688862) (lf 87650737709102135901454371)) (node (lf 1564859) (lf 12483067962) (lf 1564859) (lf 1564859)) (node (lf 68725987057741) (lf 112158239916108) (lf 68725987057741) (lf 68725987057741)) (node (lf 66528440295481) (lf 120952923586620) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1187975) (lf 3211543) (lf 8117315068041846112270) (lf 1187975)) (node (lf 26941055082509) (lf 98962757812231) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044949476249747652) (lf 918828887621337132) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 108203214782563847118798918) (lf 126451891093604) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5436088337) (lf 3195205) (lf 6789140497428692369440) (lf 5436088337)) (node (lf 11879702673) (lf 139647037456468) (lf 11879702673) (lf 11879702673)) (node (lf 62128917192781) (lf 981880384332185646) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194661) (lf 1022418280415428628) (lf 7584194661) (lf 7584194661))) (node (node (lf 12416458905) (lf 3506539) (lf 8117423173124600873008) (lf 12416458905)) (node (lf 1107989974287171734) (lf 139647037456504) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9076798001593970114710) (lf 1144016568389894202) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974899) (lf 1022425978070679588) (lf 974899) (lf 974899))) (node (node (lf 99517413531813) (lf 1106020) (lf 99517413531813) (lf 99517413531813)) (node (lf 17248493745) (lf 14362001492) (lf 17248493745) (lf 17248493745)) (node (lf 53332690034775) (lf 1144031961552699476) (lf 53332690034775) (lf 53332690034775)) (node (lf 14020088513050138345532) (lf 1022431477776384068) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 548899) (lf 9408965512754617893054) (lf 140752723869788) (lf 548899)) (node (lf 8486285992611741450374) (lf 810742499986800684) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1613893) (lf 131956025983066) (lf 1613893) (lf 1613893)) (node (lf 6510338081) (lf 126451891093588) (lf 6510338081) (lf 6510338081))) (node (node (lf 5033287691) (lf 3309861) (lf 6051252713483388846100) (lf 5033287691)) (node (lf 1433647) (lf 112159246417996) (lf 1433647) (lf 1433647)) (node (lf 51132458639373) (lf 981879283478380588) (lf 51132458639373) (lf 51132458639373)) (node (lf 66527500738633) (lf 1022398488668962828) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10134659219) (lf 3342673) (lf 1153030366995988512) (lf 10134659219)) (node (lf 1466515) (lf 1135026961925505114) (lf 1466515) (lf 1466515)) (node (lf 132506252353737) (lf 918833286741590068) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523735143) (lf 1022431474689376278) (lf 8523735143) (lf 8523735143))) (node (node (lf 14832328845) (lf 3219847) (lf 140750239547452) (lf 14832328845)) (node (lf 33539064487979) (lf 102266258800686) (lf 33539064487979) (lf 33539064487979)) (node (lf 52232909905947) (lf 9372026955618059157562) (lf 52232909905947) (lf 52232909905947)) (node (lf 9224480056518695862450) (lf 96763667513392) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 172037) (lf 3326211) (lf 7231862344203410636812) (lf 172037)) (node (lf 11879653541) (lf 1144008872278605868) (lf 11879653541) (lf 11879653541)) (node (lf 12027736542807803314182) (lf 15436021862) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 141302345375905) (lf 8855473100950141190230) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 9887797105876965343236) (lf 3260721) (lf 8191291198819703324692) (lf 9887797105876965343236)) (node (lf 105015240155303) (lf 1144026464598868044) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132676) (lf 9372026947921477763116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893027) (lf 1130525561656688652) (lf 893027) (lf 893027))) (node (node (lf 10182981059645284720644) (lf 3539291) (lf 882795691481989156) (lf 10182981059645284720644)) (node (lf 101716973740181) (lf 1144037459110920199) (lf 101716973740181) (lf 101716973740181)) (node (lf 981902380672499858) (lf 8855446060660679245876) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 62129454063665) (lf 1044959918455324698) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1297089471455625232) (lf 11543830572) (lf 8117504245614475083838) (lf 1297089471455625232)) (node (lf 9224227823600260169882) (lf 119858847760436) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029609626) (lf 8486484170782192386124) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8121147495) (lf 1130525564609478712) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 57349) (lf 3162383) (lf 1153043559793541132) (lf 57349)) (node (lf 11611234443) (lf 1144009971319816199) (lf 11611234443) (lf 11611234443)) (node (lf 5436416069) (lf 8264952087519248678956) (lf 5436416069) (lf 5436416069)) (node (lf 64328477483077) (lf 1035947769116541018) (lf 64328477483077) (lf 64328477483077))) (node (node (lf 11745239183) (lf 3506491) (lf 8191345243114743496726) (lf 11745239183)) (node (lf 62125695688745) (lf 126452897726548) (lf 62125695688745) (lf 62125695688745)) (node (lf 14966939791) (lf 9298077843139431333934) (lf 14966939791) (lf 14966939791)) (node (lf 1941675) (lf 1022425976594284558) (lf 1941675) (lf 1941675))) (node (node (lf 204823) (lf 3539301) (lf 140748628918310) (lf 204823)) (node (lf 12416508055) (lf 1135033558861054054) (lf 12416508055) (lf 12416508055)) (node (lf 52232641470535) (lf 8043699252721969889338) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303419117745) (lf 1130524463487221792) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12013887651) (lf 1106004) (lf 12013887651) (lf 12013887651)) (node (lf 2089151) (lf 138550948364346) (lf 2089151) (lf 2089151)) (node (lf 123709890977997) (lf 9371981929517390020684) (lf 123709890977997) (lf 123709890977997)) (node (lf 1040507) (lf 138003608223804) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1187973) (lf 3326231) (lf 7305739393590442262542) (lf 1187973)) (node (lf 90673421184014633310388236) (lf 1080962875541815348) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6107521035) (lf 8855355984270085161004) (lf 6107521035) (lf 6107521035)) (node (lf 128108608413863) (lf 1135039055815114852) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11879456911) (lf 3342661) (lf 1153012774809681952) (lf 11879456911)) (node (lf 16174686381) (lf 1035945570965700694) (lf 16174686381) (lf 16174686381)) (node (lf 12396716473473078722576) (lf 8855446057362144362542) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8389501029) (lf 1022425976996937748) (lf 8389501029) (lf 8389501029))) (node (node (lf 1270046982567772170) (lf 3441009) (lf 1153029268558086192) (lf 1270046982567772170)) (node (lf 66524279119897) (lf 1144052852877934716) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120967255) (lf 9371909862027747311674) (lf 8120967255) (lf 8120967255)) (node (lf 111830139851395718072385586) (lf 1044959919126413348) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 810742502000967812) (lf 15436144742) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 140750240546992) (lf 15435874388) (lf 140750240546992) (lf 140750240546992)) (node (lf 1576312652513886294) (lf 1080983764853276756) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 1153060609606975724) (lf 140752723673156) (lf 1153060609606975724) (lf 1153060609606975724)))))) (node (node (node (node (node (lf 155653) (lf 69826975096895) (lf 140752723689542) (lf 155653)) (node (lf 88859811084653856798556166) (lf 16912449541) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1597507) (lf 119861129461846) (lf 1597507) (lf 1597507)) (node (lf 17114603743) (lf 1035951066443415636) (lf 17114603743) (lf 17114603743))) (node (node (lf 1384593) (lf 3178785) (lf 8117423154432903200782) (lf 1384593)) (node (lf 95119232770189) (lf 102263507550266) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663171) (lf 981879282807242796) (lf 1663171) (lf 1663171)) (node (lf 9076870067985174806694) (lf 1080990362460094566) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879587985) (lf 3293511) (lf 1153022670414479392) (lf 11879587985)) (node (lf 1466419) (lf 1144031961552699399) (lf 1466419) (lf 1466419)) (node (lf 14027432081) (lf 1080959576134516782) (lf 14027432081) (lf 14027432081)) (node (lf 7315497005) (lf 1044959918052671508) (lf 7315497005) (lf 7315497005))) (node (node (lf 14698111123) (lf 3424627) (lf 1153043562209460272) (lf 14698111123)) (node (lf 11511308765289616048152) (lf 11543412780) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8120868889) (lf 9298140900131284402234) (lf 8120868889) (lf 8120868889)) (node (lf 2007219) (lf 124805710315558) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1204359) (lf 17249067233) (lf 140753059471464) (lf 1204359)) (node (lf 7046766631) (lf 981879285692973100) (lf 7046766631) (lf 7046766631)) (node (lf 55531042086981) (lf 126458870415456) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510223393) (lf 139646433427540) (lf 6510223393) (lf 6510223393))) (node (node (lf 11476770955) (lf 3309863) (lf 738671706776043540) (lf 11476770955)) (node (lf 26941189316623) (lf 112159246549068) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939107644646129676) (lf 8855446056262632734764) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 108807751488355205487591464) (lf 1022408384273760268) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 12013723795) (lf 3178841) (lf 1153042461624074272) (lf 12013723795)) (node (lf 31339638579237) (lf 123154362826848) (lf 31339638579237) (lf 31339638579237)) (node (lf 6107603027) (lf 1008905279020630068) (lf 6107603027) (lf 6107603027)) (node (lf 1974511) (lf 1022405086678351898) (lf 1974511) (lf 1974511))) (node (node (lf 87971266199692) (lf 3473789) (lf 990906273405468732) (lf 87971266199692)) (node (lf 32439015923739) (lf 123156980039726) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357895706) (lf 1008918473160163404) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121131061) (lf 1022438073504071728) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1351813) (lf 3211529) (lf 8191147079233580695564) (lf 1351813)) (node (lf 15637881001) (lf 95666437783598) (lf 15637881001) (lf 15637881001)) (node (lf 127008023060679) (lf 139654083887216) (lf 127008023060679) (lf 127008023060679)) (node (lf 1153045214564843680) (lf 9372081014206750490710) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 13758472331) (lf 3522869) (lf 8560009908611962896406) (lf 13758472331)) (node (lf 96218744414351) (lf 123151745449989) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898083468) (lf 810743598491795502) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909387) (lf 1022399588314824718) (lf 909387) (lf 909387))) (node (node (lf 1252013892092182534) (lf 3277151) (lf 8560172045895129923620) (lf 1252013892092182534)) (node (lf 134702322458773) (lf 131948912345095) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241820693) (lf 98964100382772) (lf 6241820693) (lf 6241820693)) (node (lf 13577312604388730732592) (lf 1022413883174158368) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1843361) (lf 12080021511) (lf 8560226106682844512324) (lf 1843361)) (node (lf 1423171021246464044) (lf 138550545711156) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332555817037) (lf 8486511192379956658252) (lf 53332555817037) (lf 53332555817037)) (node (lf 17114783975) (lf 107758783856700) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 204817) (lf 3178773) (lf 1153003977508569102) (lf 204817)) (node (lf 12550758539) (lf 98961684070407) (lf 12550758539) (lf 12550758539)) (node (lf 860233) (lf 9371756731943835041836) (lf 860233) (lf 860233)) (node (lf 107598678076771388835266596) (lf 1035951066443448416) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 2214731791) (lf 3309885) (lf 1153022670011826202) (lf 2214731791)) (node (lf 91882494582086001678942224) (lf 8926462036) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 999913480043151502) (lf 1080959575597416494) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1859787) (lf 140752723230734) (lf 1859787) (lf 1859787))) (node (node (lf 270361) (lf 3178857) (lf 1153035864956862502) (lf 270361)) (node (lf 16577454247) (lf 1135039056553410672) (lf 16577454247) (lf 16577454247)) (node (lf 122609976533143) (lf 963872580610719802) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445818464106941382832) (lf 140754333990944) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 55528894308389) (lf 14630469639) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819308721) (lf 123158993305676) (lf 12819308721) (lf 12819308721)) (node (lf 16980353243) (lf 9372081008709192351820) (lf 16980353243) (lf 16980353243)) (node (lf 2056411) (lf 17181925436) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 286727) (lf 14093884496544902398014) (lf 1130525566220091472) (lf 286727)) (node (lf 127004935774371) (lf 17046683653) (lf 127004935774371) (lf 127004935774371)) (node (lf 97322144410151951708749891) (lf 131955757547606) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 17114587351) (lf 1144037459110920276) (lf 17114587351) (lf 17114587351))) (node (node (lf 1646761) (lf 3326241) (lf 8560181040999756775438) (lf 1646761)) (node (lf 130303739076749) (lf 1080966174076698682) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698504331) (lf 94566053740588) (lf 14698504331) (lf 14698504331)) (node (lf 57731273498697) (lf 1144040757646000230) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1543675923) (lf 3457357) (lf 999887084515196960) (lf 1543675923)) (node (lf 3959840787) (lf 119855827943514) (lf 3959840787) (lf 3959840787)) (node (lf 15101206673) (lf 837768492375031860) (lf 15101206673) (lf 15101206673)) (node (lf 16980484301) (lf 1022405086409916438) (lf 16980484301) (lf 16980484301))) (node (node (lf 120409073868939) (lf 3252619) (lf 1153025970560024632) (lf 120409073868939)) (node (lf 1515689) (lf 11543543852) (lf 1515689) (lf 1515689)) (node (lf 12691900407449786056728) (lf 9298167921729048674362) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 2023603) (lf 1022438072832983078) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1335435) (lf 17248952545) (lf 666609714691473420) (lf 1335435)) (node (lf 3825606697) (lf 1080958477495304236) (lf 3825606697) (lf 3825606697)) (node (lf 97926681115943860034904068) (lf 139653010145376) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123710025212065) (lf 9371927891819419615318) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 13624270987) (lf 3457325) (lf 1153018271562596372) (lf 13624270987)) (node (lf 61027123585063) (lf 112159112495180) (lf 61027123585063) (lf 61027123585063)) (node (lf 121509793849485) (lf 1035922479141126188) (lf 121509793849485) (lf 121509793849485)) (node (lf 131957033582792) (lf 124803965485068) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 7748434236364146507923) (lf 3293529) (lf 6789194542823244169252) (lf 7748434236364146507923)) (node (lf 33538930286613) (lf 1080987063388209157) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107586627) (lf 1135006070466052148) (lf 6107586627) (lf 6107586627)) (node (lf 16040911023) (lf 84669039607834) (lf 16040911023) (lf 16040911023))) (node (node (lf 120956615032972) (lf 3383707) (lf 999920069864292412) (lf 120956615032972)) (node (lf 94905178115550791936065562) (lf 11677925422) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610379350219) (lf 112158239785036) (lf 122610379350219) (lf 122610379350219)) (node (lf 7852564565) (lf 140754334122032) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 188423) (lf 3326217) (lf 1153022669072302092) (lf 188423)) (node (lf 3959808043) (lf 1080959577006932014) (lf 3959808043) (lf 3959808043)) (node (lf 15503909063) (lf 8264925065921484406828) (lf 15503909063) (lf 15503909063)) (node (lf 843875) (lf 9298167939321234718810) (lf 843875) (lf 843875))) (node (node (lf 13758734477) (lf 3277113) (lf 1153018271696814102) (lf 13758734477)) (node (lf 8781505959783715651750) (lf 6711574533) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966988999) (lf 7896044228741662457902) (lf 14966988999) (lf 14966988999)) (node (lf 1007659) (lf 1022407284896333838) (lf 1007659) (lf 1007659))) (node (node (lf 14429659287) (lf 3408225) (lf 1153049058962374692) (lf 14429659287)) (node (lf 9002839869819446395028) (lf 9060679780) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 9298194940028278063156) (lf 1761367) (lf 1761367)) (node (lf 132507057856721) (lf 1022421579755667488) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2885984291) (lf 12483354682) (lf 1153043564356943952) (lf 2885984291)) (node (lf 1564735) (lf 117660227125306) (lf 1564735) (lf 1564735)) (node (lf 68725718605901) (lf 9371954907919625748556) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023655) (lf 114355853721660) (lf 2023655) (lf 2023655)))) (node (node (node (lf 598041) (lf 3293461) (lf 1153009475066789902) (lf 598041)) (node (lf 33538124898341) (lf 1008905279020367879) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027399365) (lf 837764095402262572) (lf 14027399365) (lf 14027399365)) (node (lf 65427989127239) (lf 9371981940512506298464) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 3288473613) (lf 3359043) (lf 1153025968546758682) (lf 3288473613)) (node (lf 11879702701) (lf 139646433132549) (lf 11879702701) (lf 11879702701)) (node (lf 1071978770662473870) (lf 963865985822670894) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1663147) (lf 1022407285298987028) (lf 1663147) (lf 1663147))) (node (node (lf 12416393367) (lf 3359083) (lf 990888681219260464) (lf 12416393367)) (node (lf 1107989974287270054) (lf 139646433427461) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1108007568553951382) (lf 1080966172667183162) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 958515) (lf 90166597746724) (lf 958515) (lf 958515))) (node (node (lf 88255274414891845003001860) (lf 15033171975) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17248542897) (lf 13691191372) (lf 17248542897) (lf 17248542897)) (node (lf 16980353229) (lf 1080981565829988436) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347548) (lf 1044959920871243838) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 548875) (lf 9445881521099734106334) (lf 1022439175968505948) (lf 548875)) (node (lf 127005338427555) (lf 783720902088310828) (lf 127005338427555) (lf 127005338427555)) (node (lf 14161600707) (lf 123159932829786) (lf 14161600707) (lf 14161600707)) (node (lf 53332690051153) (lf 138546787418196) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 1812045835) (lf 3195173) (lf 1153043559927758862) (lf 1812045835)) (node (lf 1062946280693907596) (lf 1144016568860000314) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 51132727140421) (lf 963864886311043116) (lf 51132727140421) (lf 51132727140421)) (node (lf 66528037642341) (lf 16845135932) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812127763) (lf 3244369) (lf 1153025968949411872) (lf 1812127763)) (node (lf 12148170899) (lf 1080983766396960858) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353741) (lf 9371783757939645825076) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584211047) (lf 124804636573718) (lf 7584211047) (lf 7584211047))) (node (node (lf 14832378011) (lf 3449251) (lf 1153042463234687032) (lf 14832378011)) (node (lf 1531963) (lf 138550008840236) (lf 1531963) (lf 1531963)) (node (lf 52233044189259) (lf 102262635266106) (lf 52233044189259) (lf 52233044189259)) (node (lf 1859795) (lf 140752723427366) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1597603) (lf 3227907) (lf 720652910220017676) (lf 1597603)) (node (lf 11879653543) (lf 1135001673023848492) (lf 11879653543) (lf 11879653543)) (node (lf 112163609419908) (lf 16912449636) (lf 112163609419908) (lf 112163609419908)) (node (lf 141302345474257) (lf 117655798054998) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1155085) (lf 3178801) (lf 1044916484390223892) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 1144026463994478597) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510062301325) (lf 8855473077860397006892) (lf 121510062301325) (lf 121510062301325)) (node (lf 1080992019110232232) (lf 1022431474018287628) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10182836929063844724740) (lf 3440987) (lf 828752495416639524) (lf 10182836929063844724740)) (node (lf 93091568025198314593337364) (lf 123154362990688) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 981883682867068980) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 1130517866014703642) (lf 1974385) (lf 1974385))) (node (node (lf 1297089471455625232) (lf 3506559) (lf 140753058463804) (lf 1297089471455625232)) (node (lf 1126004372998078618) (lf 112162266251316) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610245001371) (lf 9371909871923351961676) (lf 122610245001371) (lf 122610245001371)) (node (lf 16913440948) (lf 1022425979412856888) (lf 16913440948) (lf 16913440948)))) (node (node (node (lf 1237127) (lf 3260685) (lf 1153025967607234572) (lf 1237127)) (node (lf 11745468587) (lf 1135002772535476270) (lf 11745468587) (lf 11745468587)) (node (lf 5436416071) (lf 7527082324569524437036) (lf 5436416071) (lf 5436416071)) (node (lf 1859779) (lf 119854821310554) (lf 1859779) (lf 1859779))) (node (node (lf 9961448974183116652550) (lf 3391803) (lf 1153025968278323222) (lf 9961448974183116652550)) (node (lf 8781505959233624260750) (lf 126450682986501) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040730767) (lf 918829987132964910) (lf 16040730767) (lf 16040730767)) (node (lf 1941731) (lf 78071969841166) (lf 1941731) (lf 1941731))) (node (node (lf 1677910037) (lf 3424613) (lf 1153018272770555942) (lf 1677910037)) (node (lf 12416606359) (lf 1080990363466727526) (lf 12416606359) (lf 12416606359)) (node (lf 7986733143) (lf 1144013269855305780) (lf 7986733143) (lf 7986733143)) (node (lf 141303419314385) (lf 1022431475360464928) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11208532131) (lf 688133) (lf 11208532131) (lf 11208532131)) (node (lf 12819325103) (lf 126456320278586) (lf 12819325103) (lf 12819325103)) (node (lf 68725718556749) (lf 1144026463994675276) (lf 68725718556749) (lf 68725718556749)) (node (lf 8121032761) (lf 124809334456380) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1253511) (lf 3227927) (lf 1153012773601722382) (lf 1253511)) (node (lf 33538393350157) (lf 1035926879268028468) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663051) (lf 8043699245025388494892) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798886) (lf 1135033558256894052) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5436219409) (lf 3227973) (lf 738678303845810208) (lf 5436219409)) (node (lf 16174686383) (lf 981902375571374166) (lf 16174686383) (lf 16174686383)) (node (lf 62127843418129) (lf 9298140893534214635566) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389533805) (lf 81370504724500) (lf 8389533805) (lf 8389533805))) (node (node (lf 1269787) (lf 3285391) (lf 1153025970023153712) (lf 1269787)) (node (lf 1107989973884518550) (lf 1144052852273938437) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6510272597) (lf 8265105217603160948794) (lf 6510272597) (lf 6510272597)) (node (lf 811091) (lf 1022431475628900388) (lf 811091) (lf 811091))) (node (node (lf 6641602578041397330052) (lf 15435874309) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17248493729) (lf 14630469716) (lf 17248493729) (lf 17248493729)) (node (lf 69825498701915) (lf 1008926169741606996) (lf 69825498701915) (lf 69825498701915)) (node (lf 114852565098911132447113276) (lf 1022438074846249028) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304359002353) (lf 140754334482524) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 837764097616855084) (lf 1384489) (lf 1384489)) (node (lf 55530505150531) (lf 14630715482) (lf 55530505150531) (lf 55530505150531)) (node (lf 53332689952801) (lf 1144040757645852756) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 2885902347) (lf 3326245) (lf 6789122476433113088020) (lf 2885902347)) (node (lf 26941189349415) (lf 963882479503720524) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551661581) (lf 8855419034664868462636) (lf 59928551661581) (lf 59928551661581)) (node (lf 66527500738601) (lf 1022399588180606988) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403094675) (lf 3375445) (lf 8117504229121800667168) (lf 10403094675)) (node (lf 12550824099) (lf 1144034161046044762) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353681) (lf 918833288083767348) (lf 132506252353681) (lf 132506252353681)) (node (lf 7449927727) (lf 1022438071759241238) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805747853) (lf 3375485) (lf 990899676335603772) (lf 10805747853)) (node (lf 33539064487963) (lf 112161863598126) (lf 33539064487963) (lf 33539064487963)) (node (lf 52232909840411) (lf 1144016568390189114) (lf 52232909840411) (lf 52232909840411)) (node (lf 2007157) (lf 124806381404208) (lf 2007157) (lf 2007157)))) (node (node (node (lf 303109) (lf 3416479) (lf 7674584201973245181964) (lf 303109)) (node (lf 12416524453) (lf 1144008871808172039) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821732469624815622) (lf 138553901154406) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1153045214564942032) (lf 1035945570093285462) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 81000834017446539126980612) (lf 3309873) (lf 1153042460818767892) (lf 81000834017446539126980612)) (node (lf 97318524477583) (lf 117656670355540) (lf 97318524477583) (lf 97318524477583)) (node (lf 8117504253868195217548) (lf 1135001672419835948) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 893003) (lf 1044959917515800588) (lf 893003) (lf 893003))) (node (node (lf 12147925139) (lf 3195229) (lf 990882084149493796) (lf 12147925139)) (node (lf 99517816152213) (lf 126452763508836) (lf 99517816152213) (lf 99517816152213)) (node (lf 5704933445) (lf 9298167918430513791028) (lf 5704933445) (lf 5704933445)) (node (lf 13577312605488510992464) (lf 140752723329050) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1297089471455625232) (lf 11678031918) (lf 1153035866567475262) (lf 1297089471455625232)) (node (lf 33539064504365) (lf 123157382692916) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224362949183415074970) (lf 8855419052257054507084) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8121147479) (lf 1044959920468590648) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 139271) (lf 3211535) (lf 1153049057351761932) (lf 139271)) (node (lf 11745452195) (lf 1144009971924451374) (lf 11745452195) (lf 11745452195)) (node (lf 598085) (lf 810742497637990444) (lf 598085) (lf 598085)) (node (lf 57731139018789) (lf 9371981937213971415130) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11745222795) (lf 3522875) (lf 1153042460952985622) (lf 11745222795)) (node (lf 62125695688721) (lf 131948912214021) (lf 62125695688721) (lf 62125695688721)) (node (lf 14966907023) (lf 9371864819434403758126) (lf 14966907023) (lf 14966907023)) (node (lf 1958115) (lf 1022431474152505358) (lf 1958115) (lf 1958115))) (node (node (lf 2214797333) (lf 3359079) (lf 8117423167627042734118) (lf 2214797333)) (node (lf 16577405079) (lf 1135033558995271782) (lf 16577405079) (lf 16577405079)) (node (lf 65427317907527) (lf 8265060181606887161914) (lf 65427317907527) (lf 65427317907527)) (node (lf 9445818464107210014928) (lf 1022439171941974048) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 8338730055520019054755) (lf 14362386518) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17114325167) (lf 139650460008506) (lf 17114325167) (lf 17114325167)) (node (lf 139103322218715) (lf 1080976068808933452) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007707) (lf 127550328954940) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1253509) (lf 3162395) (lf 1153022669206519822) (lf 1253509)) (node (lf 90673421238059478307651596) (lf 98964972961844) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679563) (lf 918828890037256236) (lf 1679563) (lf 1679563)) (node (lf 9076870068535266394310) (lf 1144046255204073572) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14026940559) (lf 3162439) (lf 1153018272367902752) (lf 14026940559)) (node (lf 132503030833297) (lf 1035945571099918422) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553901350691461164236816) (lf 95665565499438) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7315693645) (lf 1022431474555158548) (lf 7315693645) (lf 7315693645))) (node (node (lf 1270064574753816586) (lf 3457393) (lf 8560181059691454447664) (lf 1270064574753816586)) (node (lf 1405154423310975000) (lf 95669054717996) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6510256201) (lf 8265123232001670463546) (lf 6510256201) (lf 6510256201)) (node (lf 2023669) (lf 140752723410980) (lf 2023669) (lf 2023669))) (node (node (lf 810742502202318980) (lf 16107217008) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 140750240546976) (lf 16107044948) (lf 140750240546976) (lf 140750240546976)) (node (lf 1576329145255452758) (lf 119854821228628) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 1153060609606975708) (lf 1022431477910601798) (lf 1153060609606975708) (lf 1153060609606975708)))))) (node (node (node (node (node (lf 548869) (lf 69826438225983) (lf 1022438075651555408) (lf 548869)) (node (lf 10847144904496058220550) (lf 16912523388) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 4765294659) (lf 123159664394326) (lf 4765294659) (lf 4765294659)) (node (lf 14967070935) (lf 1080987063388209236) (lf 14967070935) (lf 14967070935))) (node (node (lf 1646737) (lf 3211553) (lf 1153025967741452302) (lf 1646737)) (node (lf 97318390243469) (lf 981886982274367546) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794251) (lf 1008900880974118956) (lf 1794251) (lf 1794251)) (node (lf 1908841) (lf 9298240003512342544486) (lf 1908841) (lf 1908841))) (node (node (lf 14027071633) (lf 3342663) (lf 882793492458733600) (lf 14027071633)) (node (lf 3959857203) (lf 1144031962157006934) (lf 3959857203) (lf 3959857203)) (node (lf 15101206729) (lf 1135002771931463726) (lf 15101206729) (lf 15101206729)) (node (lf 16980517101) (lf 140752723279892) (lf 16980517101) (lf 16980517101))) (node (node (lf 12550627467) (lf 3473779) (lf 1153049059767681072) (lf 12550627467)) (node (lf 1515701) (lf 117659287601196) (lf 1515701) (lf 1515701)) (node (lf 8120967193) (lf 9371927876426256826426) (lf 8120967193) (lf 8120967193)) (node (lf 2056439) (lf 1022424878693253158) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335431) (lf 141304224686305) (lf 5903597691702104670220) (lf 1335431)) (node (lf 3288670245) (lf 94566926286892) (lf 3288670245) (lf 3288670245)) (node (lf 97926090784102505085681668) (lf 131956428636256) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12986944728738600452128) (lf 1144052852273938516) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 13624254603) (lf 3326247) (lf 8560027921910960783380) (lf 13624254603)) (node (lf 34637904994319) (lf 1035940073407561804) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939109294114897932) (lf 1008900882584829996) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108807751488355205353373736) (lf 1022413881831981068) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14161207443) (lf 3211609) (lf 1153043561135718432) (lf 14161207443)) (node (lf 31339638579221) (lf 1035951068523839584) (lf 31339638579221) (lf 31339638579221)) (node (lf 5704933443) (lf 98962758074420) (lf 5704933443) (lf 5704933443)) (node (lf 16175194287) (lf 1022407285701640218) (lf 16175194287) (lf 16175194287))) (node (node (lf 990879889287708812) (lf 3506557) (lf 999913472794427452) (lf 990879889287708812)) (node (lf 94905178124558541550665770) (lf 11677761582) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584816600607743361050) (lf 112156897607756) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8389566565) (lf 1022439173015715888) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1613957) (lf 3227913) (lf 8560081960708442816524) (lf 1613957)) (node (lf 1400875) (lf 963865986829303854) (lf 1400875) (lf 1400875)) (node (lf 14430036163) (lf 16912449656) (lf 14430036163) (lf 14430036163)) (node (lf 1153045214430625952) (lf 1008926170010091610) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 112711552835723) (lf 3178809) (lf 1153009475603660822) (lf 112711552835723)) (node (lf 105015105904783) (lf 123154228576340) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027415751) (lf 9297969756748374245422) (lf 14027415751) (lf 14027415751)) (node (lf 909355) (lf 1022401787338113038) (lf 909355) (lf 909355))) (node (node (lf 10256777027746147745798) (lf 3318163) (lf 1153029267752779812) (lf 10256777027746147745798)) (node (lf 828761849185206420) (lf 131950455947364) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 5704818709) (lf 1144013269855141940) (lf 5704818709) (lf 5704818709)) (node (lf 132507192074417) (lf 1022418281220735008) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 15100813465) (lf 12080701492) (lf 1153035867104346182) (lf 15100813465)) (node (lf 1423205656064114740) (lf 139650057355316) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 68725987057755) (lf 8855446073854818779212) (lf 68725987057755) (lf 68725987057755)) (node (lf 17114783959) (lf 124807723647036) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 335889) (lf 3195157) (lf 1153006176531857422) (lf 335889)) (node (lf 6862972516324592599178) (lf 98965106884660) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490512069) (lf 7527109346167288709164) (lf 13490512069) (lf 13490512069)) (node (lf 1892455) (lf 1080987063388242016) (lf 1892455) (lf 1892455))) (node (node (lf 3288473615) (lf 3309887) (lf 855768595756974106) (lf 3288473615)) (node (lf 11216124826914795126800) (lf 8053751815) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1071971074081079438) (lf 95665565368366) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1859755) (lf 140754333843470) (lf 1859755) (lf 1859755))) (node (node (lf 466969) (lf 3260777) (lf 1153049059096592422) (lf 466969)) (node (lf 16577454231) (lf 1144046255673950320) (lf 16577454231) (lf 16577454231)) (node (lf 135804116066455) (lf 981886979388637242) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445818463007429755056) (lf 1022408385884373028) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 55528894341157) (lf 14630838362) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819308705) (lf 13691027532) (lf 12819308705) (lf 12819308705)) (node (lf 139103322218701) (lf 981902372551442516) (lf 139103322218701) (lf 139103322218701)) (node (lf 2056379) (lf 1022424880303865918) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 548871) (lf 14093884496544365527102) (lf 1044959922079203408) (lf 548871)) (node (lf 11745435815) (lf 17046741118) (lf 11745435815) (lf 11745435815)) (node (lf 13356277955) (lf 14362280022) (lf 13356277955) (lf 13356277955)) (node (lf 1144037465621479638) (lf 126450683117652) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 7379454317793767374980) (lf 3359011) (lf 1153030365788028942) (lf 7379454317793767374980)) (node (lf 792728653582860428) (lf 102263507845178) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1679437) (lf 1135001672419541036) (lf 1679437) (lf 1679437)) (node (lf 57731273498665) (lf 9372081023002843512934) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1812111379) (lf 3490125) (lf 140748226265120) (lf 1812111379)) (node (lf 1482931) (lf 1035947769988956250) (lf 1482931) (lf 1482931)) (node (lf 16174948497) (lf 8264979113515059462196) (lf 16174948497) (lf 16174948497)) (node (lf 16980484269) (lf 1022407285433204758) (lf 16980484269) (lf 16980484269))) (node (node (lf 981886983751221386) (lf 3375481) (lf 1153030368606601272) (lf 981886983751221386)) (node (lf 1515673) (lf 126455380754476) (lf 1515673) (lf 1515673)) (node (lf 12691900407449651839000) (lf 9371954898024021098554) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 2056419) (lf 1022439172344627238) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1597579) (lf 1157564759124345056) (lf 1153002877862707212) (lf 1597579)) (node (lf 7046832169) (lf 1080958476085460999) (lf 7046832169) (lf 7046832169)) (node (lf 918844288368394372) (lf 15435874404) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 141302345490641) (lf 1008923970986836054) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 11476885643) (lf 3522861) (lf 1153022669609173012) (lf 11476885643)) (node (lf 61026049777679) (lf 112159246712908) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510062301381) (lf 1080958476085919788) (lf 121510062301381) (lf 121510062301381)) (node (lf 131957033582760) (lf 1022421578413490188) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1220629) (lf 3342681) (lf 8191147092427720228900) (lf 1220629)) (node (lf 31339638464533) (lf 1080987064797626464) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107586579) (lf 1144013269855010868) (lf 6107586579) (lf 6107586579)) (node (lf 2089199) (lf 124804905009178) (lf 2089199) (lf 2089199))) (node (node (lf 120957017686156) (lf 3408255) (lf 1044956066809086012) (lf 120957017686156)) (node (lf 94905178124557991190806554) (lf 138550143057966) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610379350171) (lf 1135019264605585484) (lf 122610379350171) (lf 122610379350171)) (node (lf 7852564533) (lf 101161714024504) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 319495) (lf 3178765) (lf 855760899175579660) (lf 319495)) (node (lf 3154468875) (lf 95666438078510) (lf 3154468875) (lf 3154468875)) (node (lf 8486466154191170060422) (lf 783720901215895596) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811075) (lf 9371954915616207143002) (lf 811075) (lf 811075))) (node (node (lf 7527046280383705464964) (lf 3309881) (lf 1153022669743390742) (lf 7527046280383705464964)) (node (lf 8781442908838841073806) (lf 8926298196) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027382927) (lf 8043618181331607306286) (lf 14027382927) (lf 14027382927)) (node (lf 614443) (lf 1022408384407977998) (lf 614443) (lf 614443))) (node (node (lf 14429642899) (lf 3514795) (lf 6789194543922755797030) (lf 14429642899)) (node (lf 1098977826827436180) (lf 138547525812324) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6376054867) (lf 9371981916323250487348) (lf 6376054867) (lf 6376054867)) (node (lf 132507057856689) (lf 1022424878290599968) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3422855203) (lf 13690830853) (lf 1153043565162250332) (lf 3422855203)) (node (lf 69823216705583) (lf 119859250413626) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332555767885) (lf 1035940071327170636) (lf 53332555767885) (lf 53332555767885)) (node (lf 2023639) (lf 124808529051708) (lf 2023639) (lf 2023639)))) (node (node (node (lf 598057) (lf 3326229) (lf 7305649321597894688782) (lf 598057)) (node (lf 24741897609229) (lf 1008905281637974068) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012101) (lf 837764096744439852) (lf 15638012101) (lf 15638012101)) (node (lf 65427989127207) (lf 9372081019704308629600) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 5435957261) (lf 3490115) (lf 1153035864151556122) (lf 5435957261)) (node (lf 132503030849709) (lf 139646903238740) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712209) (lf 9371909855430677545006) (lf 1712209) (lf 1712209)) (node (lf 9224444023323630321834) (lf 1022408384810631188) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805780629) (lf 3391851) (lf 1044931877553012784) (lf 10805780629)) (node (lf 1107989974287270038) (lf 139646903238776) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1108003719927611542) (lf 102262635135034) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 974947) (lf 124805576097828) (lf 974947) (lf 974947))) (node (node (lf 88255274414894044227608580) (lf 15033491552) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17248542881) (lf 138552156323916) (lf 17248542881) (lf 17248542881)) (node (lf 1135030266232520908) (lf 117655797940308) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 14020088513050675347516) (lf 140750239850558) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 286739) (lf 9445881521099734106302) (lf 1130525567025397852) (lf 286739)) (node (lf 15503515811) (lf 810742499852582956) (lf 15503515811) (lf 15503515811)) (node (lf 14161633475) (lf 14630551642) (lf 14161633475) (lf 14161633475)) (node (lf 53332690051105) (lf 139646433263700) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 2885787659) (lf 3227941) (lf 1153049057485979662) (lf 2885787659)) (node (lf 1062944631225090188) (lf 112159112200268) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388872717) (lf 9371909854331165917228) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454227529) (lf 127558583541864) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3422740499) (lf 3260753) (lf 7674728328156437577760) (lf 3422740499)) (node (lf 1532083) (lf 119855693889626) (lf 1532083) (lf 1532083)) (node (lf 123709085556881) (lf 918833285667848244) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523751535) (lf 1022424877619511318) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403094669) (lf 3473785) (lf 1153043562746331192) (lf 10403094669)) (node (lf 34638710399027) (lf 139649520484396) (lf 34638710399027) (lf 34638710399027)) (node (lf 52233044189211) (lf 1144016568390025274) (lf 52233044189211) (lf 52233044189211)) (node (lf 1859763) (lf 140754334040102) (lf 1859763) (lf 1859763)))) (node (node (node (lf 7158066364012550996100) (lf 3260675) (lf 7674566187574735667212) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 1135001672419213319) (lf 12416524455) (lf 12416524455)) (node (lf 1630279) (lf 17046683748) (lf 1630279) (lf 1630279)) (node (lf 123709890896033) (lf 1135024762163855446) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 42334217707533) (lf 3211569) (lf 140747420958740) (lf 42334217707533)) (node (lf 97318524510375) (lf 1144026464464650316) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306155323533) (lf 1035922480349102124) (lf 130306155323533) (lf 130306155323533)) (node (lf 131957033337000) (lf 1022438071088152588) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 10182981044251920580612) (lf 3473755) (lf 8560118002699601379364) (lf 10182981044251920580612)) (node (lf 93091568025196665124454420) (lf 1135030260460388448) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698569923) (lf 9371927873127721943092) (lf 14698569923) (lf 14698569923)) (node (lf 62129856913489) (lf 1022438072027676698) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 158336117121048) (lf 117656804573189) (lf 1153029269497610302) (lf 158336117121048)) (node (lf 1126004372998013082) (lf 12080283700) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224371956933029675210) (lf 8265123241897275113548) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023543) (lf 1022431476971077688) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1368199) (lf 3293453) (lf 1153035863212032012) (lf 1368199)) (node (lf 11611234467) (lf 1135002771930857479) (lf 11611234467) (lf 11611234467)) (node (lf 598087) (lf 810742496564248620) (lf 598087) (lf 598087)) (node (lf 1859747) (lf 1144034160576069722) (lf 1859747) (lf 1859747))) (node (node (lf 1215997189231337478) (lf 3440955) (lf 1153030366324899862) (lf 1215997189231337478)) (node (lf 1450033) (lf 126452763508820) (lf 1450033) (lf 1450033)) (node (lf 14966939847) (lf 8265060175009817395246) (lf 14966939847) (lf 14966939847)) (node (lf 2056429) (lf 124804099702798) (lf 2056429) (lf 2056429))) (node (node (lf 2214797335) (lf 3457381) (lf 8560118003799113007142) (lf 2214797335)) (node (lf 12819308711) (lf 126452763656294) (lf 12819308711) (lf 12819308711)) (node (lf 6376054807) (lf 9372080995515052818484) (lf 6376054807) (lf 6376054807)) (node (lf 141303419314353) (lf 1130517866417356832) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11476967587) (lf 1089620) (lf 11476967587) (lf 11476967587)) (node (lf 17114325179) (lf 131953878499386) (lf 17114325179) (lf 17114325179)) (node (lf 12839366271999406669900) (lf 8855473095452583051340) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 13872496543863466164280) (lf 122052435230780) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1384583) (lf 3277079) (lf 8117360104038119899150) (lf 1384583)) (node (lf 33538124849165) (lf 1035926877187244039) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107537483) (lf 8265060173910305767468) (lf 6107537483) (lf 6107537483)) (node (lf 108203214782563297027211302) (lf 1144040757645852772) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9731956877) (lf 3260741) (lf 1153011675298037792) (lf 9731956877)) (node (lf 11879686313) (lf 117656670470230) (lf 11879686313) (lf 11879686313)) (node (lf 12396644407632368042000) (lf 9371927869829187059758) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7584194637) (lf 124804502355988) (lf 7584194637) (lf 7584194637))) (node (node (lf 50031738707987) (lf 3375473) (lf 7305793455477668479024) (lf 50031738707987)) (node (lf 1515577) (lf 1144052852743716988) (lf 1515577) (lf 1515577)) (node (lf 8120885333) (lf 963872582892437562) (lf 8120885333) (lf 8120885333)) (node (lf 811059) (lf 1022438072698765348) (lf 811059) (lf 811059))) (node (node (lf 774711505958748292) (lf 15436128358) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 17248428193) (lf 15033172052) (lf 17248428193) (lf 17248428193)) (node (lf 69825498701911) (lf 119853479051348) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224719069) (lf 1022439174357893188) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1138821) (lf 141304359002337) (lf 1044959923018727518) (lf 1138821)) (node (lf 2751782949) (lf 837764092583575559) (lf 2751782949) (lf 2751782949)) (node (lf 55531042021443) (lf 138553095848026) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510321745) (lf 131949449314388) (lf 6510321745) (lf 6510321745))) (node (node (lf 5033385995) (lf 3162407) (lf 720657308266528788) (lf 5033385995)) (node (lf 34637904994347) (lf 1008918475643289676) (lf 34637904994347) (lf 34637904994347)) (node (lf 100344827939109294114947140) (lf 981879284820557868) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528037642281) (lf 1022401787203895308) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12013707411) (lf 3424597) (lf 8191291205416773091360) (lf 12013707411)) (node (lf 12550824083) (lf 1144034161180262490) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609772716176) (lf 9371864822732938641460) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8523735087) (lf 1022439171270885398) (lf 8523735087) (lf 8523735087))) (node (node (lf 14832378005) (lf 3391869) (lf 1044942872669356092) (lf 14832378005)) (node (lf 34638576115755) (lf 11677630510) (lf 34638576115755) (lf 34638576115755)) (node (lf 50033349713947) (lf 9372080998813587701818) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389599349) (lf 1022424879364341808) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 565253) (lf 3514795) (lf 8191093036038052151308) (lf 565253)) (node (lf 15637749925) (lf 810743599364210734) (lf 15637749925) (lf 15637749925)) (node (lf 12027736550504451858438) (lf 139653412798566) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1013431976714698912) (lf 1080981566367072342) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 9887797121270128132100) (lf 3375413) (lf 1153043560330412052) (lf 9887797121270128132100)) (node (lf 131403519221927) (lf 117656804573268) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707800064226900869260) (lf 1144008871808794668) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 892971) (lf 140752723214348) (lf 892971) (lf 892971))) (node (node (lf 12147957909) (lf 3244381) (lf 140748494700580) (lf 12147957909)) (node (lf 101716973625493) (lf 126450683117575) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704933397) (lf 9371954894725486215220) (lf 5704933397) (lf 5704933397)) (node (lf 13577312605488510992432) (lf 1022407286104293408) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1319065) (lf 11678048302) (lf 1153042463637340222) (lf 1319065)) (node (lf 68723570860085) (lf 126455917625396) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956382669815962) (lf 981896877006602316) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8523800679) (lf 140752723574840) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 204807) (lf 3244303) (lf 1153002877996924942) (lf 204807)) (node (lf 12550791339) (lf 837768495663366196) (lf 12550791339) (lf 12550791339)) (node (lf 7047028805) (lf 8486313016404165951532) (lf 7047028805) (lf 7047028805)) (node (lf 64328208785445) (lf 9372026973210245202010) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 783705509597364358) (lf 3195197) (lf 1153009475872096282) (lf 783705509597364358)) (node (lf 62125695672361) (lf 131950321729620) (lf 62125695672361) (lf 62125695672361)) (node (lf 16040648847) (lf 963865983540953134) (lf 16040648847) (lf 16040648847)) (node (lf 2056431) (lf 1022438071222370318) (lf 2056431) (lf 2056431))) (node (node (lf 3825410069) (lf 3408231) (lf 1153025969352065062) (lf 3825410069)) (node (lf 12819259543) (lf 1144040757645852677) (lf 12819259543) (lf 12819259543)) (node (lf 52232641372183) (lf 918836585276473402) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445818464107210014896) (lf 1130525562998865952) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1351717) (lf 14362402902) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 13690896460) (lf 12819325103) (lf 12819325103)) (node (lf 15101305051) (lf 9372026965513663807564) (lf 15101305051) (lf 15101305051)) (node (lf 1007675) (lf 127558583386172) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1384581) (lf 3195163) (lf 855761998687207438) (lf 1384581)) (node (lf 90673421238057828838834188) (lf 1135006070465789959) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980291) (lf 9298077842039919706156) (lf 13758980291) (lf 13758980291)) (node (lf 9076870068535266394278) (lf 138546787582052) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10805715085) (lf 3211591) (lf 828750296393383968) (lf 10805715085)) (node (lf 16174686377) (lf 1080981567373705302) (lf 16174686377) (lf 16174686377)) (node (lf 14027432137) (lf 1135002771931299886) (lf 14027432137) (lf 14027432137)) (node (lf 7315693613) (lf 1022438071625023508) (lf 7315693613) (lf 7315693613))) (node (node (lf 1270064576834265106) (lf 3482023) (lf 1153030368069730352) (lf 1270064576834265106)) (node (lf 1405189058262892568) (lf 98967589650476) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 8120967253) (lf 981886980059775034) (lf 8120967253) (lf 8120967253)) (node (lf 2056437) (lf 1022413883576811558) (lf 2056437) (lf 2056437))) (node (node (lf 1368103) (lf 16107233392) (lf 1368103) (lf 1368103)) (node (lf 140750240481440) (lf 983124) (lf 140750240481440) (lf 140750240481440)) (node (lf 123710025195735) (lf 1135026961187029076) (lf 123710025195735) (lf 123710025195735)) (node (lf 1153060609606910172) (lf 1022438074980466758) (lf 1153060609606910172) (lf 1153060609606910172)))))) (node (node (node (node (node (lf 90119) (lf 14093884496544902529118) (lf 1130524466708447312) (lf 90119)) (node (lf 10847144907794660253702) (lf 16912449543) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5033730115) (lf 14362116182) (lf 5033730115) (lf 5033730115)) (node (lf 140202699612375) (lf 123153356161108) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1384601) (lf 3244321) (lf 7305793436785970806798) (lf 1384601)) (node (lf 130304007577765) (lf 102263507681338) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663115) (lf 1035922479140995116) (lf 1663115) (lf 1663115)) (node (lf 62129454243941) (lf 9372026979807314968678) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14027202705) (lf 3375437) (lf 936836688792485920) (lf 14027202705)) (node (lf 3557187619) (lf 1008926172358901850) (lf 3557187619) (lf 3557187619)) (node (lf 16174948553) (lf 1144009971320422446) (lf 16174948553) (lf 16174948553)) (node (lf 16175177933) (lf 1022401787874983958) (lf 16175177933) (lf 16175177933))) (node (node (lf 14698111115) (lf 3506547) (lf 990893079265771576) (lf 14698111115)) (node (lf 12416622761) (lf 119858310889516) (lf 12416622761) (lf 12416622761)) (node (lf 12691792315561036808216) (lf 8855446063959214129210) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 2023651) (lf 1022425978204897318) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1597575) (lf 17249050865) (lf 7674485122781442850828) (lf 1597575)) (node (lf 3825541157) (lf 1035922481221517356) (lf 3825541157) (lf 3825541157)) (node (lf 97926681079912863791333380) (lf 15033368672) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025212113) (lf 981902373222563926) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 10403045515) (lf 3375405) (lf 1153011674492731412) (lf 10403045515)) (node (lf 25841409253391) (lf 1035940073541779532) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082885) (lf 9298167914032467279916) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789404873) (lf 1022418279878557708) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12013756563) (lf 3227993) (lf 1153049058693939232) (lf 12013756563)) (node (lf 29140480991253) (lf 1035951066443415559) (lf 29140480991253) (lf 29140480991253)) (node (lf 5704933395) (lf 1080962874132299828) (lf 5704933395) (lf 5704933395)) (node (lf 17114718439) (lf 1022408385213284378) (lf 17114718439) (lf 17114718439))) (node (node (lf 120957017735316) (lf 3539325) (lf 1044949469739221052) (lf 120957017735316)) (node (lf 94905178124558541550665754) (lf 126455514972206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825607806998102042) (lf 1035940071327039564) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389566549) (lf 1044959919931719728) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1105927) (lf 3260681) (lf 1153018271025725452) (lf 1105927)) (node (lf 3154485291) (lf 981880385338818606) (lf 3154485291) (lf 3154485291)) (node (lf 15503777987) (lf 17046683768) (lf 15503777987) (lf 15503777987)) (node (lf 1859683) (lf 8855446081551400173658) (lf 1859683) (lf 1859683))) (node (node (lf 11611021453) (lf 3211577) (lf 1153011674626949142) (lf 11611021453)) (node (lf 105015105872015) (lf 123151745449991) (lf 105015105872015) (lf 105015105872015)) (node (lf 14966989003) (lf 9371756733043346669614) (lf 14966989003) (lf 14966989003)) (node (lf 811083) (lf 720654012348891150) (lf 811083) (lf 811083))) (node (node (lf 1252047977019793414) (lf 3342687) (lf 1153030367264423972) (lf 1252047977019793414)) (node (lf 1098979476296319140) (lf 8926462052) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 51132995510293) (lf 8855473082258443518004) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303419363505) (lf 87967574491168) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1335331) (lf 12483338298) (lf 8191345275000580702288) (lf 1335331)) (node (lf 1423205656064114732) (lf 112162668904506) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 51133398294605) (lf 1008918474770874444) (lf 51133398294605) (lf 51133398294605)) (node (lf 2089207) (lf 108858295500860) (lf 2089207) (lf 2089207)))) (node (node (node (lf 598033) (lf 3227925) (lf 7674566188674247294990) (lf 598033)) (node (lf 1417261) (lf 981883683739484212) (lf 1417261) (lf 1417261)) (node (lf 14027399367) (lf 837764094328520748) (lf 14027399367) (lf 14027399367)) (node (lf 65428391796839) (lf 1144037459110953056) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 5435957263) (lf 3350935) (lf 990876586591354906) (lf 5435957263)) (node (lf 11216124826914795094032) (lf 9060679764) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1071978771065159822) (lf 1135002771931168814) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2056395) (lf 1022399588717477908) (lf 2056395) (lf 2056395))) (node (node (lf 10268893333) (lf 3309929) (lf 8560118009296671146032) (lf 10268893333)) (node (lf 16577257623) (lf 1144046255808168048) (lf 16577257623) (lf 16577257623)) (node (lf 1108007568553951430) (lf 1008908577555513402) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 974965) (lf 1022413883442593828) (lf 974965) (lf 974965))) (node (node (lf 88253503491431971867082756) (lf 15033171973) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17248542905) (lf 126457528238156) (lf 17248542905) (lf 17248542905)) (node (lf 15101305037) (lf 117654455763028) (lf 15101305037) (lf 15101305037)) (node (lf 2072701) (lf 1022431477373730878) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 155659) (lf 115457101795695841518534718) (lf 140752723771472) (lf 155659)) (node (lf 15503532199) (lf 17046683655) (lf 15503532199) (lf 15503532199)) (node (lf 13624713411) (lf 138552827412566) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 131948912345172) (lf 1843297) (lf 1843297))) (node (node (lf 1138699) (lf 3457315) (lf 1153035863346249742) (lf 1138699)) (node (lf 1062946280693907620) (lf 1135009369000722437) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 51132458688581) (lf 1144008871808499756) (lf 51132458688581) (lf 51132458688581)) (node (lf 66528037642343) (lf 9372081028500401651824) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3422724115) (lf 3178833) (lf 7674701306558673305632) (lf 3422724115)) (node (lf 12550840499) (lf 1035947770123173978) (lf 12550840499) (lf 12550840499)) (node (lf 123709085556937) (lf 837768493448773684) (lf 123709085556937) (lf 123709085556937)) (node (lf 15906480301) (lf 1022413882503069718) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805797013) (lf 3408249) (lf 8191291218610912624696) (lf 10805797013)) (node (lf 12416622761) (lf 131952938975276) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 1035930175722520634) (lf 1794139) (lf 1794139)) (node (lf 2056403) (lf 1044959919260631078) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1335443) (lf 3162371) (lf 1153003977374351372) (lf 1335443)) (node (lf 7046897705) (lf 94566926450732) (lf 7046897705) (lf 7046897705)) (node (lf 109964384813188) (lf 16107044964) (lf 109964384813188) (lf 109964384813188)) (node (lf 123710025113761) (lf 1035945568885309526) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 13624369291) (lf 3359023) (lf 882786895388966932) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 1135019265209892940) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724033677) (lf 94566053871660) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080992019110232232) (lf 1022424876948422668) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 46732801122323) (lf 3359067) (lf 8560081973902582349860) (lf 46732801122323)) (node (lf 33538661720085) (lf 1080987063388209159) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698602707) (lf 963869284357554228) (lf 14698602707) (lf 14698602707)) (node (lf 17114718383) (lf 1022424877887946778) (lf 17114718383) (lf 17114718383))) (node (node (lf 1318945) (lf 3441023) (lf 140752253059132) (lf 1318945)) (node (lf 105015911211163) (lf 139649654702126) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733373595) (lf 1144026463994544204) (lf 121510733373595) (lf 121510733373595)) (node (lf 7852433461) (lf 124806918275128) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 581639) (lf 3195149) (lf 1044912086343712780) (lf 581639)) (node (lf 3959775267) (lf 95665565057031) (lf 3959775267) (lf 3959775267)) (node (lf 1646665) (lf 9297942734051098345516) (lf 1646665) (lf 1646665)) (node (lf 811043) (lf 1035947767908565082) (lf 811043) (lf 811043))) (node (node (lf 1171471) (lf 3326265) (lf 855766396733718550) (lf 1171471)) (node (lf 8781505959783715651726) (lf 6711574535) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040845521) (lf 837765196256067630) (lf 16040845521) (lf 16040845521)) (node (lf 109412288176133264657432618) (lf 1022413881966198798) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 963853893275631750) (lf 3375461) (lf 8117360117232259432486) (lf 963853893275631750)) (node (lf 1098979476296204436) (lf 139646903238756) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 5839151175) (lf 1080962874669400116) (lf 5839151175) (lf 5839151175)) (node (lf 141303419347121) (lf 891800693793931296) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3422871587) (lf 13691297868) (lf 1153049062720471132) (lf 3422871587)) (node (lf 174830805049390) (lf 123157785346106) (lf 174830805049390) (lf 174830805049390)) (node (lf 68725987057749) (lf 1080976068271964236) (lf 68725987057749) (lf 68725987057749)) (node (lf 8121147497) (lf 138002668585020) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 79791760605869320014184452) (lf 3162391) (lf 1153011674090078222) (lf 79791760605869320014184452)) (node (lf 33538393350181) (lf 98964972798004) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638077641) (lf 9371783753541599313964) (lf 15638077641) (lf 15638077641)) (node (lf 57731273252903) (lf 1080990361923141732) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3288604689) (lf 3178821) (lf 1153049058291286042) (lf 3288604689)) (node (lf 11879702697) (lf 139646433132551) (lf 11879702697) (lf 11879702697)) (node (lf 62127843418185) (lf 8265123225404600696878) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941613) (lf 1022413882368851988) (lf 1941613) (lf 1941613))) (node (node (lf 12416393365) (lf 3457387) (lf 140749300006960) (lf 12416393365)) (node (lf 1107986675349635222) (lf 139646433427463) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1108007568553853078) (lf 1135009369000935482) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 974931) (lf 1022424878559035428) (lf 974931) (lf 974931))) (node (node (lf 99517413499043) (lf 1089636) (lf 99517413499043) (lf 99517413499043)) (node (lf 12416589985) (lf 139651667968076) (lf 12416589985) (lf 12416589985)) (node (lf 1826911) (lf 1135024762163740756) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675216444) (lf 1022425980218163268) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 548883) (lf 9445881521099197104318) (lf 1044959922884509788) (lf 548883)) (node (lf 15503581351) (lf 810742494416699399) (lf 15503581351) (lf 15503581351)) (node (lf 8338874188302428700867) (lf 126458467762266) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338129) (lf 1080990361923141716) (lf 6510338129) (lf 6510338129))) (node (node (lf 1812062219) (lf 3260709) (lf 1153003977911222292) (lf 1812062219)) (node (lf 1062946280693858444) (lf 112155823800327) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 51132727140365) (lf 8265123224305089069100) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129454227497) (lf 1022395190134030348) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3422773267) (lf 3293521) (lf 1153029267484344352) (lf 3422773267)) (node (lf 1466531) (lf 119855828107354) (lf 1466531) (lf 1466531)) (node (lf 132505178579089) (lf 8265060178308352278580) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584210991) (lf 1022425977131155478) (lf 7584210991) (lf 7584210991))) (node (node (lf 14832328853) (lf 3187075) (lf 1153049060304551992) (lf 14832328853)) (node (lf 34638710399003) (lf 98967723868206) (lf 34638710399003) (lf 34638710399003)) (node (lf 51133398212635) (lf 9298239979323086733370) (lf 51133398212635) (lf 51133398212635)) (node (lf 1728691) (lf 1022418282294476848) (lf 1728691) (lf 1728691)))) (node (node (node (lf 106501) (lf 3293443) (lf 1153009474932572172) (lf 106501)) (node (lf 15637749927) (lf 1144008871808172037) (lf 15637749927) (lf 15637749927)) (node (lf 12027664485213765386246) (lf 131956831289446) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 141302345474209) (lf 1144031961552814166) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 9887652990688889487364) (lf 3244337) (lf 1153025968144105492) (lf 9887652990688889487364)) (node (lf 97318524510351) (lf 1144026463994478599) (lf 97318524510351) (lf 97318524510351)) (node (lf 121509793800333) (lf 9371981911925203976236) (lf 121509793800333) (lf 121509793800333)) (node (lf 909421) (lf 1022439170599796748) (lf 909421) (lf 909421))) (node (node (lf 83418980840614172431630340) (lf 3490139) (lf 1153022670682914852) (lf 83418980840614172431630340)) (node (lf 101716973740197) (lf 1144037459580928096) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569875) (lf 1008905279289163828) (lf 14698569875) (lf 14698569875)) (node (lf 62129722499121) (lf 1130525562596212762) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 158336117121040) (lf 11543814188) (lf 1153030369009254462) (lf 158336117121040)) (node (lf 1126002723126591642) (lf 117659824472116) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956933029675162) (lf 981896875664425036) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523817079) (lf 1022438074040942648) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1630343) (lf 3326221) (lf 1153042460281896972) (lf 1630343)) (node (lf 12550774955) (lf 1135002772669693998) (lf 12550774955) (lf 12550774955)) (node (lf 7047028807) (lf 8043591158634331406380) (lf 7047028807) (lf 7047028807)) (node (lf 59930430971941) (lf 8855473103149164445786) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1215997189164187654) (lf 3473723) (lf 1153035863883120662) (lf 1215997189164187654)) (node (lf 62125695688749) (lf 126450682986503) (lf 62125695688749) (lf 62125695688749)) (node (lf 13624729743) (lf 918829989548884014) (lf 13624729743) (lf 13624729743)) (node (lf 1941707) (lf 1022424877082640398) (lf 1941707) (lf 1941707))) (node (node (lf 3825410071) (lf 3506533) (lf 1153022670817132582) (lf 3825410071)) (node (lf 12819308695) (lf 126452897874022) (lf 12819308695) (lf 12819308695)) (node (lf 5839052823) (lf 918836584202731578) (lf 5839052823) (lf 5839052823)) (node (lf 132506789224625) (lf 1022438072430329888) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11476983971) (lf 688135) (lf 11476983971) (lf 11476983971)) (node (lf 1564847) (lf 12483231802) (lf 1564847) (lf 1564847)) (node (lf 12839492374438441812044) (lf 1035940072535146572) (lf 12839492374438441812044) (lf 12839492374438441812044)) (node (lf 1024123) (lf 124809468690492) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1646727) (lf 3293463) (lf 1153018271159943182) (lf 1646727)) (node (lf 90673421238059478307651620) (lf 1035926879402246196) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107521091) (lf 918828888695078956) (lf 6107521091) (lf 6107521091)) (node (lf 131407277777063) (lf 131949449314404) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10805715087) (lf 3293509) (lf 8560036935707285307424) (lf 10805715087)) (node (lf 11879686289) (lf 117656804687958) (lf 11879686289) (lf 11879686289)) (node (lf 12396716465226405969936) (lf 1008901980754280494) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7584194605) (lf 1022424877485293588) (lf 7584194605) (lf 7584194605))) (node (node (lf 50031738707979) (lf 3408241) (lf 8560172052492199690288) (lf 50031738707979)) (node (lf 66524279119913) (lf 1144052852273938439) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510272585) (lf 9298122885732774887482) (lf 6510272585) (lf 6510272585)) (node (lf 679987) (lf 1022439172210409508) (lf 679987) (lf 679987))) (node (node (lf 810740302977712260) (lf 15435874311) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 104465954111648) (lf 819284) (lf 104465954111648) (lf 104465954111648)) (node (lf 69825364451415) (lf 1035947767908483156) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445872513900345131228) (lf 1044959921273897028) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1204357) (lf 17249067261) (lf 140752723886174) (lf 1204357)) (node (lf 3288670247) (lf 918828890909671468) (lf 3288670247) (lf 3288670247)) (node (lf 55530505183301) (lf 139652607492186) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510321697) (lf 1144046255204073556) (lf 6510321697) (lf 6510321697))) (node (node (lf 9597722763) (lf 3211559) (lf 8191075026037589147668) (lf 9597722763)) (node (lf 26941189349391) (lf 112159112331340) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344237589254090412032012) (lf 9298140892434703007788) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807456308923179341512744) (lf 1022405085738827788) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14161191059) (lf 3473749) (lf 1153035864554209312) (lf 14161191059)) (node (lf 1482805) (lf 123154228609120) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 963869282075836468) (lf 1728595) (lf 1728595)) (node (lf 16175194343) (lf 1044959918186889238) (lf 16175194343) (lf 16175194343))) (node (node (lf 14832377997) (lf 3416479) (lf 140750642249788) (lf 14832377997)) (node (lf 34638576115739) (lf 117659421818926) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584825608357357961290) (lf 963882476215369804) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8121131109) (lf 1022425978875985968) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1155205) (lf 3383707) (lf 1153011673955860492) (lf 1155205)) (node (lf 12416589993) (lf 837765197128482862) (lf 12416589993) (lf 12416589993)) (node (lf 14430052551) (lf 16107110512) (lf 14430052551) (lf 14430052551)) (node (lf 1153045214564941984) (lf 9372026971011221946454) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 9887797121270329483268) (lf 3424565) (lf 1153049057888632852) (lf 9887797121270329483268)) (node (lf 105015240155279) (lf 119855693643860) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898132620) (lf 9372080991117006307372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909411) (lf 140754333827084) (lf 909411) (lf 909411))) (node (node (lf 810731505810817156) (lf 3342685) (lf 1153025969217847332) (lf 810731505810817156)) (node (lf 134702591025317) (lf 126452897726564) (lf 134702591025317) (lf 134702591025317)) (node (lf 46734814781461) (lf 1035926877187637300) (lf 46734814781461) (lf 46734814781461)) (node (lf 13577312605488510795824) (lf 747685505717813280) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 15100813465) (lf 12080021509) (lf 1153043563148984382) (lf 15100813465)) (node (lf 68723570860077) (lf 131953475846196) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810525) (lf 9298140910026889052236) (lf 1810525) (lf 1810525)) (node (lf 8523800663) (lf 140754334187576) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 335879) (lf 3260687) (lf 675618013457858574) (lf 335879)) (node (lf 11745452171) (lf 918833288956182580) (lf 11745452171) (lf 11745452171)) (node (lf 663625) (lf 810742498980167724) (lf 663625) (lf 663625)) (node (lf 107598678076773038304280644) (lf 1144034160576233562) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1187857) (lf 3244349) (lf 1153011674895384602) (lf 1187857)) (node (lf 62125695672337) (lf 131948912214023) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040845455) (lf 981880382318870574) (lf 16040845455) (lf 16040845455)) (node (lf 1958091) (lf 1022439170734014478) (lf 1958091) (lf 1958091))) (node (node (lf 204821) (lf 3424615) (lf 1153029267886997542) (lf 204821)) (node (lf 12013854871) (lf 1144040757645852679) (lf 12013854871) (lf 12013854871)) (node (lf 122609976631447) (lf 918836586618650682) (lf 122609976631447) (lf 122609976631447)) (node (lf 8892402629997261095088) (lf 1044959918857977888) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 55528894275619) (lf 14630469637) (lf 55528894275619) (lf 55528894275619)) (node (lf 140200551866543) (lf 117661435084876) (lf 140200551866543) (lf 140200551866543)) (node (lf 139103053766861) (lf 1135019264605880396) (lf 139103053766861) (lf 139103053766861)) (node (lf 2072827) (lf 17180680252) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1646725) (lf 3244315) (lf 990869989521588238) (lf 1646725)) (node (lf 97318390292645) (lf 1144013270325116980) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698520779) (lf 9371864818334892130348) (lf 14698520779) (lf 14698520779)) (node (lf 8781695141208057757862) (lf 139646433427556) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11879456909) (lf 3227975) (lf 7674674284960909033504) (lf 11879456909)) (node (lf 16174686353) (lf 117655797940229) (lf 16174686353) (lf 16174686353)) (node (lf 15101206733) (lf 1144009971320258606) (lf 15101206733) (lf 15101206733)) (node (lf 8389501005) (lf 1022439171136667668) (lf 8389501005) (lf 8389501005))) (node (node (lf 1270064576834265098) (lf 3359091) (lf 1153035865627951152) (lf 1270064576834265098)) (node (lf 11511308765289616048152) (lf 102266124582956) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510256153) (lf 8855419042361449857082) (lf 6510256153) (lf 6510256153)) (node (lf 2007267) (lf 1022418281623388198) (lf 2007267) (lf 2007267))) (node (node (lf 56628003282983) (lf 1089656) (lf 56628003282983) (lf 56628003282983)) (node (lf 1153025970560958624) (lf 16912449620) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 15101321435) (lf 1144034160575987796) (lf 15101321435) (lf 15101321435)) (node (lf 1139548161054703836) (lf 1022439174492110918) (lf 1139548161054703836) (lf 1139548161054703836)))))))
set_option maxRecDepth 524288 in
private def p41216 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cbe037930b017d4cb61e8836aa28b108c8a2532b8e422052994c7230a121d6a993c71f0cf9495692a849ca64b1c94179875ca6471724948532192fa255242cc049132e2164068531f8e3219c2422c98b108a01ba445c9190366239c445531d89f24b8e971806ea637254c4c989a0a63305ac04642b985720862979c92310df265c4374a8982e24bca4c0c99f13021de253bca89077a29da98bc545108f211c037531583664be697c8872a43f2494432c99910c9372e2e58dca909f213c90f82e898d30ef4634531398c64c461de8c6ea61f116c2c6530d80de02dc985d2f510854c2644381baa60f17149834db59be6174c6da53078b9617246d14dc9821605126dfcdbf260e37242e38e08a60f17042e18dac9b7f392c6df85cd1bf94c160d89241a482213a28dc51b01194c0e029805506e54c063d689839326260c3bc49279316249a97fc88325fb265c42c52fb8366249c97cc98b110d4bde48892f59332213a979c10301194bc6028805709c94bbe1df83bd14294bb6082808ca5d706bc20052e9909e266443852e78a1a1d82423c847026a25cc434524580de491449452e3a5c62112972c92725c7262c48952e185f6023244ac98b11294b7e17f82fd01194b7612483bf07514b6e17692d98e4a0b3a96bd1dd0f4e1aec3f552d586e60dac090816b029d4ac696485bb0dda14dc29a825904aa00d249cc31d063611f246dc8db11d224e2936d2b1102925ae367873b24da25aa969c8e911b525864be8960935326a446888098fb220243b883a4a5a348144cd52cf8e7a0b5416552cd8a5217c42cf52cb8f7a1c6440352c98dc61e4c2dd527b926249ea963c705104e1fe2962c50109c94b0e23d84b8a50b11b404651d98fca475c1db91d906360c7494251ff8fca1fec3fe878323fd21ee4cb887aa583222495fd24500dd475e3f286eb04c2098c8eb52bd910e23264c588c8a4b70c5492d52bb925623364a288cca573070c31f52b78cf21ac295ac7070eb54ace38a892ea5631e2c1d852af8e2a201a956c7250ec125be4b786cea5571c8440952a98e12121494a52838bb61fec3c085b4933b1f943cb831b063a4a0c2de483b90762672933c7db08ea1bfc933483f907e266c3f652a78fca09741e983b4a54b0974376492f8fb624c4497927aa54713fc31e52a18e1e032c149492f925e201c41f876713361faa94fc9ab125d49ee3ed85a30b421b0c93d480d8fb220320c5c7e504c6062c1db529d8896474a94dc721102d4a663d38d2892631f5c4d489ad107e20ec4cd89312531491e037924707054a662d185a10d761da43f5529786ea0b541fb48afa4a222ba2b7c92f107e25d439f45698ade1e242b452958e461bb2949c487090600d2948c7d90fd64984947c7d90f7a1c6440446758c9619d2946c6510e52112c3e48682a517194432a8218838b07141c683faa51320fc4b586ce926f1b3c4cd89ab12d520f641e8936a50f267c498528589164a0e244803488fb120423e8034a503201c901d203126149fe3438672a4fb257c4d7527b8ede201a93cc6530caa00d293bc9a3121725f448552758bca1c2c3fe52738e7a49c64ce899f12ed49be8ed8974a4db26ac4ba526b8e1e48aa934c5230b8e167a933c9ad107624c44d4883f1336172c3f587690b3d499638a92638fb22022930d2511351257e4c9895ea4bf092c157496d92da1b3a927c80f249e0aba92ec6cf126a25f44b7525b8dc21b741e883b0a4b30be4147525781960a52403c7d9100d495649789ab120d494e49792519356266a458c97d1161493e458897d1361493608c813ea4970e04924c06f248f232c922c973108d19de18c8799024a0db215ec0550cee0af410c434f808608c40e981f6868b0d143c1834ea4872194920c999110905fe29785b682fb05fc007817ca47f03a40d8411d823e04743cc406180ca018404980b6a47b0c3c1d8523b8f9a053a91cc30d06d9474e3e591d2a46f01040b7808ca46b074c0fa523380aa094c12a8218a46348ac37687e3031948be1198231051d135626a922d089a132c20684b8a45b119423384b8a4571f9412b86eca4531ca423d86eca44f00fc14584b50199489602a82350119488e115837a8b6716cc376522184a61c3c23f86eca43f266445a521d80ae11a4046521b87ce0f8c87d521983360d3290bc46f0ea61aca90ac3e507de0fcc8b948939332224a909c0110002079c37e81eaa423004c003800100de10dc42088fb932e23ea907c50f0119483639783db1029482e237808ca4131e9c3ec87bf0a4248243f9899b107e23444bf83a50d921de2904c6b90d7a1de41d28983132623528f9c7e30bfe47ca903c73109d548164d588d0a40720ec4d651d5a3aa16f2900c70d0525479e32487ad0dfa479a8ffc6d9076147f6439898b10b947ee3e68798a3f31f8c23f85baa3c31f8c8f051f7a3b625228fac7e30a5e18148f9c4850b6947c63f1852f0c0a12142de51ef8f521c041e087eca3db1f64405880d0ece1adc3f651eb935a234e4cf88d2a3d30c141d251e783ca198a8f2c7d9125e24c441f883b133626b43f586b7100d478e42c8997121d4786242852f0b79477e36789ad12db267c4b651dd8fb6148c2e4859ea3b726ac4d451d98b761e5c1db51d78b76475629a85370069474e328872b042e1a0a356c7c710311aae355808b0d59) (ReplayFast.packedGroup 6 0x49a290dc9ad250e25928e8d21b23a14e964788424a747494c3f953a18e021fca9cfc5e70c894e762f084b893334a1c41d8998a73720c442d5399828a4e5e437883885e313fc23d84e085df0bc4177808c92e3170c23a8970a72b170c9bf5393860a0eb29c8c92112ad4e3e2e8938d8dfe1faa9c5c485265d4e263ce93878dfe172c9c092530fd54e1624285db0b694e0e2f5870b0ff94e0629485cb26ff11d42cf5377886a19c29b3c5d90b694d46396860310254cbe2ee85b4a63f1f1430591e8a5bb08ac92552d7847207ea96ac2f705ea0232966c4750b454ac642188bb05d14a0e37f85d1252149b62fe852f0b6949a6211865ea4af1be43f9525184960eb2927c2410d65138e36f84e2a4371f4c8ca51e98e5a204a153c2a712d1259623a8964a3ab013c9bb4dc9806e4cba544c7e3256126ae3ec924e81570144055499fa6064b524ccc7d725ad265e3f191d493271f8c94149918fc249b226ac05709a9262e325936693131f748f44987809637224c2c64b263d25fe38493508573015415c497d847e2a224bdc7d924a125ce3ee92dc92e31f6c966496f8e1e495a4b2c7db24d1256e1f2921a87531f741d4465f8c92197a099c039026519c6325867083d300ec0f441eb807607aa0f3c03b03cd109e01e8426884b00f42124429807a10a205dc037017502f601b80bc816f00dc05b40b9806e02e205fc037017d051602581448293012c0a441478096051a0a1c04b028504de01c813681a7012406940d18092034206bc04901ad035602480d4840701341014205809a0812100c04d040108260268208827300e409c442b807a10aa0f6c03b03d9081e0268206826b00e409a4439809e10e221dc04f087510de0278436887b013c21e480b8fb2202a339c64b0ce525464cf8950911b26ac446484b9356212a424c9ab109125364d5895a906b25cc41a48f592e623d244bc973112d214e4b98852922b25cc4b248b992e622e242fc97310bd24064b9891491ff25cc4804833931620ca479c98b11e522864c588a090e7262c43948679316219a474c98b11fd230e47488c2915b23a4456440b929a102a490c94d124124364a6890c92d325f44b741d192fa07424b3c97d12f5254e4c98990917f264c45f491d932624724a3c99312a5239e4738946927f239c49f48f991ce23e24a2c8e712d124b6473892c9233239c48c490591ce24124a0c94512cd23964a288e491c7251447148bb928a22ea451c945114522664a2889890632664418493b933224ea478c99911e123764cc88dc90fb266443e482f932e20ba476c997128122764cb889c8ef326243bc48eb930e1de2447c9850ef122364bf87788d9f25c4367440b91da102a425c8eb0815074644781d0909322340e8406f909601ba421c84900dd2106421806e90732104037401b9072006a41ac835003520de41b801a906720cc00d48319062006a9bec4230df61eac25180b3052a4dee0ee8662a4ff1c4c325927e874b1f741d243ad8fba0eb21d3c7dd074d0eae3ee83aa8fd71f5c3f547f38fae1fca3f8c7d70fe1203e3ec880e8b471f6c2d145a78fb6169a2cfc7db0b3d16863ed85a08b4b1f6c2d246618c921982331c6490cc50bee38482faa6571f8499553278ca24c9a9aec50126b94d663839358a5b7094c96d529b8fc24a6a963c7df258d4aae3f092aaa477014c91d42bd84660af2926c041249949d63ef927482ff1f8c0bf523d8fca48f291ac2312469489e0809226a42f090c90b520d8fc2483210cc0550431113602b844c902b1f8440a48178fc2205a409c7e1102520663f088188d5b1f8435641f5808607d22dcc7e30b7116de3f185b687731f941dc45bd8fc616f22dac7e30b6916ee3f185ba8ff71f7c3fd41db8caa076a20bc653082d1a0e3288682829f014c0a740dd80a20372066c03f019904fe020813e8d031944340467f8ca219fa33ec6510cf919ee328867a83e7010c0f941fb808607ea0fbc04303ed07e602181f8885b01142164431808a10c2217c045085d10ce022843287631f941d843b38fca0eca1dac7e507690ede3f283b6a3df1f5c8f747ff8fbe1ffa3fec7df0ff91fe63ef87f88fef1f7c3fb52e78fae4b9a9adc04326b54cee384933aa5931f8c964528b80aa4a2a9bcc27304de40fa417c82f00354dde229931c8157037405480ab0dd94dd6037813310ca210a9b9c44d0ca6104c3cc53718dca098c130879926df14c42998034a6db443431191a8a6d71b9437180b124f14da60d681a7014203329b3c7190ce54d96028805505994d8e37e81e504ed4d8661485f318394b9e3ed87d91cc10bee17d92e6a6bf4214151915ca6bb1c8c23d84e6a6b701d401281f6a6b31c8c2808760a5cf1c8c973483f8fae20fa9abd1db129d4d563d2935384964d3e1e6934ea6a30be414b534f8e3a26a63eb89a8a69b0574925534b8f4a1be432487d7129e22f44cd8663066a151c3f953498f4a1be43f6c7d70fd94d1e46088ab92fa22aa9a2d13d216a0cb48c447ef8fae1fba8f4c24b23d14d0e39185090ec14d0638f875ca4a314a42fb85a093531fb492889a891a317dc403483f907e234299fc04100860c3c1a6533d866225564aa897d11814cee01f804305da094c148533992a6264c45453378dc21d82985c45f26154cd63008642a66707947b65331843a3e3a985d30b00dd)) (q (ReplayFast.packedGroup 6 0x1c5437a84f10e75559612483a4aac71a1416a873caac31f2c3cc55458e2a1edc349954524c5557e27f92c2a78326c44d7932112a619843ea81dd27815536aa689b0aabb25444bb54bda97a26baaadc6930cc2555c3ea55598d26197aaabc951131d4f7e9ef8994aaab476c9315553862604ec1a45551852e0a4c0f782590069553e343865eaa9b259c39e554b8f520ef43f65549a4de201a9bdc41926f5551e2979400aa8b49bc39d55438b9e1e9c3f54c9faa86327c64185c51919327e2e085cf193d550e6428c970b92329aaa0c2a9040154fe09281230f3121864828860aa7b1cac165553baa5220e2a9cc545021604da261c4c30dae12ea445c0f1111613d2a9bc31b04c20edaa9ac1332a670deca98c8cd10d554be2288405026a544421242038cde080aa96c0f12a57244c27a552990de050aa93c6d90dd612faa92c17101ee4a12a91d2fb0b0d548619e813eaa3f241443c551d8a8a101421244e9825a0cb42a2834b1a49138e27184e8aa371c9c40c42e3908622ec1715519884a23e442b5517820e1472a8ac4b30a3950262f09408aa271b4436f84be992715cc649551191f221b2a87c6871c75543604b8858a4e71bcc939550b88ae2112a84c7cb0e56085c33e55078dae1bac14744b58e1a12a63d887fe86e312a425a86ec86d30dc43c58368aa0b057c08595038aae0512a80c47b097d530e07a94c2824f049c3cc54ff821604d244cc10b29dd047611e802f023a0d0c0fb406b80d6019c03681e7113221ac42a94fd8266003c05b54f580d6019c008801529e90d4e1ad83530f3153ee1af8798a9f3226442a54f790a202daa7ac0b729e7520409a54f1821a04d2a77c98729db21c4a75c865026953a600780b8a9cf07aca72c205113a2242a71c1c90409536e04894daa9c34bd442d5491826652440a254df863200d2a6ec09101a5536e06894db10b521fe089817b028a21cc43f54dba5ea02e2a6cc7950f0e0dba404c7dd29aa25a446b89b11011535e3b89262a9ab1db43ba94d3a4c653468f583a4a99f08e40fb5273a4e61faaa66d293291d532e11d81f4a85f17142f9942ea9931e9c2e787eea98f0554a57811310ba21cc0a25285808a4a12a62c45f0c4603c498e54c3813e0332a60c47b297f179c9f554bd92a61f52a5dc5f727f952e63d587ad0f3e34a2a5bc6b724c552d63ed87d91cbd52ce3b883a49f9f3f6430b8fcea963044c0a154af812e0342a56c873028552ae38e824b135152a622f900ca94f150c09a46a59086250435254a58e021e9c3f654a3a946354c3d78e22a9471e843d18d2ca9431ef4947927d1309527e2f384b88563092c158549d8392079aa4dc28503e95266781832f1ef1525e3d2929099231be43808c90a3ef20348fb8624a92b1ae44c151fb8fca0c548fd5493a4c21fc2a48c86510e1523e39486eca91b1c74407548b917e0ccaa44c229257d521e18a83d1076552161ea9484a7431e9c9d0548587660ed43c586e11029520e37d9446a903214c434547f88ea128aa3dd2bf28f551f63db880aa8f724a42c45479a8f237ac2be8e3ca8f315e42b98e1ca8ef4dc41d85475862a4fb2a39c7bf101551c610b8372a5ef03b427d92f7017551be090814ea8db1dbc361859ea8d71edca2154698e1a1fe24d5c71d1355519e18a83d10761519639487c9089619eaa31c1e50f5a19829f0c5230f6e4f82a30c3bd1311517e1e8941b870a0fea4c8c81f07aa506c4c887f8a8bb1f1c906545b8f72260aa2cc7b10ff1515e18b8218a8ab094c149545384a61bb2a28c7c707b2507aa27c7c7283d51360f2833098f31bfc63c544b8df21c0465654498a461682a23c4230cc5205e3968816a88b4a4c37654438fd6498440549179176245aa20c4ff08f64fce39493f2a87f1b1c2cf54338f521c04a19543d813e00d21edc72f07b550ee38087eaa8730f4ca1554378dfe4e8aa1ac7a923cb479493d4c798e0231e2a19c3c10fe550c618783b2a85f24c4405542d84c60ed2a15c25d247950a63d487eea84f032c387942584a60bac149542391be219c0995421911a266a960d2c10361507e3968814a83b1e749c749918da21b644c8541b8ef61e0c40a86e10761506635f8806a82f1cb440c5415861e0d22a09c4850b6950461f5881887b70f6c40c540f90ca2102a06c7a7271e494c4b2540b8d761faaa04c47f27d5501e0c49400a80b092418283aaa807095c1d8540188fe17842dd52e3a5c613da9ffc83d1366202a9fec7b70f3a4fa29fdc6f90f4a1faa9fcc5eb0ffd4fde12b923ca7eb148c9f0536788fe4d9a9f9c44b09c14fc6208842ca7df1f0c3938812a7db0f4c9d753eb8e1e032c25f53e9a3ca167c35d86c327cf1fac9308806a7cb1ebc4c153e18f4e17244cc91e50b3e26b49f053e38d6e201a9f0c6c3100d4f7e990865ea7bb20f42d053dba4c21fb29ecc18923b14f5e0c485ba874f1fb496883a6a7ab242c48f53d3846e1ad29e8c9a50fd54786044852f23c210fc2b38569279f048491d53cda50e167a9e5c5e90c754f260e18642a78f109447c806ea78b02ac27253c3930226b29e0c375068d4efe41e88eaa77b029c06e53bb84861aba9dcc79f0d121f529dbc257076d4ed642188a304014ece45d8842a763088c42253af84ba0ec29d6d3a30b454eae89387d322054ea642188bb05cd4e9e34492698df6) (q (ReplayFast.packedGroup 6 0x385a783c70d0efe1fe4b1b8f06ac77194469fcd3f1a861a3c6a056378f2a19443c3865507e20bac17a83eb2b1158a638688270ff1543eb1b8ff708b24032998d63b26623de2a11c32f29394c5e3aa86aa9e0f1c343bf87ff0bd6194c21886e52c9e1fe432882670fce0a4c147819901820684b2b8f07104e1aaa783d50f2caa58740b193171f763c0c11d8f06a62f58a498b8ef11dee3bb477795fd08ba0134077831f108a237c1e45317ac523c1c03a823b24f23e5c7d88f7f02124c5a783c65503ee0c7cb2c9423021a042c783565980a649e40849422acaf1b94b2787930f2a1dfc02a834f24f20d241ac812aacab58a47ee8f9b1f5e3cb477a8fc5045a03bcafe815b021a117418f813310d24afc026804b1f060d64789550fac521e5432a877f06ea05841a481f726b60d3c045821b24f20424a878fdd1f363bd47e28f83262f03bc22e804d262d58fe4348134aa1f0584b1496552cae0cacb1f8eef009a118c07792b10e665454a8756578792237c46487d3070559560b096291f4e3fdc7818f8f01de0cac099804d08b6503ab29c0f52ca3027c06e564f808600fc14a5423a8460f22b22c6e50f2a19543bf8293051e5724b22564da57e1f4c4658382ac9703a4b24c093016d533e32a94ceac8f03cc0728edaac8b0d240fb550fac52194435581652c7e0134a878efb1e063bbc23080f30e724ac2a87c6510d560cac7ee8fc50fa61514b084e3d8ca238f4a878e32ac1319443e996089a9f353c6a45643865e3492b20d6411dea0ca4775564186560cb47b6563f9f060cac77655158c665452b1ec6231f9958ee11482231ec958e601e803b1edd58de230845d1fe158c6b188840ac6b03a40788eb2ac672114420885129fb2194a7e563190ca04e2b17c4b7086158b671c8e330d1e38c2b15cde91bd958a601c803d1ded589e01c9374ac4b1b6c37184e0ac470cf4afe56218c464032b0fc04d00923b32aedc7392bb55876b0e8fa7043e3e3ab0ec22d04463df2590c04d16423e3ab0dd61b1eb6185c7a9561b8c46186480456198c463beab0bc8750289585677c85571dcd584e1518ee09c7319447178e3b0d2638e2aa2c6f12a8958463288e1d2c1f38443438e18ac1b36ac6d386891b49582e0a292f30b0d58266a48d431a9f1a1c6a7560781c24afab02d2fd01a5580e07480932c0302dc920d241036557fea948882abfb1954ae655fb8fa63eda731d5fb1cc61a4c73455fb8d121a3c73255f9a40a22f2afbcfb51f62125475355f58cb63d32af9c155028957c6027804b1e2d57be07792b09bd319446f486891bcd57b63c387930ada132c2b555eba0461f4c7de55d3abd2574c7ab55e98c46187c80255e78caa579611e81f6abc715147fc55e18a8a3d32aefc653085d57764a08842abb70a8c17155d9a01e188c7b055d7895a5756235842caba718747a955c980825722596cf791e060cb47dd4b2788d610ba592c06f11f210aa58fc65100fe01f401f86af0dc619440228b25163e2cb42608687153a405c75d84991fed2c863288b21164e1a1c597551582025452ae8d3b305c1573e1a782caab9b08ec0fb55cb9e8a3cf41968ee89e3b3ffc2ab8f1cab93046c0509278a557206c95555c7830e060c01a55c58e2a1edc93152b788d24ada02fc04b00be418a922d2450b0d4aee1c092bb0b11570e42188cd244553ee47f892880bf0134839804f211a017c1ac907b29f657142348465212a570c84455c5809a41cc027908d2126422495b90952b871f4c5a48ae520de15141a1905ca9f756fc82e804d20e60d6483d804f211a570c2a2908908ca53eaae1c04d20e6298c196834f20dd53ee027909321194ade11b92b696931f4c32d8b48a12710342174ee591ea24a202fc04d20e60d8402f835920f5159624284e680bf0dd402f906b02d20134839804f211a3b94771836706be19dc0a784138ac215943cc405f809a41cc027908d1dca3b8c02f85610aca53ea0dcc1b9110a2194099405fa1260134839804f211a016c02e805f082619e484a835920f61f4c1c0930991924c22209c04d20e6013c8468ee51dc6104c1b0836706b219dc0a7441381121134209836729f5424e027908d0c46186484784cb2125570691d94faab7f059c92655bd83a607caaddc23304821a02adcc3150f960db218dc31b04c20ec2adbc70f052955663cf9558ab6b0fec3ac83f6ab6706242f091d8ab6303dc9de499d8f2e2672ad7c6eb04c2098c4cb55ad884655c2ad5c2f90eb956a623d850127e5569e23f85b4ab4b08ec0fd55a190be2202a1bc7bf0a5256829c0d3810b9650daad1d3db100d56862e293e88ecb4b7c3b1c7650da21d8aacfc7070a261d6aacec169029d475e3cb85a90b62475c1dc5377a6ee1382acdc6712b3310d42b346078c0e2062acbc43509da1382acac94d1335564e4d189670e7526762de848b133956462978566ab1f112c3e4856691a31efc468558d908a4c22ac5c3290cc148a63289228ab1308641b555878bfa4d9aac2c30d0f9a0db2ac1c0eb05c202dc97a88b48a7b498c36283a4866722fc4c1853d066556063ea895312f155fe18a83b0aafb1b241d18980aaf71274276875aaaf3079444793210cc155de94488a6aaeb25a44475573a64224d2ab8c65f093a55be4868956864b0c94446556d847a07eaab5c46d086555a61868798aacf) (ReplayFast.packedGroup 6 0xe02bb1c04b02b22112bb0c2230cb607a60e481e88e9b1d341438300aebf1cc427254a7821a057ca53575d845e5d6e0b28844aeb31c243af575782ca1f4c2c65755807a23cc422800d08495d4e07c93bca3c70384048861b01a2478c27a54f58dc21bac275406ba9ea01aaba8d2f52e01536e24c94daae9f1b44370828eae9b22e4444570982025c22ba5c4af2da959ce1209672815b02bc05686ecae93041c120875706015d1e151966eae8b0c4401a5743806607d242cc85903655d0620695d6ae7f1c8c23d87070dd95cf637f84750b961272976c16925d95cee22c854109263b967728424ae731f1499557378bd612a2915d3b724565cd60c2818124f15cce383847b26ba0ade15b973181f202aa938d2710e7d5cbe186834685a34bf443780d1001e050a164c2d10dc20b22b96c64b0e264a22b95c7fb0f622f02b94d23d0f621b643ff5727862a0f44a0144bba12612eab92c315275d553e378954eae470e1491c57218f060db2b8fc70704821d5c94284b8ae3b1bccaa5571b8f3a568ab8cc71f0cf558460859610a9ff054ca7f5717a47659f43cc57158ac6053ab89c82126555c4695f970f9252162ab7ac0ed2de95c3697a96d0ae17196c6f35709895e0332b83c85d295d5c16b52844c824f04a40935703892e5c0604880e101710a0e14186ecadff1014b6656fd83920802b7dc1b32a1b54344415241a48202e2b7cc03701e25ab60aa96acadef013cac656f581265bce05c96f190ae246427a56ef920a01bab76c48d01715bae04996d28e97214405c848d08590a5e3a586b4851b0a3436c8296add323ec21b56e7828a5b96a8f843aadc71f2c35856e190ea23fc21b5561805e086418c9560adbf1624a7589249dcb3b942c356dd880a10dab6dc46908995b660d08292abff57fc0d856d78046007c23592ecad7f5afc09956d5881a119421656d381da125405c56d1812602e2b5cc15b2d715b3e3e2860b282d5b362298436ad97165460956c982aa4c540a256c784860232b08c15329da5842b62c0e129b55b0e04880e101a15b06a9f814ead7f219444281b0ad7b0d741b28798ad7722140dd56b9821659d2b5bc119029d216642c8882ad6b4bd447896b4942347f4a574a0d9422283404656b58932109400980b8aa17013ca8556b3803e008c046433f803a00840464337867e0cdc3cc54fda5ea53f2b58c15d0656488ca98d5310271005e00b800f0932546405c56af893202e2b56c04b25815aae207842cad53013c20293c6ad4f090c3584339827e0ce41a08798ad4b1ca433e56a3895e10ca052c15b29e1028e05180a50dd95a86236842ead3f0aa406955bd846256f2b4ec0cd005a10b2423c039108d5946202866f08714c1e26484d30dd936fe2288405086e109447888fc9b6b1cc4b2844dd8f3a1fb226bc4d71b7e36d42e785d11b41135e9838dbe8583135c26e86ec856f0adc16086ecad3704342a3952ead3302f4a7c949cad2f04341968132817709c405d56958066111c10c569384420deab48c61f0a86548ab47c04d2d1b210cb45c8cd06f55a264518204ad0f00cc0fb568580760564025846329115a0e0aa8113262a050ab40c10d2cff057c2a1921f826a487c2c3567d8abe04940a7567b844e0deab3cc02b01b959de10e81c903d522660a98898800b23fc95f8005086d59d60d99243026959ce083920aace300f422d92beacdf025c069566d8aae3c7ab35d22f05720db2b34c6231d650df60b0837caccf188c7f356658c324072b31c0a724f159862118ff6a98f038ca63565f8c463cc22b7c6e50add5976029805529b1596e3118fb4ac8359047b48faf065e3bc2b13c0e31db53c1e22795152a1d15be14a94cf0525126e39c8f528793057c77443c78e1a1dfc3fc87ff0f0e1e4c37286510ca6099c2f585e908623c1c1e3856f1e9a0f240cb81a11e460a541498e9f262e533c04988e11ebe0cf405b8f531e8a03843ac95171d92119c2688f511eb6159c3e985511c790f26783856f1e920f1c386877f0ffe178c2f587f91dd2126c1e4831f065e0cac79e95fd1e89126e32984311e9a16fc372865104ce05cc0cc82931d3e0b5498b8f5f11c23d4c3ac8ddb093657847078e778d1e3832470c49501da02fa1e4cf070ade3ba4386877f0ffe17ac32984311e9a1fe437286511e46068c08680c107923d7c3558753262e3d4c1478f4308b2595c0798f41009a087c0af9626879315bc0d180c11e0e3ba4791810d0e1a1dfc3ff85eb0ca610c47a68f490ff21e5413387e7104e0f246ed88df11c258ec43388b9069a0d2409982852cae0f9c03480631e863d047a582a105c115be386877f0ffe1b943fc819f07ea0a4a1e3cf070e1a1dfc3ff86e50ff2099c3f3885511c60f1c73b82950526533c1fa831f0add39de0cc819f1e450f1e42888671e0e1c343bf87f90ffe1f9c73b819f03423d24774810d078e3d14b2cc32b02ba04ca1e3cf4910aa238c13383e7078e0e5c7a54e77acb221544718f070e1a1dfc3fc8e9f07e639dab2cc85511c61c343bf86e50ff202cc14983f11ced58de0a996118216050a73bc70d0dca0a4c14a94cf063e1dfc3ca8f070ffe099c3f38349033a15be1e48f488937376c32896111ce2394c6e88e770a7e1c4c23a85a5092a126c2b74ddb8ca258dcb0884231bb659563438dd6ac6f1a4c3448dd50846)))) (q (q (ReplayFast.packedGroup 6 0x616e3e99268a8b7192ca2d58598d123762c2bc7a70fae192493487cf1305269e46189a6a6e31f349b858558b02160cac658538ba617246e057e7897e5f9c26058518dc61e62c14c5dd3051613e394867a86270c4c3cc56b7827a5ada2dcc4850b7161360ee9446aac7558c31486312211558e88586372355084e1099562b097196c21341a5807e01040d258498b92512229cc5c90a71611e18783b6b047108cc1158458a765482c21c05500ae1a0abeac7132fa9610637f983f88ea1282c1ec1d3043160ee389868f0f7219cac1cd2ff036560de049924181d24902c1ac10d026506e6086815b037160ce92181b2b06300e401e8548b05f1a3c3dc87d4af3b17ec476890e8a1f18b4287979d085d60b620c847301661302c15c8a3106d60a624285ff0b71609e1d097f6b04b097c12d8034b0471524a3f812d304302cc0d1581f88461eac32484750b8e1bd4990890b12d249a439a849cb03b1bf432f581b8196549c9505819906a21d2c0bd56f28fd16de2fe85b6b02b477c1a258138a5e1e62a3fc5c728fd604694388d30b4a1b341d457fd8f425ff2c07c4232a41603610b836ab0171f2c10b836eb00f1a4cc0357378e165cdac04c0f12d91601e37b866112b2251c456897904ee1b1439e427b915609ea9c8d3910a916016a909803aaba1cea46dc8db2fed60060fe837506d55ffe3478e72afe7179c06597f52fe55ff632587b92f595fee1228968aff3046c09f43338f420ccabfbc5c72f995fd60df813d2fad5f762e384752fb95fce38786e12a2656dcb2781f10a295fc63019416afdf1b5c3758294ab5f11ecad757ed8832130a25dc4c308ca12eabf5c043007e0a32397c18d023606b21f0c72f07c21ab2bf4c0c901860372bf3c50f085d5f9627f9500afc700c40c657e18192130abe3c5c72f8d5f7e07f80ccafbb4974be657db83de0a52becc1f106895f5e2f380cb03595f56347873cab5f13fc273499dab5e26741db4e799cf21a2474257d38f1216f2be3c7ab08465f1cbe6c5232f995f4632d873caf9f4c84485937caab71bc4aad57cd88ea1692be5c6f10d265f2ca9057c58b8e5f12be5d55d0e795f26446894eaf8f55cc331440f881e10c2be2c7ab0de21a4c291842308ea197cab985a4af871c5c39e57c18bd21ffabdfc057089200d2bdec23504315eee92e85a4af731a1c74657b7aaba518abdac94d12e94f1637086e50dd64f129bbc68f26ed54f610b953ca8e31f2ca3857b38d1e39d229cc5230b49105620a8538af631bdc13d57af898612fc022847caf5b1f6c2918980877356bc4ce83b8aed31edc3df8deca79b234429485f7279a26b22f2c5e52ed15eae17c87090ec15ea689f827520a55e9e99089670cc209bc39e41db861a07bc0ed57a582d6053abd1c2170f9654241b5868506ea1f52ab1c72b0596558c33e41db84b608440ed57a18df21e94330579f8bba16debce95c70b6e16e429b848b00695e7629a84890b695e6e23f979981961c3c26057978ca22b6493c520f861e4eda28ac515241d5e5637886932642259ca9084930e75541e1a29507051a06542dd42b3aa9a571416c82db13625e54458804d00920acabcad5c513624c84a90954d0f6e5e4c0b296711196488abc9c6932f2352f4ae2554d8e2a1bc4ae286932a995e3e1239362a59f1caca8482170d0a4b3abc6c72504a60bb438482cb069e0a3abb9c99b0d8a5dcabc5c2572afd5e2612987090dd9530627f94c0af0f17749ec55878a5e561a9d6c4750b964eb2bc2c7170e3a387a4c9c7fd0dae264a3bbc7d90e3a092c1e6896911ae24d41d687770b4955de16b82472aee09eaac0d5810e795e0e1e0824705ae47bc9b19781915a269a9edd3db24c5146e28c851aaeff552c9689460aacb0c141dd9564aefb20d4440817a9cef1a4c73b52bb82ca4aeaa66c651299951de3f29476824f1f6409340af8dce02ba772c45b1dc95a460b19690adbf057cb6f56a988a25aa2b4cc21d2d310ce60b78338ac8b1b4cb224005809e0012b2bc6d32cad59d60ad9674aa6b0574a9a54c582c653129b8c7e526e14dce02b9372aecb0594bb2575d88c65d72a6dc0e129b55b2608996c8aac34a2cab0571b8f6e5c6ab5ac0e92d6955f60aa81b28d971b2cabe54d58d7e5352bbdc82924e95d9e0ac97668e9b09043a6575788c65d5a976c05325d95cbe1c2972ead2f0574b4b40bb81d602eabbcc0e701a1594622e9650aa070564a815423843a508a58fc6d3163d5d160ad8134aa4b090ca92551d88aa5472a9cc1592a71080e1118202933317244cc53b98f724ee28f0c5ff23c1212e326884a83a3193c0e848498c9e2122205c64d081558160b396b6aab311b4216549d843a5272a90c6f12ab115be369856eaa3705bca90549b81c25372a25c239293531e63798c78a70b1bcca25498b8bfe4e124c3c7bd131526160a9898691671ef44c242b984660ae2173c0e505ce58144594db581ea36d202fc04900bd424e2329092a46b1f0ca8d51df808648d2093c64b23be4a3a057c127015e0632189c3132e8924e623e893903020eda90fc15f243d5dde1769454aeeb4b4c4d387eeaee748141d248db91b60eaabb8c6b70d7a534abb7c7cb0d055db611c81f2ae771874b9d576b88be03cc41c57698e161ffabb3c55702260512a7dc5510c2e5d9ca7d8586aecf154421b57658fa6) (q (ReplayFast.packedGroup 6 0x1b4cbfd8e2d0d264f02716c5751c596316c608e65061a5cdc3d884a9070a3714377984d068d1de600d85e31c8a1edcc6187150ef22eec18298c5184255e440385ef318e632628f9412b18f19243db87d90f4222344a7980f17c5631618285e30e2a1edc38587ff0f0252dc2f788072af23082c61d8c3003539a632487d9130622344d7894f24c64a3c934871d1cd21a14a848cf8b187178cb5bd8c118492c7ea138cf88ef3178cc608b1f2d6d0e763ba839d0ef131d637b86f518e961164c189330b3d55e632487b70fb21e844d889af264261144c154478df6511c93481dd0d0a5d3c3ae52d3865e1522461c7b70fb2192434995788eef0f343bb4779873e5f721bcc30504921edc3ec86490dfa07944478779264222ac46192d328c64d8c13e8331074a1a6c34c80eb06f20f349d458c18e0a209c3fe58bf85ae5ede38b86932f6e1cf2b5bc30d070a1ec4c478349068e5adcc5ed1df06d162ee902894e963f14bc3e685e3061a1ec458f58b9861a0e141b5541f8f8e0f6440f941eb14f26b446995648a6b1c943f187070a6962961c681bd07fd5e6e49997f68037006c61449e7a5f2051a185d1f5032647c200dc01b07a2006cc53830b079630ac3db83d713cd569e2f091f4aaff1b84149430b863e006c1e5830b314e1e8461587b707ae2e8c5e7871d0496498c4d889ad264220ecc4a94a517c62e242f080cb2f36308420c86f90566198c61281dd12fd52de2f095a6a6f71c74b8d4d5b84220daa611cd5b079a33524f5d4b70fd5279e5e78ba317765dfc1de83052ee1006ec52830b31620c2c3e6854b1c8a1edc2c787d70f424dec5e789e713d655fc5dd83bd060a1fbc4d0899b23b6481429e83cd174647c494e817318460eac965945b049e09442fc85250a4e006ac5ac187091616f2abfc7b7061a0e141b58c2103fa4fec4d189a1133625844a991db292a308cbd198b8a92b1a244c34dc39b865e8c66a54778e120a4a9bdc30b166f16fc8fa430b86160f44c538b3726f5502e3449462a6f7304c29185c926f630aa59bc30b314e2cdaa01c7190ce92cde18a87cd2606304c29185c9166e4ff42f7957f06360ecc131818113d24dbca058034966f172418a94030f9a4c0c3d08b3719521c04abf831b076651dc3f5826302e606043c0899b006a4a7ca2485ef281711142b3534f877e0924380934e861762d41858c130a4639149bdd3fd19df17dc602430b8f420c2c1e583d7179e33bc60985c917465dd45dd4cef8fae629c3d0937b19de148c72287b717461c7493189af135a20ec1ef87eb0fde0e6ca4a4e45b14e30aa677ce4d19de1edc38e9263135a20ec9fd8e44a6f70c7c3eb98a70f4216fc26b85c91c9a33bc3db871d0496498c4d889ad264220eca528c9f0e1e032c72286490df225a415984731c8e13049bd897e87bf4a1c41d940b0a710c2e3eb98a70f422f3c1858c130a4617245dd8c2b077a0c143db87ef0d9226841e6945b17464a74611430b8f9a152cc53830d070a0dacc5a8c1318561edc1858c2127f6268c4d0899b2642254c8ed83df31732e8cc5bc3cd30f50f7e3d097a3284e308c1ef8be2861727ac4f38c2b0a4607f43eb87a1302a2e2409683bf04921c04a5289a3134224742a485810616308c10b935317450c2e4b087b70c961c64a2d867512d20c2c184840508f220c447e8436b16b172460958b3a8ea0c6c10c58b18312521ac57c30504960eaa94bc68f305e4a5c39e58ad8bc25e6aa52c3bf29495dd61de9774b1570c14a10954aaa7b094c175953cb1531bc44b458a787b25b3cc52c5751809628e0869534b143040c1198300a70b4e143f5589f8efe62768ef8346b1370f64b6758998f8e0f64b89589783124edac4ac5d32719537e18b94deb12746cc3e99188b1231bac244848b2c9e00d2c47c5e3096962369688972b11711ac2704b1f8fc64c0c3cc86530caa4b2458f95c6b1131bac2dd5887831247c2bfdc7e30a5e1f34bfd5885808601041a658838bc647d2bfdc7b12ad11f1630494168c0f1f1430341278e32049aabdc9a527194e460b997f6a503242c99086490df65fec9be4809a50225923bbc7d904961c743bb8809073655d269bc4231a6d4aae21186fb2722511a390c6fb084611d43908705255617bc4b289352642242cabd9268b10355ac219846b0eb555ee342957ab0ff20f44b2543f93064a1ca1f46c98fb21b22c3ec5f727e961ee38e9262a64f1f2c993587984620862bfec7150de64f6aaaac5412a4133deaaa899a9897312c67b81e50dfa198a364c6c90ef2260c96989af0a79535694797fd13591b2636494d4aeeb5dd44c452a58e4a4a92c3bd19f0a8a42d2bc4c7252f115cceb999358b0eb1c1c022803f30d961ce056818cb0e30624a1858258c1247a229bd7e926b914d623f85e128024b2429a8537304a1bb2c37c7070a025402c2dc19706890f7e3d0985b27710c3e18783deb0db140423d84bc85db0bb412992a0a457140423d93ea92df0c3c12b922b12de07bc49c586b88d610cac34c1fd3075619e656868919656196bf784c0a75f0b540ee828c87bf0f7c9d74389861a04f41c483488e4f1c9c33d54538e1a0f1ca295819b0320512c31c1af0345441614681a1068940ce8199107092a4412c30c90b093909ee13d89a2b0bf11fca5f48e78a82197a00dc8e7003561760a685330255) (ReplayFast.packedGroup 6 0x2506065828c906f250441b590798761a3c6205905903e4c7ac81c5e90ff9640624e88ed89da190a2fdc8ed0bf563fe0e192a38c024a8a918d3831a390eb63848723090a14bc30291f1316a05cc0c183ad24f20914918549182165242c7ec24b074933060b98cc0aaaf555cc6958fba6361faac7ccdf30af23792c7bc72309c963d627886f50e7d63ce38a873a98fb1bd463e52218fc619443959220b1e311ec26058ef8b8a174463958edae9a06c2a22c723288963ae0b998e9890a16f2b05c1592c15630e41598c2aff720ac1ba838f07225feac73c6490df6637ac72c82b300d638e28997aab1c3070cc6658df8fba1c741258968b1bb1ec43fd58db8bd2630244dc92d113560660ac9818b1b31dcc2ce87dd04921bdc4b444ef89de13cc92258d78af2379a969c7df25a563563cf9202a437486c40758cd8a126332c69c79f0df61982c68c3910a35633e38694589327094c14745db8bb6264ac61c51331850b3637582cc826f503c09b58cd8bba63329cac5f327294c963828827264963362ff8640b197094c16658c789b21bb2c62c1c307f5630e383853cb14f09fc14386ecafb3063cbec808caff75fec3ea584f8e7a5dac39d584d83861804bcd582983861002c03c2f9300d19fe38f867eb00f1c249a157fb8d0a146c3b157d38d4e1f2438f97cd888619eabcdc5e70a261902b77c3752d9b0b5420056b7916e0b82afcd465174d51063009440aaeb51945e94cc18c7a06a42768cc0aa0f030c24084bea9a70624c1452978e264a5aa45c68f1165514e2ee91f4a87f20ec1ef839b0fdd4fe6bb893daa417148c90553a784964922969c73128a54ab693093fa834b06240d291d9255a06a40108071241e0332956c189034a069c8ec8dc38046370a955c189034a06a48ec807101994a0644181b4a4bb182424297d3304949261d292d10fe5482e2e4898099ef04fc04381f69303260435c86bf19ee1faa882d1052a0d480e34997a69cd30954af24e65917e0cc2722d7bf0d0538b62f193d89b8b1bcc3f54dc380e604fa6c3c64b0e3649726b9c23f246d34e638593f899f3111420b4cd5a91626821dac18931120ed2660c0b3094131d6c5395c498975bbcb664c238bc663020dbc8fb2d9906d60da8063036d084e12d8212984317849154bbb81ca4ac25d1c249077e529496883a493d71e849d349818fae26044c189ad134227aa5c4c68f0ce12cbe3db92ae92f725ec90188d096571c544684b1f8fb6201c4d7943f13592a7632886ab204529b699c9362922f1f2cc2748c385aa0dd41ff477983ca518c4aa83348eef0c1412481e5075657e419a453d85e64ab21cec3050f6e0de61e6871d0496534a00dc01b06f20e7429e8c210eee17ac5f197c502e6521c5e74777873a3084378853d0a46006c72287b70f421ddc1e89727062a4fb4b948b8917462eec0f288c305ae556c190980686471a4c37887b70f420c8a3bbc379179d14f600d83790eee35ec2f1853c8eef62c4609453d9af647d42ba8d72864726c44d795792642254c33083230fa90e7600d8e4506f20e7461087770a7a17ac32487d90f422f8c21186fb179e519ca439727062a4fb412281732fee5f7449a871d2642312a29ec5eb0c921f6429e87830f62343468b9467290e4fb437d824502e6330438e97dc8eef5adc00d453da58e361c69c9487062a0e140cb8348873b0de400d8c133162178cc608d8686f339143db87d90f421de4609852306f21c5461086490de21a4c53683cd073a0c144c197ad118614f44bc898f0e7a1cec3ea80f30b0208ac170891709e90e76722877918260de46108a6d0d261bc432487150a461edc3ec87a1073a260cbd6853d12f2263c39e873b0faa03cc0b285810eee488a1cece450ef2304c1bc8c2114da1bc438a87d900360e745dd973717c529b63db87a12b8a5e4caa69545136255e411580f326420c14a90980f08b6059446ac37b0eef232c48084f48a7b11d4291957513060e84bcd43798ef2304c291801b1c8a1edc3ec87a1163e16fc2f58c751842192429e8b2f1656371469c837908ea0c14651888d111e1c34940894f0e3a38b467c453d8f42006c72287b70ef2304c58f85eb184219242df8523258e209c382877b0f061ddc18297ad131e26b429e87d90a4619244c1893307260f2c98188d508ea1becbe6896507422014aba48d598462a74732453d8c921edc3d087d9060a223448d894f13062354947853d24c61c74536842325a6520a536ccd507ae370a3bbc01b0e0a1de441387a11c8a1edc6098b1f0bd631d461086490b7e148c5348a6d1a2e11d437d8e650eee3302732c3d705e61c9499283f90ec20ff4c528243020a482a63ac01b163e17ac2df87791826148c3d0830d0f620e149638349068e371409681dd2556399258fc7791826148c00d8e450f6e1f643d098c11cca2cbc595864918ea34e418297ad111a26b44a7837919461c347168cf9079a2c7a716d42705d6094c6e2828f0df661321bcc3bb06f12c7e3ec8649060a260c46a956524c639a4651871d163e371263ad8c11cca148c18697370f620e14c628dc50692255c21185c7025a24842a447799c8a1edc3d087790796630cae289b1264231d461097932a9a5514abc9521045603cc182803d08b605941bd8a6b249131d600d85e31c8a1edc3d084b5061a5cdc3d884a918ea))) (q (ReplayFast.packedGroup 6 0x49cc2ba804d03fe160c4d189a1053625844b38969123a19c439d8477306206dcc27520b9cf6482c6c859638ef60e141e89487317262cccae8233031e0fda585d96307a22c2a955c1c3280e4aaac4bd897280e31dacb1cb0b0ef662e41c298b304660fe21ffc38507fd50fe2df91f2961715f400d8b0b2b75482e1e6920a930317242918e751b1e1edc38e83cd130250fc93158e38f72651461a4b0b961639562be801a96172c2c635c781265d2c2e1e5987132b21e6c3bf877d18d6638c72a8e4f16164a3c4d6883b312a52946db8c9932c35fcc3e158e3879630b461a920b8f72482c947943fa87e26b2635cd951afa2f4c2e492910de61bfc3808d911aba31ac39198e2b0e31dec2be938b00354ddec38881119ff1e0c3c08189076e1bac2de41db8afa006c0ed937719fe50ae3bd938b90464d429bbc57d00364ddc411945ca6ef0f5c0ed857d003665643cd877b1cea62e40fe88eb1cf6565410595ba91d720acadd41db974a0f5c0ed45d98bb247e20edcba50afa006c47581db28562f420edd377271665644d6883b294a62540ed8db7284e32620edd959135a20eca5298950f061dec98199612b0e17f454f8c7703b65e7acb0c5dd09854e2e3db8781251e202c72785ef27154dde3db99590f36482c9bb943f135a4a3c616543f8b9250fa9bbd9590b921e6c6168bd125224fdc3808b8a91d730b42be801b32b223ac72895baa65f17fc9c548eb8afa006c5d288eb265e17fc60a532f974a15f400d88eb26ee1e049978c14a6ef121460a48eba8722f443db995927ea17bc29187190c961f5c3cd88eb134626844cd996112c2516c94f839f2fee14e42398be50e6213fc9bb8c2e91d7148c3eb87eb0fde1aec1ca839711d620f429c59618a461f5c4d0899b28b64a7c1cf97f731862f92cafc2f30ebd5656379983b2b2a1faacaed7273029656e465837ab2b31ec461957e18b7e5ec63c091f2ab77070ca0d4e51a45a174c2e495bb10563942addc82b0b7e373cac384c2a45b1ec4105922d2b7630cc38a97a72fc156ee41187b104163122aaac9b126425552a5ecbad05ae2e4aa09d09309c948b61058e278f623112105c5bf0f02082ca0985ff0415130e0e1877b31720e14b9199572c0a06b41a2828530290d062ff936684f71edca5e8b2e84171bcc2e485d30e6616fc3bd8e270d0a130c34786931b6e2c245858e4f2b760d041a1813b027a655c916820b05aa32640598195286235f412494a5077e09eaaddc1c30ef606b4beb80c9070a655c1a29815047256ea261ce270d0a17242e985bf1ca636f434397a71cb20e140e187330ef6655c2618345035a5f5c8ef823901fe56ee33e872b0601130e58a8b170ef60d0c09d813d245a327410580b3032a6564a1889a31b0222ac12483bf2f61082eadd90930986082c28a86d1046619f2addc67b2b761454a89420b8982130c36f847d0a2a082c33e522dafe61c3c96a80cb2fde48b433d4e278de61724411879b1c4e394c72f87152f4e1cf44bc894711cd65660658195193a50c4a528d80afc31504be54e27904652fc38a87b70b92174c2df879b03865f842ba87d506ea1504cab82d52f9636dc9518e26afc31c54379899512ce1cf4bd3c2d5070a655aa5fc5c930a652fc3898e5b288215d471554bfb0a6172472a86f30b7e1e6ca5f8995131e259c41d873d0e761fb416a84ed2f4e606c65054bf9caa16fc3cd877b0aea38aca5f87d506ea1504cab82d52f9552fe58e8b1b0e661ee472d98b9070a5c8c10a820f042e655c0a5814d05aa145423e97cb297e1064bf083009c3b383c70e86891c2d583e73b960e8b4f494c2d3595783860fdaaeec68f0d0e39f2a3bc1e5285d1a8eaee86a286470c8c597542f92ca55cca41450f8bb2617c28798aca75f1bcc34997a1275e1d0a9e8c2f928ed24c6498927b285e203441e87670d6e4f42caac12132a7029c0c659518c025812ca7c3d9102d5b1e23796c6b29b178c3fe594b8bea1efc9575949903e4e0aca3c4ed258547a641091e8b28b17cc9fa59438be62022ca0c5f3101a26644d6593f887e138ac9ec1b332774be4b1b5939a15615148bc53dfa7721a249ef413782be043409b5937a4d2108cc0b5935992a561c65059018a8a64029dfc47b0a0212e24b8c7db12e214a49df54fb88aa53eac99c835110205e2732d4330782079473289a0a56b140439192b4aaf720f4abd5931af424c6c9fd5243a48604e2c91c707324564be0858846b25b11d44b4540b8dfa502ac4fc795313d4a963f292a4b0971174c255765845e5d92ba3c0e52e8d50de2f99436aa7b0f5ca9e54838f56520aa01c7bd280562563d39894b0db1c1cc3652698f5649a2a31c6fd28c554960289524b2231c14c88553b809a54ea274c37509d14f063cf93c0ad1f00ecb47592b810614724c9c2eb132564a604186b4b1a711d42e184a0aadf1284ab798d2aaaf1a24aab93b8a67b1bf4a3181e52679649e0ad8846b1a310043b0838f31a1649617983f8b0e71c343fe47c38386179c065870f2fae06a408d98728e4f1f0c39359238a261d82c90c50109c1647e1dd8cbeb23b1824a09591b90424a6ac8cc2390801350634786891a81645e2f498dca7ab4f5425159158bd66302c89c5df0e1612a2c88c82728b1643e2fe852f2b1d6436417984eb21717346f159039052640ac84c7130e75) (q (ReplayFast.packedGroup 6 0xe44c27974f0a3614643ae98430d612cc6c468b30834b2fac0d281cb10564c840db92690d0a389c3c0932f194a4a3c60d8c391d0651946064ca5879656ea63bc275233d2cce38482f9288d2cc62e9932f1b7906964d6883b1c4e06dc9fd85bf034a381c5998b31312e62547248dc727b22a8c6c494a51949069671381b7135a20ec9a493fb03966584bc3882b1836070c4d6883b036e389c9fd98950b7e072c3c0877f0efa1decc3e8aad155606946af94a518f60be463b9870b0fb070c9cf81caaf0f37ec0e5882b15c62b9c71387810efe1df43bd9787038635b41df8c8b05f231dcc3e59619c4e17245fe59599c52519472c54b3901a202c36294b2b1c706242de58d1b132072aa06d3fb1346242c211940d0c2e5cf2c4bc5c50b92381ac46c5c90b9636aac38c70930e161f63848ae715c661c617c98d0b0bf1decb89c3d52e254e7e289939ea6bb140423d872326ba1384bf4909330d9616e29184230b8e1522c27c7092e9e1d82351c4750b8e148c37d84230fb21924a178965126a24cc990890b12d2247493484a3093a1c642a4822908c203b40af86a2b0471dfc3be973eb02f108cc0b9482935707f44d557d9912e232a929c38507ae63128fcc2eb0519072e5fe81cb183647e42f78781296e30fc71381b70df25f64aa189a32642494c8fc85f5036e30345f5925524d25fb63438c38afb331ac61351f99c4e5f64bf681b7187e1bc43c098232a8662549fd934916662cc46e385bf23f206246c483bf15463292c11d253187e1c544cd91db101a5f64965981531622f5ac0ac3cd18722c2c5d5420b8efe1df41059960afdb31acbecc1cb18355f5e1df8b90a4ab1e041ffc6052b1d072e61f925303960ffc2f98c2687ff494c71381b70fb22ff42e493fb1346266c1ff929f23ba1b34c0f8bea87ff072c613896724aa0ffa9f4cbd728ea2eaa92ace2724a6072c38a8999135a20341e588010f6220b427681b70b924fec4d0891d0a461dec1c298b907f2506c3cd9255025a06740cd97ed0a914956119877d068a605414381d3284e09fc914821887ff494c0e58e270e2a26644d6880d0796252c0db86f90b9220043d8882d0e7e189416a81af07fd46b637885c1084611d44b284f124a9226e3bd945f070a0f44a43818f11353a0e3df987c8397072c7134d03870a1dec1e899632e4662e4b5f8e828397340c0e59253235a5afccb18bd6a35b1e6c8d687bf0a5217dc9fa93e91ada16fc1e884c2ad7f1e04300958ea35b0e143bd8d7507a25c8cc5c8e83ac0a6572681d2530e321c5438e8e831616340a0e5cbfd0b9206dc3079253063e1e6c9fd899b23b623448d68beb039630fa8d6d4c10b9206dc2f38c3f181a2e44a2083bf0d5630e434391aca8031c5440653ef8efe1df43bd838531720fdc1a298a73029494e623877b2716309c1ec8bfd2d9e48d62b98c0c91376574c5c426d8f021dec3e2991d0c120f9cc2d85bc8397268448e89a312164c842e485230df21f5c211981f290649a4a3f854903961a5c34a826d02be079c44d858a9547032c3c0877f0efa1decc56940128120d0c235833707222a8a905c687321147662f391ae9b1f04340ad96be9923148cc114c77b0520cdcba741b7836e30c21edc60b07b5260698f8de6868717840659409315a11ac4c081ad068604f4551d2d5051926060de81c12fb1076e4d08953134625843dc879b0f061dec33998010fa906de5fb8e551b1e1edc0db81db1336476c4c0871d100e498c1e68aa3182a62c45e84aa38bde17dc4b78c06930347645d2496f8f02563a0edc781265e076c6c787b732b206dc3cd896f18ee35f4a528c9892df6564c4a896e83b76564c4a81db12df099c4b7420b8e1e082a0edc79b32b2363cc4a87b7036e1e0463b81db287616fc60a9407031206945518a9f1301076e0ed8c9898ef62542e493f50bee1faca1d93850bde3244ad48c76a3b32c2c0db4e7b90566312728c17319552c2e1c283d71615363e0db8c350afa006c6c7882327dd38de234823d0d69363e2be801b0c0630d2656c3d924691f0e0e187810efe1df4bf997f52fae1f0c1a1985f220a0bd428a4cabafee2f96929989496171e0c3bd980c931f6234a524981a3b218ac4ce496f97ca53045c543df8b920f7a105d7f312dd076e3c18781312d06dec3881db32b22c2ccb181b7041639d46c787b70e3a0f3493189ad10766254a528dcd1956143c72a420b9616082c4158e54898b013c026940284172c2cc3887b1105a06dccb181db32b21e6c3bd84c5131e260473d98b9041632b24c0d9590f361dec4c08e51079a3644c5c8cad83fa56524c7cb0b30e21ec441681db0e361ee4cb199590f361dec4ca898f131a258441d91db195a498c72883cd0fd61bcc6c84cad9cf661a4c5c44c5961661c43d8882d03b61c6c3dc81b732c665643c083cb098a263c4c6883b23b662549318dd31b2a4d9ca52862d30be32c2262cb0b07da0f2cc3887b1105a06dccb181db0f021dec4c085751c6e17f42b385dd0b6a131431e49818e361ee4cac831f0f36498c4d6883b312a26046c88dcf294a143c65649818e361ee493189b112ce2584379868f307660bca50873d0aea07fc2c0858305b6488c00288ca836f30543cd995903b661c45859963130206dc905882b31c6006a0dbc71b0f72192c2e485230fae1bcc34795950fd6) (ReplayFast.packedGroup 6 0x26ac5ec4c73aaaa2cba4d5c8eb0f6230740d281cb0316006c3c089aa989b1be434492cb136226b4990883b11ce4fea598c71f15c320acacf49b9888a1382475c8eb031606943db81b70df20b643cd8ae12886202c4d8932111ce1a244dc4ae191d60b641e589b925962a8e17689ae9373658c5e949ab8bba0ea2475c1a50396062c00d8781161623aca1f8b0b11d662c40d281b705b2072c0c5801b0f6e4fec4cd87c323b6201c38e990f199523ae0c581a50f6e4fd416c81cb003606dc47593fb1336476c597880718321c74415889b199923ae0c581a50f6e4fd40e5801b11d656ec415922d183123ae0c585d3034a1edc9fa82d90396006c0db83cb07a2202c6ac9555194a35fa1d4c1893112611a176c95312be06940db87830ef65254c0093b885b306940e5818b00361edc0db87b10ef60b641768bad07ae2c2cc5c8c3b03fa1a2438c867312ba257c4a889af13d62cbc5f698c318810bb60d2818b0f6e0bb40db86f92e364d241c2899b23b6202c1e5871505b2072c00d98c5075220ac3558b0b17510ea60d281cb0316006c3db81b705da4d244cd91db10160f2c37c971b0e2a1c6416c98c50f8620ac4b98b0b186d0b660db81a505da1edc1e6871d101e26b441d934913624c840e5818b00361ec41d48a03140e3104aa682db05b25554c0798552ac647645f6472582c206ec95e837a875306940e5818b0036070c1e682ed04961edc38e880f135a234c1d489b1116220ac52882d5056244340da80e32a19130e300856685db1ec40db81a50316072c00d84c305da1edc18f879b1406281c39288eb18811c9626187b1034a06dc0c581cb00360bb43928bad049626ac6528bec935706943db871d101e26c499081cb0316006c41581b70f621e6c3bd8b3313d6520c9348b93187609bc342871f135619f2392c82b24a50bb61e583cd072a2eb41768c41070a20acc9244c3834a072c0c5801b0f6e06dc9fa83bf15460f2c1e6839509860bb463585b78e4a3062261c77b137226dc5c38b7b3172177410885b709852a8e0d2818b0396006c5518725154606940c5879b0f6e06dc37c9443101655542e993f50396006c5708dbb16262c441054ae1834a062c3cd87b7036e1be4a2185bf03965ec400d4aa3834a1edc405818b0f3606dc37c94432aaa174c2df83bf27ea072c00d8781154647cc64d4aa3af62329463948ebaa9a5e4caa285810b062a8a3e1c57503490bb6abc8b2e83172cc45c1879b036e06943db840716623134475818b03960c7c3c08ce3101633fc1d6838505da38145708add0f8636a4933932f1bf10bb63db880b13624c8437c94430c925534bc995452f2a54840b2822b01e6117cbaa82ed2d6d33fe17588010f620e141eb83f907ee070c4164ce387960f345fa8b9d070a0baccab48eb880e31343cd81b7034a072c67f8ce316621be43db88eb288616fc6c48c85245606941c29321036e1be432487b10f361e0426b8da3220a0774bd086630d12123c70198df2a7a33826c4c82b14a123ae1e588eb17e9338e3db899517ea27544ec8ce299ff2cc417c8b8296632cc46264ce390565fecc144b31880e06dc37c879b077e4d4c5984c4d83162f22598c1a5080e06dc37c87b70f361dec1df93492b46266c38c91db10160f2cc5c8b9d042e2fe2551c22b01e6570a528c38530511c964158b308317062c203c7b117fd062e0d287b7036e062c9fd899b23b6201c38e8a5083175c9c5c19439034a06dc37c81cb0c921e0c3c08407031616fc39292ab19c11c963db87d90e3a091c40389b112d211cc9eb4407880e2fcc2e58bdc880f101c0e58ca517e9101ea1c81a5036e1be43db879b075a201cb8d89b124062fea1d6c7150e3a338a176d8df06f6101c9d288c683970eb40e581a5036e1ec44d6883b0e4a39241764a51a8722e724b9d5f9173d1dc65ec943917591c964ea89d917fe2f24a0e93fb17ba1714ad98bf2875b072c4d6883b034a06dc17686f9283a550c9fd934917ba27544ec85c5077e2fcc5518b8285db06943d8857d17fd072e0d287b7100e1c740e58b0b0afa2e720e5d2cb0afa2fe20d2c1a51b12072c2fa83ad05d9072e60681cb05db1dc414c93e88397072c3b887251c4e06dc0d28d8905da4d244cd92050efe1df41d685f3183647c4242830b23ea05ccbc48197172225cc1e593ee875b389c0db8d8905da4d244cd920523b64b2c1d6477185da389c0db8d890df21e6c5fe8bab19fe4d4c5eb43adb02a52ca176c2ed034a389c0db86f91b122ff4aa1899b240a476c94f85cf294a072c3cd8bd7077e4df460694d72596605440694430d861c743b891dd14a2293462683ad19e1535e2f98b9113fe28045d58c1b0e3a0f34a6b83aca6fb06946c487bf0bea4b2cc0a880a85db52945eb8e27077e2ff45c881cb034a389c0db86f92a86268c48593210b9e1dfc3be870905da5e24129847326fa2faaa52cbfd19ff069471381b70df2550c4cd929f0b9e52946c481a50bde17cc67f8c1aa94b62c4a438c1b02e65122a23d2611019392637c95429c0f066425c4d89b1a2311a0d2d8d1188e06946c48c269b8f0f344064d8983963296c61882b0a261c1c3bf877d2e7e4d6417f93c50bce424caaf41a5984e06945fe4b31838632920d2c1b71c4e1e040d289a316624fea652c7810efe1df43bd870905f25fac2008337071e))))) (q (q (q (ReplayFast.packedGroup 6 0x268448e9831022e519458148d58d361a2434c831f1bb22d7c5ae8e1b022f108c29186f9312a32ac4d189a12642242c48e98572e7a51fcc2d811701da057c9ba47c3836e069434480d90f86386c72a81b7034a1a2406c87c318d6396a3e1c8d5161631ac34280d90f852c2e46a80d918d637fa46ac8d501b230024c7c7092b55235672a81a48ecb23540db81a50d1203643b288d5131d1f0e3e194651c55263e34280d9034a3954705857928ca37c246ac68511aa2cc446a80d9034a06dc34986851c3e1f0ca328e3e92df45e432d913091ab06dc0d2868901b21a4c6528e868ecb395470d459381b20bb63d88c48841b1774936420b841632820edc1cd01b22fba0e6cbdd034a32b42ba860b17bd062e349871705ae49ca06cc1b705da08340ed866501b207340d298b11616164c1e6818b178e62544d1932124d21a14aba85b78aea2f2a0c5c0d9039a062c2f781a50f024d9c00d85f524aa2f2a2c9c2ed0316076c06c81cd0bde06940db87810b262e6c9b3801b0bea49545cf45938cca62544d1932124d21a142ba897285db08340ed80d90f6262c458582b397b20f345d6420d841a076c0c585ef12dd083606c818b0bde1e0410682b3296e2f7a159c7b1041a303c0ed8665039a06943db81b7312a268c4cd932123b649a493186850e3a2c2c4b9420d8f8607320edc0d9039a062c0d281b70f0208340ed85ef05da4a3c4d8932113d615d42be82b317bd076e10681cd034a1ec40ed8575181d076e0d2818b039a083440283cb03b60bb62ba8c0883b703640e6818b0bde06940db87810d12076c72a8575312a4d9c5ef42b3a6ce006a106c1cd034a395406c91f50b7e47c40b981cd031617bc0d281b70f361e049b382b3041a1be49fd929113462f9c9909963166e2f4c61b898f10562ccc5c6420d8566062c2f781a5036e1ec461d868904190ace0c585ef01b21e049b381cd034a06dc3d8877b07960acc61d8c733172253c0fe894d29290ace3bd878307964c0c0c580d923c217bc3c0936723ea16fc0e681a5036e4fec4d189a126420bb44fa8be72e462cdc934814b186e1a1441585090ec908363c0877b1995036606c81a5039a062c15985f3003617dc2f781b70f621e043bd820d175a303cb5f996318762f6434483cd1995083606c81a5039a062c15985f3003617dc0db8ccd1336476c10683cb0b264a3c38e8b9f2d7e2e9a106c1b7039a0acc66689a105da1e6c18f81a5031617cc4d1932112ce254c46a8385003617dc73d8c372d7e302a06cc1a5039a062c15985f3003617bc0db87b1063e1e6c58580d9187633344d189a10b6e4c844b3895311aa30da06cc77b07ae62e410681fd2e461e0c98181b7039a0694a4a895d12a227ac41d818b0be6006c2fb85ef0f621e043bd8ccd140a2fb460787312b5e052c2b380d9087e0232666c5c927f50ace0e681a5036e1e6c3bd82b319c61be45d083d7161662e460b81fd0d121c64a4a81db12ba4fec4a888e68b6f20ac28493c885671ec460e8cff070a062c2f787810ef627841598bcd28ce0f44a43826304c256e4c5c812132ba5814bdf8566856706dc37c871d039a06943db831f0f36092c1e694ab077e0acc9318b87135a16dc41d8ccc99ff1c740e681a5036e0c7c3cd996319c61be45e68c1704960f34a5583bf25220acc5c385cf0b6e006a671c7b118393336724801a91ab1be43db87150d262cdca90873d0e765e843ea8421044a03cc2c188d4966f603c551d31b3129164e3db85c9255a498a0e6c18b039a17cc5f98ccd031607342fa81b70f622a8c5ce859307ae2c2c4d082ed17f12a8e0d2818b039a17d43db81b70f621c741e69263135a20ec2c9cbff17e22cdc9fd41cd831617bc0d287b7036e19243c08aa3080e1be42c98ce3173a1c741e69263136226b4c6f883b08e607349fd4ce38b263336c588bc88b272a8c5ce818b193606943db871d17e62fd42c99263079a340c5e4459383162fd420381b70df219244d889ad10765afc9fd99630b26637c5e44aa38f622ffca1c83d7161606940db8bf917921a2438c8aa303b64d241df8ce317052a8e551928e99975664a504c9b97e617dc5f84a918e461382547c3cd2a9929566b285c51acd26ae13e80eb04ed23ae34d82272f411df60a18771ad1621da1d4c69304f50b6620c949e839b16fc2da41cbaf2a4f320c5c8eb034a072c0c5801b0f6226ac0e68c9b05b226b4943896517da179c3be42d991d60b640d287b70f62201c38e8770839b062c4d58523075223ac16c81a5036e1ec43cd8a5515222a3c6cb8b2f0de21c54349957904f626c44d685832642259c94395210cc251242cf841d044e073404e81173219295647581a50f62332c0c589ab0a460ea447581a503961edc3ec81b70c921ec418f879b136226bc4d6932112ce24744c19287306251244b2859f013a045c35d86c308ee50e4666869304f61cec39e86610b0203cc27a822b039a244c44a883303ce0b5c52a4ccd8f623102665cb2f188131ce5f689eb18750ea60d2818b0b7e23ac16c81cb00361ec43c08c730b8e0ea48f98d828753062c63985c70b7e23ac3d8878107523072639c1b7034a062c63988eb0f62310447587b117da16fc64d81a50396062c00d877d8a261c1c3bf877d2e7e5f9423d955f04ba5fa484998f6993723ac16c87b117b126ae47582d90f62) (q (ReplayFast.packedGroup 6 0x354c6a286891a9938ae36c86e10eb9389e70f8e230d263852705c0e91bfb056c0d84df98036382a6ecd2cb24fa500a6dfc01b184d36ee8918623239136ce29494ba9b2f1bfc3ce868f2b264e326c4c4ff09c535fe396847b09d5359e391805700a211ec9624b678e461b5c263875a934f269c19a43d597aa621c1ea499d80a6015c2b843d587aa2f544ce8b67184b302c2fa8c2496cf534c5ea499d8bde2d9c5b2899c9acb4e6c06843d597aa0f545ea85ef282e12143c498e290b3024442c487f82b221fa6acc47b095e10342724d03983617cc623499d8312267267fc16b28dd0c3e3e5830e99c75124670c173290d337e493858c99a70f5440bc603102d332e38e876a9993172c9c64cad81ba4ef4a1648179046205a652d28f194349f44c34c8388ce1132245c3050f524922189c0d90fc61b8c245831298e71f8cc2885bc8d9314843df86c898d70eecb95480f8f7a203a2d8c7890b62204a5aec2152edd2cde29193e496671924c544b31903e1fe249bc0c3098120fe32486f9126e4d22252c83f0755127e25286bb093d2c2e32886b096071bfc2e5983e95c3625498d948294ab0be40df83d703360fda4d4d32128c51dae4d48a550ed6534252ad2630ece26a24a0c3d9103e633c3e380d9070a6274c5c48eb903e633a473c6f30fd923563829458855b08f40fa42a7855a0a9a44dc0a100691f0e9ff85a28f631be4a4b47278fc6604a34dc3d705960bbc0a5838d06d117660a68372880f5dc49fc97730fd90f6e8e9821709b60b221a1c0d9008601041a5430fa3be1a0c71b867c84db11d44b6405d90ce20cc02e8132839b1a1434987271cf106de23d9920834b002c0f340d981b20f643bd80d9034a06dc0e697f1003507360db857d034906de0db8bfb313203620dbc1cd036e069406c877b0af20f6c5f841cd86862fd20dbc407034a0d0c0db86f90fae0c3c32487b10f3609b40e68df31ace338412587170bb2135c6d193fb08ea24da2ecc6930df211ec2ec85bf0d3625e44bb8947107654849a48419077e5e64642469b8e2e1cf439d82d505ae13b4c0d8c848bb31c5c34993fb031649cc4d18c8505aa4c84bd0820b83ba25020e6c79b036e06941878407068609b434986f9039a295466493fb03161c5c4d18c6724e64c844b382d52f421cec0ee84f1051a032c6ab41cd8f6206dc0d28407068609b434986f901b2176426b93fb13464c844b089672a4215e434d873b09e2334c0e68da71b7e082a2ecc7c3036e0694203826d0bb11f0e1368407068606dc3d887c327f64d241df8c9e8f871e6c3d881b7034a101c1a1826d13462e744b386930df21c5c39e87c305ae327a3e1c18b17051a6e38b8b9c8bb31a4c38780cb0bb24fec4d1932112ce5484bd093af08320774339c4ed2fde12f22ecc6930df216fc2e28cdf08f61c5c25f84c109da1064c0245938196130e387986484db101c0d281b70d2603643c0877b304a647424285bf04da4fec0ee89a326425e821a1d42b01b10c3e18780d926ee0624a42430f9136036441180d9034a1ec43bd830f1c120f5491e86e1103215e43058dee861f176426180d9061e06943c1877b07aa48f41d993f706361b6437086eb04c6060440c859319c215e41a1459397f62e0c38b81a5036e1ec43cd878103160b5c2df84d70b8a5f2c5648ac50832164c01a45d98986036418781a5036e1ec43cd87830f021dec6fe8df915822afc66f871707aa48f41d993f706361b6437086eb04c6060464180351032062c16b85bf09ae5f2c20c85938972132c20b44c3b0be03621a1c60b19b90bb64158642822f0c7c1bd40d981b2045c600420b8f72076e38d8670837f1c24bbb411781b20bb40df81b7022e1f0c0ed8ccd2692069437c954300364fec1a180d90f62130cc29820b0d360f44a5f420b81b22c6c58e83bf0415130e0db81db034a1be4aa1801b2fc24fea1a1c0d90f022d945b38ddd1cba1764a038d99077e32e41c2834283b7069426181db0aea395406c8593288230f22c9c0d91821130e0df80d909861c4c62144c38f3606dc0d2811713464c8437c87b911ce197c2c1857d003610842ba896712c206fc06c87810ef619c421a85930e76130c71f4593834a1ee408b89a312c219cc4d089530f3606dc99093b911d65e8406c831f2d1e03cc9398c4283b706dc37c81170f36268c990865f08425e844d0895312ce25843e181bf01b2069418f8ddd03b637643dc871324fe4ee439e873b043a160c079968e837f045c0db85930f8606942be801b034a03640df88d50aea514c6d948d58b2606fc08b80d9036e614c9fd89a3264249a45f741bf8a0206fa16cc1d504c906fe0df82d90832608c37588d485b3069472a81bf01b206943d885132b0e0b642ba8e4285b3561c2c7811701b206940db879b0f021be432f894713424d242ba9407281235e41df9934837f608c37586e10e0e045c06c81a5036e1ec43cd82d91cc22c7437c8b030cbe251c4d0954327f6006c2df882b0a262b8425f992301925c7c0df939e9607608c3758707034a106472a8513293d0b6628098230dd61c1c08b81a5036e1e6c2c986f91caa33344d1932105b2197a551c7b92b352356383939c8f872a8c93447659342625234dcd9d199a361208bc7c30eca1e6c0db81a501b2164c46a81db063e30042e5869b0d321a1429198950aea) (ReplayFast.packedGroup 6 0xdec19580c126ee3c0a062c08f0caa1a343ca877f0692010cb2e8333011e1ccc36d86e50da64ffc7dd875d0ebe3e9c7ee882b1cf608ac0b3811924f2396c0628b7316ee39b47488dc104ce0a4c5b5809f089e3b842c28bba9b830ccc3c3879523be32fc1b5827307ae3aec684809f22090316021965d0f2a1dfc1a486d3011e1b6c3ae8e7b023249e47dd8fa7045620ac18f81dd0f0e64c406291df06d60fb47af80ef0c3e1c92062c0430dca1b4c14980c51b81396e37294670da63a046ca83bf27f232c271bc22b01de0ba25b5c0430dca1b4c14981f1020202324a6c655008608e497081f48d173d9432d8f84893f173c2e88dae866730d41998685011e194424f868b1d161e1c3ca82fd05e64a2c4a695ea8d1b08e417c81f48d170ccc24f942d0d12023c3c387950ca219543bf82fd05e60be40fa928b24fa0dac1e88d9b068e0efc9998e36893f0ccca16808f0d0a1b4c36d875d10561d7cb2e8653093e0114235842d095a12bc34586892bf619449ba8e5a8d1719447458b6b16de309c346868b245e17149ba8e5ea45f3edc75a8fa302ca03ac925449f811e1a1436986db0ebe140404786850da61b6c3ae882b0ebe13b4328922f0dca1b4c3288df9288239242e789a32642242c2119483093e3ec47ce81dd016609c43e98291197948bec2c8de09cf75364917834e866750b473d83330da61b94328865507160e140fb8e37051e49f41e09332a4fb32f43448cb69ceb47bcaa58c6e9b8316fc9ba8dc0866739eca1686511cea39fc3dc86d306ea1f5c37286470caa0e2c1c281f71c6e519c1478d9519620ef418291ef13420ccc70a4e7b86ea50b4047865105aa0e141f882f91c6e39ec93e8cb107823f8293ed4430d122f4c93e8cb6a88732f46cd927d878249f2a20ce1b0d12388aa1fd735076d50b674086511d1a1a2474853678f0e1e54328865506da0ae4a6c5203abea3cf28eed63d1e91023e6219367011d2cb6bdc8e80811f2cb432a9203063e47747dd808f078e07e4a15408f965a47747dd9203063e1e1c3ca808f06d60d3ca15cf7906523f72047c08f07a236740478b75165a47747dd9203063e59743c387950caa194c7ee832b06520eec7818f79197e0d3c2b7836f01824ddaa0ed5bf2c81505e5bc8cbf28070eec7b652038ca21aac90153ffacba1e541a186e50da619543bf83472aa60ab493c93f981820a4a901cb2d011e1e1c3ca86510caa1dfc9018d5506920d1c9fc81f127fe0bac10c836b07d657ac74853ff811e1b94a338d9d16ea3f74596965d0f0e1e5436986510caa3e9c14996451e720e5c7f583d7043234241b791050232027c93c53f98efe2cb43ca8347011e310c3c38655197e627c0fa836b04720f5c7d382d71a11480e5968fbb0f0e1e5436986550ca61dfc1e387f9105235341a3989f03ea0dac7c7808b043608e41f6804d085e3e9c7af8ff701de0584b38995a9a9b354c69e857d1a592cb60478c430da619443bf83852bfa1aac9b38f79165a35541e38c631fba1fe413783f11f4d2cb632886ab18864d9c1c295fd1ef2023c37286d30efe519c7ee9499165a2de43fc87ff07ce0fc40cb8feb1f4e3ce4137839718dd2de674081e5197d2cb67ee86e50da60f1c147829516f236741f195c91fd60e5c79c408f98861b9436986510de6023c1ba83852bfa1aac9b38b2d0f52519c7ee83bd07822f4c6cd8c6f0e261ee414782d52b012cb69b386510d5657f41ba86f30dca1b4c6a28d4d1aa61e943898a9d305e0fc44ca8fdd051e480c631408f811e39ac8ee93f91f763c0c9ff8b2d17894ffe37286550ca6533c0fb81f91f4e022c7ee92a12d620cac2168d1d2cc235129fcd3671885490619695349cd71e546e9c77f0691023e32886ab011d25361f5836a811f253470a8c430ca239d438980412cba1f9c37286530efe4d9c9fc8e7f1f76183c0e194031ebe0584a338d95077e0ef46588d452aa649e404780c10862374c75d8ff70ba612546cb408f811e123406192411d75372e01d82272b1937066e085c51b95370672685d11b8124de37186d3126d396e73585c51cb525364a687e718861e1c3ca86510caa56fc1b694d927fe0f5c15c82190106021c09f8029023603749b393f91e3e3e9c79c8ee10c1e070c07296831ebd2536020965d18861bcc3f386e30f2a1b4c32886530efe0c7caa9834724f20774355936727f25e847dd860f0386253c4a38f5f129a25e44d093fb0b7e4dd4a0b985301865f9aa0bce231c361c4cc1d873d0442501a9bac6550ca64dd2a04d8fb0cbd501e0778724a45f0e143c386e50f2a1b4c328865506da53641eb989f245e0862a01c6510d563f729ffc7870f2a0db4a6c83d726f94fe64168a9ca7df0c141de8330a7d30c1444653e59dde15147ce53d78da61dfc0cf87fea75f07947bc53a5833e12e29cecf7b1f5209c475e539b9ef63ef41968f04a6fb08dc9455377823200d29b3c65126cd4dd6ae392c8a6cf4d9c34986871d154d9e32897b31cfd4c0e39c8fa8a58b1e1c3ca82bf05760daa955c11926d549fe11c81f489373d7c24d8f42a4fb0c143d6824903ca4d8c9a38330a4ab3dd432d8ff2a4a71b8c3698653249311ac91ec4bf086148b6aa980c124f148ae7b890010cb63fba8f0c1212cc5477632886aaa20b584c7c74df99bf2309a73dc6e528cd390e2378b0a9c6f))) (q (ReplayFast.packedGroup 6 0x3f1419781911e9a056c0998109021649e40298f1485cb253497a950d05ca3b5c04880b704ce399cab18f6e85cb5434172894d2af23dbc1f78f4d02b653f4ab1c2751f8954360749562a98b0afc9de53f79e5e057c7e2810d129a2194099831f065e57f47b753a582be04ca172c31f2bfa3dbc1978fc481ab0b947ce80d51f0a00e4026821f274a3d347f893f729894e961728f9d129a224c06a8f851176219497a93a51d5e0644797819f294e3fca9d2c0b3274a592405f8f2f16f2064c7f953a58caa099c13894cb1edd0b964a6889301aa3e1445d92f505ca3b5ca868eaf012202dc1338e67274a3dbaa86c65528963dbc06a8f85129a224c4328fc5065e508c133950d01423cbc086813302b6558aa86c6e30da65f7c25c8199033e3cbc7a694b7821a52da172c94d112603547c288bb10ca0144abc8f6f05ca3d340ad950d007e027c93c81091f8a564e1978132aa1b03547c2894d112622ecabc950d1edd55e6028823f129a4bd432a80432bfa07d4a25831f04ce3abca7e964902a63cbc8f08f1485cb253444980d51f0a3dbc172950d9d5e4e967e2827528450b969d282e51f8922ee7f8865501e6039c07680f11f3a3b5c7578f4d28964e947e28f6f05cb099ca1140d585ca3fc411a928b01aa03cc0738f9d05763b5a172c44f2a19035606a83591e2a054caa28039257e21d4b1b40d5846a4a2c14c957910ee21d445d885f05ca3e7415d80d51dad0b9611a928b0532194432a8225045a3dbc7fb81f50d56099c39982e4929b21c4abc894caac70fbc7a6550d8ca25a9ca8753f78ca21ccc39c86ab1fed25367c2889f2ac60d5c4a693f71fee088ca86820103923dbc1c295fcaa1b3f947fc82a107e23e72a68c0f103654fde36d8ff90dc6194490b96a7277711a4270494d82be0d5c7f2889f007219549dd894d1fee118caaa959303923dbc02195fd047607d49fb8fc529a23b5c07280e12a195346029865123c23cbc1cb94d117a5564eaa082051dae534633784db1fdd25364a683571fca05ac029804d113e090cac98f6f039255041008ed705320a8406e8f9d003a027c19f8eaf089e5344420559384861954021808d1c86113c7f8884101da03cca86ceaf28963e729ddc21f04463e74a868ff6929b05ac0298651010a564c10e821f04463dbc7ce8ff7129a4eeaac9c0df010a0134328884108c65a9c7fb556390e2558aabcc3592ac758dc78a5555809a088c4205545809a012c7c283591e29543632893171ff1535e1fa8ff8a9a303b40708ff11dae0144b3954bf8f2a1dfc1a494cea977113c7c1950ea74b1b8c36993a5298552de0ad8132a957058407798ed05c150aea158fbaa75f1b4c3bf97c096e7038c0778ece916f1b6c3698b73116d32ee32886ab187e3a2465d95dd275d52a63448687187d529678781191ddd527e07781b0a92f194441586aaa92b599c7a554858082195432980a7023600d2a21c0e3287e034a955c7950caa1dfc1a183470692512c955543fa5fa355644181b09a27344c6ce991f1aa948b63ca83430efe48b295ed2bd0361505ea0b8ffaa807500c7a8542d88c652a2a0ec6532bad505e806866f1f11500e7a0866f1ebd4ffe7f7865b1ee14fe613982751ecd4df632d85451dd54dde75785451d314cceaf08ee8a627408c7fc865b1ef54c469018f5ea5e31b943ca943e818b1b6c37192f0811f023c062877f258d4b86a3198bb2ac944161218e429f0709045854e678caa49fa6e0cf731d4212547b74b799d5e125c7f843339e8609bc7a440c5818a0ccc121808f0e661b6c37286d30ca20e143588e43220a57f4234963924b2519c5bc8d131eda3f347e4804f1b8214f43b0937d07de3e0c7a4821d29893706afe8f6d24b220ac1f98f492c7a399c69e81e519512de606283851aaa57f404786e524b2519c6e04333818a0ccc5bc9311070a4b847ee5311818a0ccc3729311070a3f74a338d12a623031404786e50da60e1417c95fd051d2de60628333011e1b943ca8fdd266657f47bc9311032a0edc92c8d1316f23552689cd132625496637286d324b1344e1e083bf1a254c4619980c52bfa3de47ee86e50da63aec14a8275197e318ca339310a6670e1406252e1abfa52646aa51058ca2090c882522f9d563f1424a8fcca20b11b43584e8b8ca6577c21885e724a539eeaf18f049cb73a7c7a182711e7938de14981f49b2b0a8c7a04d4d846e0862346c23325150316047868d1b2a353406286e50f2a1b4c3bf834728ce0a3c6aa8dc1a82e36726cac7870f2a2dcc1f4836a9a9b1a3406287950efe070c1a38d95196235326cac6d30dca0a3c5ca4cb1ac820f040cd8f6d1f3609c475548b78ca21d843ae846f116d2eee113822b1ecd2dce328865505fa0bcc10c4b6b8afa323a45bc2370d611a36062808f0f2a1dfc1a3868d26ce0be445b941d18c522de3ca8787011e1a3417982fd25160dac1f583cb05f21b94a3380c5116e1dfc0628795068e355468983bf1fc11a3637294670efe03143ca8347011e1b4c147840107ee20ac1e583d70d1a353445bc8b71b3a2de4a0148b7a3de0f044cd8f6d240a0794ab28d948d1b32c465f8c6318a231bc37c977e818b5974199808f0e661e1c36d87950da619543298043018a533c0fb81f9069e579c10d826706d60dbc7dd875d1f4e0fb42b78fdd1ebe38dc0b088b71192) (q (ReplayFast.packedGroup 6 0x3ec406a80cf0db6485e37194129e2b066c0ce8f149ff3194c2a18431200a123425b97011d653fde0a9992e9fe70fd475e4ff18db61b8c2724f4d8ca23d327e2c4552eb53ec623595de9e9b1d5c9274f2f8ca65a8278ec5571e353c5e32984309e2b1b8c369865324793bde8119303201d3b5e8098ffd0aba3c6a757c7a50df250226e9d00f0c2e407a5bccf1d0aa2155478b48bb82d251ba44dc0530242226a45cc0912d861abea7080b689ab1b8c36d84e681ab13543078dd31e9a058c5bc88b91e5e035478a811311760514437928081ab035477b86af0082014c08c9279013e3b5c6e98f4d01c622e479784d50c1e058cb7d46af81aa3bdc6e988b90d5e1e4c7a68eaf01d23ec478a95bf0dc61b4c26085bb0952392c7f94fb191723cbc5bc8dd31e9a135430788bb2d9122e66e98f4d02c6135430780d51dee3dbc0ca8ed71f8a3abc07188b9012258025bccdd31e9a1abc7f984d50c1e035477b8ff108be03c47d88f2f1ede065476b8eaf16f23fbeb7897009f63135435786d30dc612e43c98ff302e616ec9d78e4b9c96398c5ff85cb17e5398e2e385d31839392e5f68be10b922f726e9c1c309a922ee2a585571ba51abe06a8ef7033a3d340b180d51dee06747a681a11d5e065c7978e4b1f89135606a8ef70ca222ec26a854b1cc6158c7f7804f08aa3fdc0cb819d03423cbc7e28f4d1d5e058c01b80e91172592c4288927108a11343118ff11ff21abc7d8962306b2485c9984ff781aa3bdc731811902ce1354ab180411fe64dd4a1e4e6389aa558c37186d30efe3c547318ff71fe61ffc26b95ed097155c607496c8aac71e1c3c9805300ae15b2a6bc07500ee2c2aa42c5bb1feb1b8c369877f1fe950f602086d324f204fc49b84a909ad4c16369877f0ffd4b166bd8c2689ab035477b96051e2a398c7f9804109aa4dd49648057031e3fbc7a685570c3e301226ac0d51dee581478a8e631fe61b8c369877f09aa3d347fac19b1fe9135606a8ef72c0a3c547318ff311761b4c328861f17ea304c60285c70aae2f8c26a8fee9cc7035477b81971cc53fde06a8ef70082195432993752b8e398e0ce8f2f1cc63d327fac4c10ffe135a7f2c05128793e760aa81132bfd3e164378d549cc7055406a8ef703423f147578e4b81d222e4982964a85cf0a941734d7b8ca2398a698c11924f1325e3a986aa917722ec369877f0ffe1b8c36988bb192e13047f987930b6a135a64bcff511763fcc7c28f2f0b2a1b8c3c985b501aa3bdc37287950da61dfc0cd8f4d1f8a0edc3ff8615160e35ec72583bd072e0efc6988fe51ff2325c1f3922c9f0b035477b8f85032a3aba7c2c0d51dee3dbc76b88bb1fe63fd40c78f4d0c2a5b0c97e928094331854abe48bb91763fd406a8ef70c32286245dc0d51dee065c0ce81a11e5e3f147a68eaf02c622ea7b7c0512909374e7f78c838ca2194c6414a19833a3d324a6d2f52c9122eeb0188b984ce09d41398f6f1cce3e72226c5871caa162a06ac44d01aa3ec4096822b044e3e74a5f8f6e889b22e47f880d51f62057445d8f150216374c099844d01e64d9c7ce444d8216012c7f880d51f62057401c86510ca6218c434886f257e113c2298fef089a152c0a248bb91723fc406a8fb102ba00e4029845f117621a44a68a191dae012442088931f0a3dbc196969702663cbc084801503ce226cab18eae91371954329803f11353e1645c8ff1129a117c06a8a191dae04b43ca877f0692035409694bf1f3a01247d8815d007219541a795e703f23e147fb82672bb5286645d886900a603547d8815d258a3dbc02191e11e5e043450c8132a58b22ec43492c51f3a22e47f8894d08be014c06a8fb102ba00e4196969702663cbc004801523c2210401f88931d5e09c40f352c581aa3ec409694bf1ede5a5c79792c52ea5253607980f11f3a535c7a648bb91723fc444b894d01e6039c45d8f9d1dae3e14a86c23314d70aec945494d807222e47f8845f01aa3ec40ae92bf00923b5c0278fef09b63fd430b804d1f0a002406a8fb102ba54341a78f6f065a253453581bb03863d32a86c31f2a6922e606a88b91e5e04347d88dd30d5e54d2a4fc09301d602da6e9c0d514323ec245cc0d51f6222e450cc32b1f8922e645c8f4d01aa04b437187950da61954329877f293e3abc6e98f6f06963f142b78275143228540c995c71fe6130462b8c550b8e314a6e9d49f01aa04b437286d30caa52fc6e9829303f1374e06a8795025a374aa4fc8b903223d3245cc0d51f62057409688b901de03a40718f9d1d5e3b5ca5f803f00a213448f096411fea3c542aa9490917303547d8815d117206c2357c651043608bc1158ff71f3a1d5c23786ae917303547d88887111222e44a68f6f2a1a0c7ca4f550d81aa3ec409694bf1f3a08ac0ae80390caa579c0fc834f1fee099c7c2950b05c23fbc15184cd1dad527e06a8fb1025a25347b794bf1f3a08ac44388c902ba0dea4a6c88711920b960ae8227065a0dea06ac65101aa0b947ce894d1e9a056ca4f88872a1a3fdc90b8ff8aa8b1becab8550d85ca3e74116894d1e9a03bc0ad95450072118c42253f7812202da4a6c2e51f3a4fdc06a894d25ea1b8c3c986d30efe06440c98fc51d5e13047f987ff04e603ac05b80911dae13442da84d70c723fe2172d3f7129a219432a82e51d5e00fc050944b1ede) (ReplayFast.packedGroup 6 0x6bc31e85ef097e035444a8051008a4dd496589b1135a4c845658acf1ca626647084acf8df21e9432f882b29512b2e9828c45097f02ec25f80d521262254028804526ea0dd46a38cb12bd206bc3c386e30ca610c49f58cbb0c7a17bc5659305159e321c04792cb135e254c569857527724a8c71a4ad38e321ee43d085ef26ea2b4c6268c990e02568c1df92f11af9321e40897f095a71ee42f793f515a52b3e0d7863d0ca22b3c7278e730a4617bc2e493fd15af180c0474acf835e18f42f7837515ae20ac5674ad78f4217bc349827b15a7208c0474acf8ca2395c32888232ef6023c9f08e84959732ec32980d50862123405d865115962b5c5698c871c1a2b3c73b882b1c2d2b3ea16900d1ef2058c078952d03c22112565c65301aa10c42468375285a02ec3288d4f159e2b2c4158e0f1cee40340b180f12a5a249c422858726620d640e64d4f8f3e4f7c37e86f90de232344128c88997736fc5fa4895abd206bc36d86d30c8a309c3ad8d7b204512fe25f889499631b8c32a865303ea4fac2184caf84364a2c9984c6181e2589a44ac6e301aa1b6ca0944bf817603540228051097e22548f081af034d316e70186891c0129ae613801b1a45225602880d5008a1b4c78b950724f204243ca877f0caa577c04586e327d607d41a59253212650b405d95e92fd2590444a8c57202e3c0c0e6967e912b1b6c369995e897f0354aef808b0dc6194c21893eb1a9e56fc10194d8858f3ce48068f1f039a6022101c7870f2a194432a8219058e0db20e6d66d200102ee06a8dd301762254535820307e6424c02880f718b605b40cd8d890da61dfc3ff804526ea1b6c37186510caa353c0fc83f503860fb4630942b2bbe11ac25f875f105a32bc6588e79039a5ffa658ccbb1cf932be0e18651196238c461f8cb50d0e32ba718d5fb31de35ea6c4c0450dc61b94369865305260a5411c92490119353e3ca86550efe353c1a34c6198b6066c37286d30caa0fd41498c611a9f07d46a3c08b2bbd31861fa81c30f0e1dfc3698c5b0ffe066c36d87950ca60d1c630846b09a210b440c986f1059318636d86d3285a1d7c62b90171f763f74800900d1f4e3aec0b2822b009e03cc13984971b91316e02880450db61b8c3ca86d30caa1dfc78b95df011611ac9f5950703ea49e41a6810907ea0fcc3af964118ae3eec7d38f03045654d253bce3d1c721a3c3448e30840702ec6e980d5283a16fc44a86db0da619540cf819d2bbe022c1fa83f31cd61d7c0fb964114ee315c7d38ebb1f763f747bc827304063c0a62bc6512c76353ca5486931a8d29de329877f1a7210c2535c8950176374c91e80d514d629dca0e8ec11dc21b6c3ca86d30efe0fd41f98ed506921d7c768832b2c1129de78b8a770c62424c6c44a7794d63b8453b8f171dba3b0437286d30caa1dfc1fa83f31cd63b543ff8ecf25423b440fc832b1d9609bc6308c570b8a316253bc0450da6194432a86530efe4b24ae381891daa1ffc02a80571d9a3b6433783f31cd629dc5ad4a6b9f623c5244acf2f01a91636089960a8177374c91e80d50ca63b24b5080ba84071b943ca86d30efe0774196834b052231847578c5a81773ec47af8a6b1e7a08a401d8051008a3d4c23082030b1a3d0c24d8ee301e602ec44a97631e16046493c809f1cb60d647a0949d249f0c7cadf40bb81e63dbc7918851122602ec9278f568177194cb1784311d3e123404980baa49f194c30e8fa909f516361018f5300a2011432a86530b1a03b474f809f006a0464801c3f126cd16365358f3d2a1a3d041018f6f1ebe3d4c23082290076014402286550ca6163474f809f006a042408c8f0b02b254ea2c6cf41009a3c8c7af8f5308c23cf4114803b0ca6024c2c6884125ea3ef6b7684308b1b05941f88f4484073d7c7a984611dd2080c74f80ed0b1a057c5358f3d2a1a3d040268f5f045200ec022865310824bd47de8f231f525b427ded50d1e82014432a8653014e478401a8f0b021254ea2c6cf5304063a7c0768ee91ebe11845358f3d045200ec02880450db61b94369849b0ebe396c1488a2d0b1a478478581530ca63ea46e4458d945a3a7c7748f232c9221440af884484073ba40af80510ca61954022809f006a04247748f531ebe29ac79e858d01e63d0ca868f410392594c14c8fbd0266218c44e8203249d3ef61f895ca9e773cf40848ee91e1654a47a488632b25163632984311ebe29ac79e822900763d4c2308f3b257e24a44228913091a12dc7ab8ee908c2194430e854309f639dc2c64f3b809e493a771cf451ebe1f4c7714a6b9ebe29ac7a2822f1f623d4c23086550ca605943e98ee32896399c74f82670862424c076848d1ea2013c6e44ee38db61b4c24d875f187d29ae7af8fb11ea61954329823b2bfa588c0fa831f1dd2057c771962f0072099c23086e50da63a7c14980ed29fa55545358f409dc71b8c9f58f169ba748f47b080d51e5e0354a048ee31ba6070c79d4d4f8ca2353cb1d4f3b8ca6136ca1e8193033a067c79d8fa9891a10c279dd42d2006403c8118ebd1e763c14027803701da5b440af8851108a5d741168fbd07de3ea2a1ec6d30db61d6c8079023203218749624dd383861b4c36d875b2046374c96254099f6203529aac6db0da619443558f830ec14c0e0a99490a5031bf41df9354a49f424c7a8523d81aa)))) (q (q (ReplayFast.packedGroup 6 0xe7e0718ed901762b4c71b8ee10cb61e1c3c98ec30ada155c60341c980c6019c71c417d81c62b4c0a080bb1c6e3b8432a944b1d96196c64184cb02fa3b7c30c8ee1017607242a281a11d8107263288e010a12583c707417d9dbe02ec76e91f502fa226c76285950a8237d20bec7870f2615aa0a0c4cd0da62b4c0a0877f03321ffc05d80512b921e4c37184d10b6a226c01f809f24f20424a868e370caa512c07180630f0e19442b8817d073e07247738eff1dd63bb477c865b0cde1574717439f96e63c6a0e4c06300ce02ec2a3813510c621a447d88f5039237d470985cb0855072605d841927fe5944345417d9e3e3de47018f031fba40042ae832f292105060a08051007e027c93c810915a6543471b86552896016c031806700ca037c05d803d0f0e1b6c32384d1099a38ec73990011e3e3e3c79c8f791d2a10146988e5703923c0c40c8feb011e200c4028e770266218c43488fb10f620bc44b8437013a026c90996770ab217dc4b4865d02fa0e7c4474e779e061954a258f79065e3f72739c65515a6512c71b809f09a2133471d87950efe1e1c3c98c732a1a019406f80bb08321b6c72b8819011e037414c8e730d164ffcb28866f1206228c1034e73899a13443c38793182a17dc2b38c069caf0afc06e4e3b95a6543405d86511f1a3ddc7ff901d0cb619bc6164e3788de3d320a0c09f00a200fc93c87930f2a0504095810903422dcc26884cd1c6d38e6b7081449c6f0424031814300ce21d443788ff110638dc7ff8615036938de0a080bb080a2de421b4b738282018c03380bb09a2133476b8ffd028a1014b704ad381de03c43c9879516e62b4c7d08051013e00fc93c8e37028238e47d18199034204aa71cc0ef15a62dcc0788fa11c6e014401f809f24f2042471c84d11f4938e630a81b5110621bcaf9854b0aba320c7cf4e3780a200fc04f9279294a3c3c44d8f291c6e38e40528865110a06d271cc051007e027c93c94a5025a02ec20c93e49c6f3c3c2688fa511361e543bf87870f2631cc30786151f4612cca6183c70bd9383610d822d045238da701cee109a2407264bc651192d353ea4096d0897f0434b3a42c788a64afa101c457257d0356c1981388177035479780d5097e194cb1780ba837f1954b0e944b266102ee7068d4f04460b1c10180d5097e507405d81bf1f12188c70141bf81760b1c7068d4f0452080c10d822d1c6e019406a84bf283a06bc1ac81bf07e2576271bc6e50da6195471b8f66837f194432a821905320354a8681bf1dd63a847868ecb29ba47f4b1b41bf8caa07d40df8e8b2589380e0348065043619547768ea3266257f40fa831f04ce38e26a7c2c71c1a01a4032821b0406035425f941d01761954b108f031a9e57f40fa831f04ce380c75d8e39a9fa5aea6bec0f92989353e034806501764cc41ac993d1e3d0b1e706820301aa12fca0e80bb2c46424c998819706b2353cb1082c69a9f588c998835900ca08a46a78d7d1e1a3c9431196c89c2f0e14adf4e0d8406035425f941d017606bc71d95d90c46383407783f11f41383605d8e3b0406035425f941d285a385c71881630ca6383401c884100de4bd443289050862035425f941d1c2e02ec3118ffb091a12dc75980b9001e004cba28573086d383605d8e3b0c46080c06a84bf283a50b470b8e3102c60dd4329962f0862383471c8eb3091a38f6b8688409c7703543298fa9097e0354a0e942d0406385c71880bb02c60dd406a941d008a194caef843100ee12dcb1a8e39108201bc97a891909ea3fec75996d11e6202e4b8092111db6155c8f08f189c7300e401d80371af63a62718c89506b257c2701c0d5097e194cb17420381aa12fc3298e03040638c4b178eba9c6b04344234e3181aa12fc7018203017650743298431096e3acc75387d30c46179c6134e038f0e1b943ca86d30ca2195410d8e31045a08bc11482231f2e3da47bf81f703ea52fc02a950d1c0659aa718c21b0caa3eec1158221044e3e9c7c78f7900aa54340fb94bf26ce380e0cb92aa8407080c05d816301aa12fca0e942d1c0602ec074803701aa424cb7b90009c07035425f941d1c06080c05d80e9006e058ca1690932dee3eca706cefb032e3cc2701c203016603543e98e8b184d080e05d80d5097e5074b108e032c3203a401b878702c650b402287930ca2188c7da87d3045e383470b8ffb009e542c420885110ca38c42b98ff92bbe3b6c03b808b23c2080c2b694171c7538c636d86e329fe3c6402991e109c9385e84980d49c1b02ec06a84bf283a03a4b2f8e0d21263fea706c093006e194ca8588511f79380e05d80e9006e058c06a84bf283a194c2189093091a065cb2f809301722144701950b0c463fea701c6231a9d374e116822504563de4b118fba802300441004d8984864a126bed62326623dc42ab83591e1935ee75096231d4d353e11782291f6a588c7b94d478ca21a4c3478b3e9a63014c6984cb188be13d49728586897f035432996a1097d326610e8f7c990f06ecba682e0897f03547d884be95a703bc0748ea4959f155c92244bf8db6035425f9216912b013c0268f86897f12fc05d95e9112a309a565cf1d1ff9225605d8895035e1e1c31e8acb190e023a565d305097e19445658e89159602ec0d7863d097e0354022805126ea194472c8e191d06180471d4acb8176) (q (ReplayFast.packedGroup 6 0x1e844ff48918bde0f844488a0c93db015402987970f120dca169c05500a21bac36f82d29123015c02a80510bde138c3989207090a53d49b282d305aa0f2c4f285f313da14244fe8a012a9a27c202eca0d13c217dc4ed405981f20c02005c059001a002c004800700b60cbc02e94f6911f00dc024960685c30a8c17048058e7211849d4480384660fa41b4468b8f8e4d4232ec22b280d15c619690b289d31a4c38a86f90f6e4abc4d8971b04f64c84ac541c98df656b20bec14101761e4c3ca86550efe05f40e48f0b033e066c0c88f1b1dce04ac78985470ab23b0c07284e91e1e3c7ca258f0d2432196cb2144e98392039c0728f191c6e3c3a215c7d325750ede7d180e51db907260a0817d0392066c1db90031ec10ede0be81c9032a05040cd87950dca0edc0d086d30efe1ffc7ab80bb1e8603947648559027615047a486e50da610ac1478f3d0666315464683bd18cd10ae3c387952c460d3c1b741c982fa00fc05d86e30f261b943ca86550ca61dfc0e4944b085615c4095865d033e4f5c90c85bb076e13a47608edd1daa3b2c2a2832f14ca342c6908d2b006a0efc2e580c1018631c2274c79502fa072421585710cba1e4c371819f0b761dfc32a944b24324f5c07384e90f261b8c2dd80bb08321b4c25c8e4b200913a632a817d289602ec05995ed190638dc2748efd1dd6585478185412e1513a605d84190a8a13a48008fc91ee24ffcb2144e98216155c274465d8282018c05d8ee91d92151408580e7026a3d4c43195ed190621bca818f508ae31954a2580bb08321dfc0a0879503223ba479e8ec91e920d342a2832f01ce34947a98e37262110ae32a817d2896050403187930f2a156409581911e7507263c9877f02fa02cc0a087950da607247a18ee901ca03cc0858ec91ea613342ac95ed1ea204ac0c1855703321ffc27441c982fa1b8c3c98795033e06449eb85bb025615640e485710aae10aa2b8c54b01ce03947d08c830aae3e7a0e4c0670ae210ac07380e51f4257b40e4442b9d9e3b6421596468ae31e4c0be80b300ce1e1c21a856d03920394760810b01e613a22acc03f0caa194c7f244e980c6019c05d85452a5e379c90f96df1bde37942e186fb0f3e1fac93b9840839302ec20c8eef27ca3e8c085921f1bde17146f2417d8282018c05d84190dca1b4c0be80eb09d257b464185591f3e3d0c78785570392067477793e50526042ca9780b51901072605d84190dc61b4c26081c91f4515669b3817d01c205042ac950d07de3b222acd36709d238dcaf68c830282018c0338065017615641f78f4128063d44202855708765b9c48180152d1115669b3814107de3c2a274c17d01d603b40a08f531f420fd480741c9893215046cf417d82fa3ac42158eb301ce3a5c0be8eb1039213a430780670176106437186d3099a12f475b8e9b0f0e1e4c32886530ad61554b6d8ebb0ab23a747b793772c5515662aa80bb0226582c603842317bd13a60a08e9f0c5e13a2215d5ed190507260a08e9f017610643718793039206740c794851d6907260be8eb103923adc2158c8309d110ae05d841926ee3a642158e9a89d3136c75980e71d2d10ae2a5810b00c653ba0e4c17d1d623a6c03387870f2617bc2b58e99021602ec20c86510ca65b6c75d93770aaa13a20bece9b02fa3a64085842b0aba02ec20281c8885705f474d842b1d6603cc7528e990216050474f806507de52fc75396412a6910ae75b842b09a23a5a274cde92dbd10ae0be8e9b0aae03947528e9900c63aaca48831f065e533c750417d9d36155c0be8eb301e63a940a08ff31d3d05f60a08e9f0176101474d806300ce05f474b80e51d4a38dc75d842b1d6e18bc0c78e9d02260514438887911e224b49b383751af6113432d984b033a10a42e68eb4885710d436d86e30bde13aa0bec0bb080a3a6c7b78e9d022607220a0c067017603a40718ad3028258d474b8e372a1a3aec75184cd1d621014337817d1d3610ac74e811309d210eca8f95f289d31334758855d09a23ada215c0bb099a3ac42028f6f09a23a6475b855d073f5b944c2417d81d2050456996351c6e3aec0718e972a1a3a8c2668eb10cde0e7c02891e102f90e7e05d865100860e7c59d417d828203a40718e972c6a13343c3879302fa58142688566873f196c750417db0c6050656980f101be1b943ca86550efe00fca25814118c23dcc028809f2a1a3f347c4817d08563cc41db839f1a62395c1a68efb1fce0cbc1cb8bb088571954a258f730176106437186d32b923beca1182671c0e03321cfc0f102823c646308051007e027c93c87930f2a04ac1cf886f110606d40d095e8873f05046308051007e027c93c810900c6050a0bec0f102821954569944b1ee63184028803f013e49e408480631122225c434817d2a523c620becfcd007e34c4ac98efa828300fc0a0865515a6512c0718ecb02fa0e7c0298ed9017638dc770865b00ce037c3ca877f08561564766823306b20234768816709d23b022acc0bb080a196cb2888fd112623c4b3b8429063e1514adf8ec08857050432a8ad32896038c765817d073e226c76c80bb1c6e3b8432d86e50f2a1944282850708560d647668ed5076e594433788fd17a6224cb3b83bb2ec110ae071814101762b4c71b8ee10caa512c765865b0f2a1dfc76892c509d2187c76081a11db9) (ReplayFast.packedGroup 6 0x26ec56984910de61c542788a1f144262544d189670e7e0b5c3d382d5007e010c517828d143528be24886f3007e010c1468aaa94431244379801f14862a0c1e6977f15a6298250fc9d5139e2786c4a899b253e278241fc7bf145d12465468a1f003e290c54a8a1f14422a545548a1f154a2b3450f849107822982248c2470e3a297c50f87d9269220fc4d19321155e12448f38a60955f4d244d188ab14be091c38e87d9107e11d437f827d03ca62c45334aaba5de4d4a552ca1f15492aa650f8a9514ca2a9600f8a4314422b349408a82952b00fc021897e94bf287c52f8a8d943e2b72542c2572c9d29ee1258cca8ed70efc3b54a5f807e0114c368a94945f17d44034a1f93f62b4c00f8a1f154a1edc5268a7b30ea2aacc4a899b240a2a145469727145e23945a34a1f807e01144d688d310766254c368ad3003e290452f8a8523de2a04b938a1e954b00fc0228aa530da273a552c01f153e61ec4dd4a9f803e26ecc4a899b253e0f344e389e1b162521c9c889e0950b0f34a304a73808200fc0e185dd0359299606c933e94672f944b24a2b8b921e9c37f93a312c9289e95789e9a4c23712472c4230ba60c9a32fd09f0c4642e229dd14515010f864d8896731e50d0e38a873c864f50cc98d91e686471eac35143038f4a4e0202ec04b1fed007e00f89e907c201ec03c807d00fe017447289a313364c848ed92cb0cbe2b5200fc9e9064e0f8400f83230f3a1edc03d8079007e011403e807f00ba239462693f51346266c99091db165e0c0c342950916a22c34c368aa5084615d405d91e715f227d4539430387c2007c191807d00f601e403f805d0f6e23944cd91db10160f2c4d0895313464c844f4879d189a192419382670fce1f64c0e87d506ea14ec2a0898306065e8c1a18a2693d30f8403d807900fa01fc02e88e51336476c9658323159a2cec2ba929d15e9239600f83270e020c8c3ce947515a62db2193c32713d22882193d475003e0c9c4f48a1b15a64bba193c3e1003e0c8c3ce87b700f601e403e807f00ba0c9c4728a238e2a1bccad148e5807e010c511825326760bac4728aa894470c8c50f8a2b31863952193c07d00f601e403f805d07c2007c19186ff2e361c541938b1b14550c9e1f087190e2a4ceca9e8b5086470c8c4f48a2e864701ec03c807d00fe017400f870115c61e9c1f083d706461fb44d1899b2642476c9658b552a12085c3e58685317229eca318b4686470f045698a7a803f28cc191832714ca287ca3a8a23008200fc00f801d0bd606340d54a3386460c9c01f8043155e28cc129870f05d60a42191c3231409288e385803f008a11fc2ef84c086470c9c1918a9f2ef62d1c1d4ce5515990c8e1f08a2306460ea472a882924ea17965698a5e87531e7c0208043152a298406c991132260d142f28add157e0dd41d4432393aa288c1f0807b00f201f403f805d07ae0c8c5428aa92ef63952542c705104e0bccc60853d07fa18d472a4a2395565cdc53d81e52e6e29ec51183bb151a34e43c193ec94472b8c0208043008a2b12193ca05064e275232fc3d72a12085c3e5953d0d0a62e4510946314c10c9e03e807b00f201fc02e8b7315a62c545329475144627bc03e807b00f201fc02e89651266247449a93210a461e841f087b70fb2192421186fb285e27ac32f985b13061a141938b749447010c0228a671612288c5428c61884607941dd913896eb54245394b15968e29ec58a942f03ca29945174b7394ca2b4c2f18b731b7e173472a8043008a2d1c5178a7b084607948a04b738bc6010401f81c303592db68f787ed077e29725b2c4750b964f325acc04b2731289e5ac8a2714e62d3e0f29930933f4a9c18a929d042e1f2c4cf4b1ba67626da576c76f255d2aee2f98b2e956b19249804a9384e644b253fc6ff275928e6878832f21f92396387829087c32aec03e807b00f201fca3a83e100ba2a4c5768ad314fe23945b285bf13d228e45b693830bc62d3c55a947716352db61248a7f060a2db45ba9433133648141d5817316e6070c72a4b6595da01145b285430a8a466a5b2caed00820114857854121612aee1f08aed16da010401f8abb16e62d940d54b73808200fc0d14b658c6e3952562d1390a8a428a55dc3e115da2db43d09475152605cc55d882911ca20ac5ba8b6511ce266c90288e515a627a453f940514712aee1f08b6d1caa2bb2472cad313d229fc1dd8a3887c351744ff83e11576208c00d485584ea28521e7c85511ca0f3a55dc57d07c32b8c4118ac507c215e43058aba8d5f024407086af29b92afe55f85f3158929b62f488290ff52246a3183bb14d90176448808d00ba27545b989db0aea27fa5b9d883140a47c40b989d5007e010ca3a89c72b4e273c56998951382266c18283bd240a0eac12491f9136d27d63e680d9061a1c9a4f8c42323cd27a617597ea80bb31842f783e1112202341eb89e100ba28342f989e913e25c944e349f193aa4a744fa87bd0c9628143ed852313e2172464689fb0de61fac4d0898306060c145b989c0991b0bcc41585090d621d8a640c6f3252131862f783e1112202344f0805d141a17cc4f48891011a51d44f085ef253a1f6c1f08a0d13aa27d44e389ef0a4627c432587bd15a62704182888d129e5dec4e789eb13fd2dce1c2834295a70364186988494cb094c386964e93e3))) (q (ReplayFast.packedGroup 6 0x2c9e086965896371144b6e499f87ba267a005c27500152c5610e96fc9623038cb374941861a2502586c53119f12c2e18c985c871303641c44b0981b2505257cc0d92e5d2bd606c9552868f03641a3434d81b20d321a4c0d906911ece06c87b295c70364af2481b81b24f0200fc81b003d2b7637b957695ab1b649e24ad38fb65f72566c0d924312b1672a98f8957f1eb499e47778f5a1dda557c7a92ee92aae36b989095531f6cc0f4aa58f3e556a54fc7b72f2102be37180ae952b00f4b544a8f9bb602ea546d7790c3660e2545c10b02650c9624a975510a202e4003801306492a1e33c9372950b59f4ae04a8381b20d3a163c0f1058d256624a89589503054c085855d13fe585a53dc83b11a60c14aa586bd074929e61b9836b024a5e92539c01d0312475c1dc4a6f8e1648a2534ca011caa2762533cb2f26ae5482532d2cb13f1298602b80530ef61e042b64a5f8da21b5c2724a5d8a8e042c0a9952e85c3087c9d982e094a727942e28a08949b187488e42f189fe0bc42718db52a25292e4b2957324d1292695a935904821404391847b09c25ccc2348b0a94871f9423d85010e0e1c8c32895a908964a9451284e489bf137cc63434b81b20d2a520d2fb089928fe51f8e55246a309a51fcbf517e215e45fe4a3d81b256fa1a9c16b2cfa0d4a517c0bb1d5a12547f34a2589be5cc2510c6a92681286e139949e942b0074b634a13806e38f225fc0e3097d281682587d320b527fe42f88ff01a2004c21b49fb8cb6151469249ef880a114421449e181d203c482a49dba89e18322bfc04f0afe15cc62549d586d2515c1b649cf8f6e1ef472c49c18f3a1e9c6fd49bb8f3a1ea494c49b784ea5a624acc0e92da122b615282a322b51de683a90710542420a39ece1503ca1eb437e831f04ce2bbc182824907761cf4a3188910ef24cf44a7895902ba08ac90288ad075626ac13e810d29e2211c434844f10a65b44246841f086644e4ab6919c8e7b1cf470a86fd04ce38941c98aef1cea21561dd8249060a07943d686fd134626844cd9321115622fc90291e704ee26ac9f7833507561174115815d1c691cf634283bb1c2a079418f82671c4e5104382871f104e1d7417e81fb22791c861e68c3c8d6b00eca4445e59caa36fc2b98d748ae3064c09088bb2b62029ca3a91f5031914fe1b682b906dd14ee00e8053263114e63d385c9274614e2240c02d0902541c59384c089231a9c3ad43a9806e03a4b564325807a125422c93c680ff1b44370829480fb41a415190f680f71ea41de93a680f31bac25e404585ae5e3a021c7a91b89007600e804307b25b3c4ff89db0aea2752021c07b00f201f403f8a0c808345bc8238275226100fe3d6944c803f171c390401d93fe1244020801d0e1a2a1200ec04500fa007403f86b50f6e2b4c192871d003e01e418083a913de00fc021879f0de21a4c8979581208a45b41948854875300744fd4045803a27ec16a97eb064a0b5c4db404180fa007403f86b50f6e2b4c192804100860ea402282d505ae5fac5128a1b142a1e7c34983cd0ce65e44194832b21490ea63db8491003a0c94020803f16822a2c53c86490f3e0f34182987b135a234c9288add02e65eb40d585e3162101162488ad3008a1c3429d9903075114ee03e801d00fe1ad43db83250e3a01043cf86f10d26553439e9581079a25e452e89470ae21982022c01d064a007c03c807d060201145128a8f1435011603e801d00fe1ad41928045150e29bc1e68c74808b010c349954d225e0f340f28a5c803b124400e853f007e209c022853b04e2414229dc53f003a209c02280432279011601f804326f1007629f8043008a179424889bb0776209c00e89e1150e0cbc54193830a75007629f85e513761244192801f00f200fc00e8043104e273c4e083d12f5227841979131207e0fbc87a815b247e220c4379637218e0d6489482a901ba41ba4f0c041007e010c85382752059273e0208043138f0ca419590a6938301040219137065e42b24ddc49132222702248c4911409179624885e5140919ce18283788bcb2b4c29f804100860114413913d216a467c2f281e50a8a29822f2c545159914fe01f804312fe26da192cad30922007c529832514966304521801f149a17a472a4325803e290c00f8a3d003e292437887150e661eb4020803f008601f403f853f14260a3416a8a4d0d6a0c943db86932b0215c619485708a7f007c52481e5064b007c52486f10e661eb432487d90082010c022807d00fe293435a87b70d26556c33090a52286253c29f83248923007c4dd867314ca12442f289c12f0627ba2f2c5e50ce6271c4db4673939e124437989e10ce62b4c5108aab1435288624885e5139e1c5438786f3007e010c022828d2fde0b5426084bd0b7e13b49388dc4943f0ef45104673803e19cc5698a3c8ce7007c2488a3f2e3a268c4b385e513c2284c38786f30e2a00fc02180452fd60b54339873e93c3007c4dd89cf09224d3c5698a5d2f062a1a4e7c7a70f4a2b324e3c03f0086095cadb45e5939e17944f089d48bcb007c2f28a4114862a7c248801f148662544cd91db2b8a29322f2ca1f09221bcc020803f0bca2b4c4e383cd2efe298453481c314e6068c7288a6694430f3453d45e589221bcc2f24a1f89221bcc00f8a1f144229042f2ca81079a5dfc2f24a21803e) (q (ReplayFast.packedGroup 6 0x34f460f85f1182134f62fa85f3180534d619789fa98ef00f401d80372071318e34392e08d4b196c22e86a4858b0b1426486ec8fd30f2c1fe47698d761da43f4859e96131c8c2b24aaf81b229b24afc3cd155d0c4618881f4891308acac6431389120c4a2a7c7bb12be516c2a7867084f309e41e89487070a2c24b94427984f226446968d4504f2264463188291a7a15f46a94c63932209e491882791322519c36c98b11a6a5c9c63186fd290e05cc92d848d2fee108c59d8e4d126a3544485988118ee51fa726d8b1132209e469a97c51aa52c260cb8b0896d71e7c4a389530cc21f540ee8375068d1ffe38b92888b431b64a334279ae4e62c44c882790b42397c4c898b10bd239342be8dfe8cf711d42119483285e255c30b890d093916864c885a10a4630022d0c99116d638545b582790bd626446d7948702e6519c1318261048a51d492d87ff0dfa192413c85bf132211d42d085a5126a4c84a31868503022bc46749785288200d410787cb0cfa5a5433d4b6b8ffe2644a438173186a079459d8bef0bd609e23ffc279132232f43ff85e919511ffe4c88b6a84f309e44c88b948b431f6cbdd427984f2264461a4279b18262c44c881e5290e05cc72e87db1f1a30fc7d48829184e3e7c3ff8e230f06148c59d85c127da378468382470e2e0b5c13c89351a06168213cc6fd03ca4c844558b3323ce60b413c4f9f932207940b98f9f1cb93ea63fe8f9f9c461c2c59d8de09f1b3e34c60899118853e3637e89910d26518c4a3897907a251d48ff88291bf23b9c2be8ce89cbb1bf4c6098b11322397472f869328c6251c4bc98b11322630472e94751dce33d27c3c6fd317d3dbea5498032a9d1b263d783050d9139e62ff8e78803300641024f518dea13c4c8449e993d2652a7a6d84316ad2ad61828ab49e7752e46a187af1c2110462368411085d3cbe11f823b05193ca608692409e4b00dc07592be9e3b012cbb38455272d3c5e0ac84550aae113278ac1590b164bcc0a44f1381da5b4253dc7b70be6201a468c3bd14f50ffe29783fe839711d438a81cb11a11b0ebca89b08397072c4d846bf8d861afcc224f0fad9e053a744d6d3092a5462720c11302f50ee60c483b89bdb1edc3de8c389a231a8c2f993dc9a0b1a8c2f9987e901b17cc351880b101a20f4a364d01861a0d1a667c03902b603bc41c4805845a2012661c1130aaa0512521c0e13072526a407c3cd2919097612e83d3059d1fd612f8e8a8d4717cc4d994010d4651f461f46a38d4617cc4d9947d1486203c74487f51c822032521c5f3136651f44d285c514851a8e41387050ffa1fd435185f3136651f44078ded1c32203438e929d19c9290e40587bf101e202c40687670d6e1c743f58d048feb17cc4d994728d4717cc4d9880d0e3a202c3df8d11134a333ca3e880f11b23414c8888270d4634046a495651e1d1a8e68885f31366203ca3e89a5199e202c3df880d0e3a341441385bf0a461d9c361859f12662474c1887b5280223643fa8cc3148655942f58f130d4534166828e889e2754f45c84d11936617cca3e9401187d333eca086b72a85293e6c98d1128c631b2351c6c50e3a1a8a521cccf253a35d23fac7110e3a1b1472094750fca610c527870b245230fc2808ceb062a3a1452187f50ec1293e2f986a3949e335c3518cfa9c831c74682ce41253a3412680c5f31a02203e38c880e9a032f4ca3a8d0099871c143fc80d91986474c10b82f307ae14f426682c89e1f1c143fc8cb51a0203641eb978c9e1b1f1c9c54eff82ca5a3277dc7230e0a209c3ad4ef9846260f2776c705104e1d82354d1fd2d85028e05180cc841f083c3549326890f11bc28e42978f961ca4c21928d0896519410a82372b1e1e3c71d848727e613ac23780fb052e02aa064c5eb0192549a773c2d72f853b7e3ed992c9daf032cbf793ea9da31bcca49994a9d9f452c8a3866f22513abe37c8eaf19f13b3601b803d0b8e11d437a93d51d813b2e07f8300859b0b34baf4ec58f4e32023b2c91d0ec93b0e01d803d0f5a198a760c52330613ace19a934704f93abe98d8eae9d631e9c2e485233062247c4858037007a1bfca3f4eaf807600f43d286629d4f044c0bc4d31a8460cbc44b88691515007600e8d309d3700748f04e99803a4bc274bc01d26e90c4e00e8312877300741dc469b803a1a6a74ac01d2889391600e8e449c5b00747164e8b803a537a742c01d26e114d600e85349cf30074bcf4515803a145273bc01d2f2d146e00e851a9ceb00749764939803a24e2739c01d27b1399600e95c69caf0074b394e51803a554271ec01d299938ee00e936e85df00741774e39803a4da2717c01d26d5389e00e92d492fb00744be4a89803a2a22709c01d25bd381e00e929288fb007423e4e03803a49e24cbc01d132d37a600e92249bb7007490e4035803a00d2046c01d01192b3e0ac8ace9b6b09cc137903a9af74144138913c99f31e9492b4ccba88e239a646c1570285313604596a298971bf4c6a401f8f56007a56ec71715b90b1e02782c6966f1f6c59b407b860a01ea50cc0e914312f960278fc496eb4df405d448b877a122a0c5c79d03152dce3d48e6495ab1ba456a4891849222425b6c7a927dd2d563d5985a96a31becc9b4b478df6605a5a0c79d2b290f7e3d383de8eef0eec3bb4b3b8df65f1a545c1531515) (ReplayFast.packedGroup 6 0x3cc40244e98f4613a242cc0e910b1365e3898d968f931f2472249398dd624e2614c9e513b227e43de93f48f231e441b64b35960e30a460985c917e92c1e8fc8bf30b8a2ffa564c77f1f79294e5298ac9166a172458350bda17a49248ca512ba28a44aa720c0971c81188631094d0a4930cb48a44d4f81da353a82bd05721213746c0186609b9b37346e84343a4ca49bc1a152478da21b641655243847248a2920c039269948f6aa4873ea4631bc437b8b8aa4530c440fd522581f64ef26e8d6551ba1487607380f320ed486622b8f24858b0b14055519d81d603b48bf504fa33a12548275129844e0884894453988ea14e290bc33d2b49484e07180e920512f8e5fa8c290ba62f8a908cbc316fa0efc5d85171a2e246126cacd951d9148360aa8161219945c68a9866f22f93c06c8b98731e0204fa8a7c32f2261415eb629056915b08ac9604779915a1de48a79170a3fb1bac27051f98b9e170460e51e1890a11ec2f640a18142033203cc6d900f1459e2d685eca2b712e40d0911c89731b4c37184b8868b1b4c37184c086230d241888344a29f0aa48a751358f2a1e4c8ad512f84aa265a895d12f226a44ac114916699df090467748ad915a1de28ebc161248d472e36986e50529005e00b84992a5d4276368957e9b9b1a4c3478dcc867f5acc19f818c98bb381c272428b877e3172141c28b0505426e5bf83bd172542665e08bd707762e4251cca392132426c194909c98fb1bcc37b8c7c9c6b056c71a51778f52239a8b6c02b22d90d461a887990dca45da65ac693196944be89a912e89371ccc32886ab093545d601697e29cb74c4472d8b8a9d4b02ec1468ea51f363e9c6a98f66985b45d4618868f185945ee23d84e4a2ef0b3c94551758d265fb28b6c02f0319456e0958e02990f03bc6434f859f0a57ca4f3c15513ce06c279bc0f31e6d44d611682250456451489a5155a47e4bfcb614013807a211442884992d5e004c9e35151a2a245dc228917aa2a3117422b9174a25f4514897514d815a00d28a2c34f21ed44be113822f225d450e1378b8a8707089c1968382964b00ec32d845d164943ce44981eaa0cf0154119808c947328e4195832d21e540d626d917ca04f51bc8704e4d8c323932812c0392c611b9e11786e69eab03b407890369ce30b4cbaf469d81e23d52348c69d0d2e1a447385021872e45ca677c05119dd404619f80cca01707c41c783449fd308e411f83449f9f381c9034fb99f723f3c07680e720493f3e81a80e120cd3ee607480f101c6409a7aec5950ba93d56071908e8e87056c92181b08dd311ac37447418e861adc3a046e982021ba21c1c15d2a620e0a79bc0e520cd119602b846501193cce13880be9aa309c46a84f0180520332567c04b159d3ae6a1f80d08dd30cfcb844203809e080a06ac15b01a91b9e231964c800f4bd400380b68dbb0574a9981388dab1c1c9df400d82b6029471a8869001a23d421246138c261864311900a8c27184c7ae8f548c27184c3f187e10c1e30ac36e8f330daa123430e9015032606740cf8f371e023ae47e7810d01da024c05c885110ce59641f98fb88dbb184c81087e30c1e453236ac7e30fbe183c26b85ed0c2e4052309cfe907961b9c36e84e1086a4fcc79986d507ca0fb41f487610c261ba43f190211f5617cc60b8c190e725282309c61320411ba63f087910dd21b543f287df20363f8c0ce819f069240427f4cf330c2e3fa2808c2931a253fa637386dd09ce03dc270843f0fc21e443c286d50fbe183c81083f307ea20b43af836d06d605a47d44f338fc61b9c36e87e50c1e402c8a185f322a245145e684e720220fb47998fe8a2a3402c3f1914d8fc230aa8a2c78f0f0a15aa8a1c7e10fca2f6c8a191451fd1451e04b817aa28b0fb48085143a0161b9c36e84e701ee13841e587e30fc21e443c285f1087e3ccc1b6837302e237a2799c5711e660e5c7e751398dce1b74273512d89265a6a744c459080a3a2288ec6d30dc612f27aec6171eb90cee06c833b0f3143f614297dea1ef43c487b822d043e455287bd0f1229a088c8b350f1844208bc1159150a1db455c10f916886e30dc40664dcb82c2372a85cc5572a06547c21e48e3b06a0e5c43588e307853a1618a8e849a23148c68850b38f9215b255fc69325c1230e18283bb1122230c55f50b182ba211a857c19d0ff535ee113822b22610c9622c8324808301049bc8d7a8fff092c3ff50a588d61472851c82923fd427e3478aa2a1071ea494150758c7e18ec838c171020a28523b5c2490ed541a62e19700a0b7207c906504588c608bc3e99710a08707540f9458d8226117c2c6903d9caa3c5281dc6dd0dce139281cc02901b940b601c9632a0075d0caac4fff80960b44068800110713fee0b195229ff3074c15e805508da477cc53847d2d553fde08595f29fe754fcace4fe78fae62aa7f2c02f005209927e2c1e526c64ce4a414fbd8da61fda7dac62321d933be07c808c985717c46778c2a9f670f345ce4fb180a601541b44fa980aa08dc0464f9fadaa622c2194d63a63e358a7c6c50b0a0a023272ec6d70da2014402b84ea9a8b1eac3d78d4499df33bc6094a93952609bc13a904295272a4c81e4e4d8c46472a4aac22f02c24c241c1403f807e25548f34d5384ea354632d8b8a9a7b155478a473d9a5a323c39e8d708be3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x89c117914aa4a70cb48a552498f9a49228e1ca9d2736315a899d213272e40da885d25319a136566ca8f42a1171b6499b4d4d845e08a489946798cf23532843c7970ad927563e689d495bf2b7c8855079854a4ea2095c31d02552b0e613801b15862b1c8d2506d88be470a5a4c04f009241e483690871692422a5acc10b16b1445622f845b22294fc622f84f4a387116c23191c2852f194414b505f8096012482f53ef84aa38ea83cc04f009241e28d2c45f2489441e22f858a95bf186430b910685c303941704adb83ca1bf413e42e395be2b6c171510ba34a188c88553e18f6e1e7451353df8a024db2971c45325c537463788dd0a7bb014402b92f2a7b31a1410ac7cb122e5a942238214957f1e746e248c3957e1a4c412c3cb11851fde38288250fed4aee32592baa4371efc2fb921a9f3f20ac29e440f881e3e7a220c6a708814f5e3db87bf1ae94f563d3879d1ad94f1e3db987a944302347098a20a78b5ed4bea53c38f5229fa9e0d7bd06e54efe3499462a77343442aa91b0a7671c7c3e586a72eb2119cb8c48b38de61e7438a88e72b46268c4b0868f0aa222ca7f3c7a91fcd11062208916a5671e749c051eb888e3a2a4c4c3cd256626228d3c80f23d64942827d04f234d2d9e5b398f6a75b3ec492453a78072503c59353a3844208ac8a95397a4260384835539183aa2b8a914cc1d179a0ef45dc50b184560394858511d8176106488e4337a4520cdc0fd502b807200dc815538593764e126d8c40d2ab107ce11d81f29a5f1e54733834c9a531d446cf857d1b61347e68f857d0ae634ba68fcd1f0af234a27dacfb521b9415681b862320a9449612995ce9c9b3934892538b81d608ac427537d88d64fc29bcc46b2d55350e04980972051346e6a18d331a52292c68d42e7812e0b9a427c273109e286a9bbcde92e09484684d9210a6eb027cb29821100691ff638287fca67311b47d442b5861a0d220ebc1d7056a0992993d339264d4dce150821f2ba11d5e1799752890f041c3ab8486a24b449430b911ea6e343f4142802b2ed91d462bc85731b551d263a487509c83038472095a1295d44be3f18485225e4a5284dd09b07760f045ec4d8b8a862fd269dc693103507be1c281ef1a0134361c298bd1a01329e1fb874f07f531a66868ca7078231a2686cd3b1a1a0efc62c4ca7994e0eec6c5536f886610c40459686a6d70ca462a536986561d0a9b2c4a92b7d4d7e14292429fff09d4471400385a23ffc41c885d000652b2000c00125812b165628dfaa00f13f48dc4f599eb2188c803531b807a4b023c8c0f11f391e163c287908ea31d4417c931a8a1b141c286923690c3155c4304d5585a235529abc15503614d4e41683fca4a30f349284f2f85f21c244bf82931e5e09540fb44c188d613021f0c3e128014d4604299289a83619ca548d41077636429a7c3bf17294d361df8bdaa5bf085c1b45111a5be310a887d1110c3a187c887534981b255a29a3c77b2e413dbe3898f6e9d73038c75c449f893e642c71246e782ca1b9a9a0c10101414cfe99f857d0ae633aa99fcce50af2337216cc2d904ca07641a352ab8e024aaa99ecbff0ae6303a99cc5cf0ba22f723a9c7530eae10028dcc38d071602325bec2b316fa2ec41e08b7e96fb0ef41df8b7ca22346e43119110a6331e74a355309a5f6135a8e6d0190c3e3d82526c6490fba0c14be491e68a2f145c5264ab58fba2ad288dd3092235471e09f8e389b774ce46dd51a3a6324732890c3a31305446e8848623234529365268619238d293689086172235145e3088a4c8a23145c288808ca613187c98446a584521a9299dc2550069471e31191c6a39b448c30c91cca673187c30e911e949b187c526532797da17345ff52a98fc64aa298cc61126314c6e08080a2a633187c89253098c3a441a94ac70925291b7e36b86df0ec13dc69628a9c964b02ec5928a951ee1314e196827118a54c069808dfb0b8636aa980c5c10b9a36f297fc6db0da64d543ad52fb817610640658344a2eb55948f5947ca29b45b48ba812122991296380824909494be683182a321914bce39184eaa5e302ec22e845120014bbe2f18e96a5db014402b84e2842b085401a52e5982a2ee44728b86874b63f41d2824916f54b7e5ea83cd17514b568df91130c3646ea3b4c7f10ed21fba95dc7d90f7a4f0c9654e4fa4ce4b2a6dccdb90846393a959d1eb101d4aae37c8b8a935317cc60c4855934621544d4407b879a01ea953c0bb0832543c7af900d1d765be478f529981c63e72949c6f325654a2e38a871318794a069af82a1054a41ca93ccc270036368a546c097151949de2028451087549d697c8ff6a4df5b0c83b49ffb20e3112430c98513fe21d2068c86101a1498625b96d4a4af220c442886f25ea53a40a24f8582aa044c7c249f7822657ca262ca0f098a27da929c2d718dd2b2656491f920314926745836ca3f33a5c26b51458f3a49ca192c0ed06492a360788a8c99971c5466544818186120253cc79714f139162298e4490b3056c42c50038b965032799c0eb1e6534462e08d109987058c6614ee78dee3b9a401c38b10053fbe10e94e29e6f03bc79b4e9b847a400a0f4c21d03d106de39181b6961b014474d448389062c32648c6fb19213ef62a1990085c301341704137807204da509c0e9142539160768fee900b) (q (ReplayFast.packedGroup 6 0xd547c78aa11425126e40a8e99032e0b8c2f385e90c1e3cb47228a1b1d3e3d24791849b1e864e2c7a24a1ba85a1b9436982931f9250fc0dd888525ea508c50e989f21ee51040268ea31efa286c7934a1da85a1b4c36d875f0dca0a4c7e4943f0ca21954adf81f922564a9c5a1944113fe315c69b83bd14393916796860f2c463a946e98e4515f256fa722c6d30db61d7c7e48651254e30b45a1d43f1e164a9ca208a8f168532667b28c991ecd205617185e70bba17a43ca8e9903463f5c40a8a2f069252fcb20856f1c8a20ac908941c9c8b1b6c36986430eb617bca444a2f8db61b4c1f891c2902b0f24a1f860f0f0e1b6c32893170d563e0c39987572f560bcc45b84691f72587c6978e671c8a13ec76a83e3102a28bc5be808ea3871d6c73dc0bb083239ec54ecc8715393f5e37287950da619541498fd7069207e47f0d21118a53f5e36986db1e5a1d7c37282930f2a5114a0e834d24213cb636d86d30ca21aaca4b87609dab0f24a1f80bb0ca24d5435584690e6622dc78c8e1d1ea63a7c9998f410649387605d8419028213ec6e08dcb2bed0d2e3ad91c2826f1e541a595cb026d321e328960f1c390b8e2f4860f01761e5432886550342066476a82e3262e512c1a6882b07e2590462b8f5f1e0605042a280d485c717a42f381a103323b54314860f292e20ac17184d5a9861352171cfc903420f240cc943f017600f437286d304ce03041479657037e3cb4b29829905c65634643804d1ef93f364718f4a9e5b3f241e4943f017600f4a40961f2b193bd6a2283489dab3a643078fcd23c61954a258fe0897f02ec7a48ef51e5a3b542a284be9ed302ec01e8f611ed23f5a7f0c795069a3f82a44c6510d5652227f0d2111fc1478e32a944b01fe50fc36d865101825eac1758e030d5632bc8f15489abd6315c68d51e38d1a0f2481c961f1ec244d605d803d1faf0504ac64fcd9d323ddc1fe8fcd0f2a194436d86d30ec21aac7bb9445069a3bdc32886ab24223e3c6174fcd81820d5c89a4eab817610647a48fcd1d5648bc76a91e31fad507688e80bb083219449178f8f1fba37346e744fba9123d040dd8889120213eca0e5489817600f4037958d123213ec7a94e1d8ca23872a42c0bb007a3b840249244a9033654171c3c9287e126c99982e31e853ebe05d8beb17fa108c6184f778db61b4c32887610d563bdcaf58c3e96f32de455e4eb79aa63f5a632c495072e3192629c795069215bc88e80bb08323e6c77a8f6d1d5648bc6298fae9a6b02ec3ca86552896066c5668f751a6a3bf2567c541159d354e05d901d1d6e354c7bb54778a8202ea7c7c0bb1eda196c7ee4f7f9f1e08bc1118f7e9f1f3eec1108f8e942702ec7ee8eab1e5a1174509542381763f3475589591e594e7606181992269475eb1181a11ef7472c799c0bb1fc2408c75e8d531ef529f67f08f05065e3dea53ac08f0be62ee2538cebb1e063de47c78f3304e653e4a1147b18ca229f453887b114e9450e37286d3051e02ec20c8fd31f46405c7ba925522853bbe05d803d1eae475c7db4db5817600f40a08ef1324e4ac47774d378f2a0d1c5dd8ea52b7e35446da8739254d348e05d803d2739345e05d8d231a6e345aa39c26f04e63a82a36c6550ca617b473281a28523588c148539da5823bc60ad81611de10a4637286d3052202ec20c939ca6374c6c05d43a98176106437186d3097a597c7b983a9072e09d411395f718c93c6676c950d11290ea6a1f83a92b7e3c62a35c221043e3e5a78cc6231e3106960a0946a826750fc05d803d02825864b2f8f73021a04cc4348865112e0694113965a834b069442041379dd23c8c9998136a8d758646c7965e826f298c09b46b5a87e3c2c0be8f75202e3c6c7fe86b510ea540a199cf3d26220ccc5c5546184de3de2a1ed1cb287a02ea7b9c6231ee5517630f90169aa302ec7558f6d1aa23f729eec6e30caa194c2f6916727ba3992a2bc6191fad513e3c387930f2a1dfc2f6860918e551360a08f4301d63a7a798d16703324472470c0bb2c9223847985447acd23a7a7f8c78d0efe3fc43064edb9d92188c76d54458caa532a7e4c1411ea603cc7a14abd81762a6c55e842315ed391605d8419245e3f347558ed51c8a3f22a20c0bb007a2104ac692f51ea63c8cb758e9ea85702ec20c8f49245e3aacc1b8f2c9e833cf410e8f409ed33dec10e8f9286ab058c7a4435186aa0d425ddd42b177608947b44f0b82c63c2a76cc04f00923b62a1fc45b01750f260b183c8a66702ec20c9332a87b3cf47a48e9f1aa63d7aa16c16502c63d12a15cbbb1f2d3c2e0ac8f0aa83b3e2410e8f729ecb089410f8f64859b1cc4166541780ee01c428e4c5b984e006c62d5239a47234041b487cb30f12bee3378afa9647309c591868916514e76989939d1715504e36d86d328261d72a0ac0b10039504e8828760a81f1f349a4855f24715036a9c95112a390ade26c872309a20adc3b053a38c4646ea288c2fd0a2145460ab8161218943c687891512d1916ce3f185b2a1db4e8c87653c189b615b2803c10306010db69e0836c8a07140c803540986d256e410c54078056008401482591d2950168d7861d23514ffe5e383cd17354ea640883f6a4a7494c8cb539b8ca21f8c242948e9cd30a3473482928247053c01781232b113fc62b18ff106a5080e1118202a66f) (ReplayFast.packedGroup 6 0x1dfc3fc944d078e02ec01e84190db61954a87875f0ea61e340fa91df03f2086c18f813b285a3b8c71784fb2c424774a23835509b609cc44a90f11f2d1e3636986db0ebe1e54752941d068e2eeca3995bf06aa4a9a3a9c6d30db61d7c05d96231d4a5074a3983e706aa3fac8068ebb18ca3ce2303c3510b0b1dfc32892c70d5512f6a39835486a304cc0ce835086ab19445c594a9196a32ca1a8c1330342513437286d30526065c74c82910b7e19541aa84bd099650fc2c2942d08020d44399860703f204ec312c4d11c5d181e37286d3052602ec01e84191d4a2eec6a8947317164ac4027922a8b0b16fc148813303423a640cb8355097a5134b1183331d4a374c2658e31287e4c6c70b8f0a897b1b6c369875f097a0d447bb44bd8da61b6c3af86e50526588c0b78ea5283a374ca398585105a204430384bd1e16046478746078ca201345168a3514522d0451845858da61b6c3af95d91dee328a1aac6510d560d542acd1050ea50d5637286d303420a4c32a82ad0ca21aac34281970b7e1b6c3ca876106aa50b41a38bbb097a01341fb88210796023c65287b117a628a49708b3c86ab194436986e503420a4c32a82ad032e5a9c2348e310ab212f41aa83852421156632a82ad070a15647a182251e7915662ac82251f363e843118c688ab33db47b98c68897b50fca2680bb007a2104a2092f523ba511c9fc88e08163007426880b086671b94369828f0176106419942cf8f2a195477a81f885173cc40d141338bde0a4437287950da619543bf8a1b1d3204cc0c9819f05260a2c2f585e307e60d240fc964114d604dc7528d5107da4b1c62b8f031ef23ce468d8feb0b0a09bc471428b8dca1b4c14981af0b7e1e54328865507e60d240fc964114d60b3c7528d5107da12f427686251296252441d91db0ab2208404792cb17a60a2c6a545598176315c9c28f030a8a34aa25eca6b0176106436d86e30da61d7c25e882d0bda181c68f42cf8caa1b9436982930f2a0d240fc8c971fc104ce05d87950ca219543bf83c902660f1c167834903f259045dd92c70d560b9c62b81411e06116c2a28a6320490b3e09983c70792286c05d803d0db61b943bf8137288a1564265943f1c624b1c1f384d105ce0b3c0a08caf2581156609983c7143604dc2f185eb05221e1c36d87930da650fc3af881f07ce0b9c2ac860d0f1a2c349e0478d8db61e1c37287950ca219541678ff106d91566a2286db0dca194432a81a329860b3cbde8caf2c3e0f0a173d333190e3d7a09bc6db0ca2325c77686aa8267286c14880bb08320b9c1a88133033261b49ee41338da61b6c099829114360b9c1a8875f099650fc05d84190f2a0d248958655034612cc09b94c303f22d24b2084bf1dd23d7c4fd8f3c897f050469141378522286c173835103461b4c36d81330ebe12cc2f68cbb099650fc3998795069244ac1e4826724b203041a78e03112a042426898cb0c0a04dc05d803d083257bc9f28db486a34ea441642e782660f2450d82910176106436d86e50f2a1b4c328865505ce06648b38f310526513424684cb09a25114718834d1d4a35441f3986d059e5ef46578a7113fe2c9462b8b7507822e2a173c1330792286c14881a307ce0d4426584b3287e38c42b782e7288a57f413380c1063e595cb0e83c31e923ba47e68f2285cf1ccc37286d3051e530c96c8caf07863d0c7918f4b05ce3b221e1c3c9017600f40a092c086a30e1450d82910da61b6c099875f105a3f24a1f8e9903460f9c1e480bb007a1b94afe828f06a24e7406183591c06587416581092ca612fcb0f8c690786211c960933286a31e1c3e285ec826f365499f41338792286c14880bb08321e5464b943f1f923cc41a883492bce59045dd813714d604ccb1e8f730786597c137810d27ca298c4234351870a068c32886ab14360a4474c882107ce5a9c2348e3104861ccc64b86e50da6579c1478351298615642f08b0b0c190d4637286d3051e3f24a1f83c9017600f43c386db0f261e343bf8351097e326463494951db641e49608f42897f3d24b1e84be94371b6c36982e311bb1b4c3bf87f905221b6c3ca86510d561d84a098e43069208f4b2088150a0229ac2f6830b1a3d205632886ab28261b6c36987530ec115bea27882c89f736fc56394408787586477442e38eba39ea148c2e30c660f0c1488e370c6a183c37186e50ca219540d0819709f650b41fd82b91efe3d842b78c83099a5054af6456fa87e3c6489a44fb9c6e588c7bd43c385c60a4471b86330da64ca41e1449b87923da2148c2e30c6618d424d829128261002148c6330c6a194435581a10522100224dc2e30c661b4c9a183c38c6639ea171c1c30bce17a4a1f860f017619441718815032e3a6424d84fb12b20f0c7a98e9f287a3c8c7af84951cce024c6e6826725ed0f0ea16860f0f2a05040dd8a1b110a0fac97a88dd28560f0c733834724210f0e133856f11c20c7c74e8ead072e0f0a4acd62307e23dea27dd43f0c1e1b6c32893170d563e0c32187332f5622dc2348e671e3213eca1699511c3a05f47a0944089f73e0c2348f190ca24c5c36d86ab2f56399c45b8733287e183c70b817d1e1651047a0814101761064a2084fb03763704442821d25ea3a8c79389591f112876a1f80bb083248bc1aa84fa9437190cca89366942750f405d8419245e))) (q (ReplayFast.packedGroup 6 0x7d48ef821b2c3650b45909440851702ec20c8e5b1d4a515c25e9664834b1614005c007033a002c00380b105221e1c3c986e50da619540cb8293026e0694145962303f2477c09d8e2f099a159cb0294d885171b94369829306663a9475b8d5128e61864613801b190906960058137192e205209bc7950efe1e4c0588787000e065c6398291223a17b2005c1a1000f1b4c3bf8007026e002c1fa87f8801704dc003800b034a0fbc1fa828a834b002c09b800701620a443c387930f2a1dfc71b911d03260a3a09bc00705221e540d283c7033e04dc1678ea5069a3544a3982b92c82317c62c857d18a90ae6369877f07e61fe209bc1a50da61dfc09b87f8834b1b943ca86d300160a4c15c82cf1d4a0d340d28d5085731b94369800b0526001c3ca8655055a0d3446e8c9707e6314c0d2ce992421002e0cf800781620a44369877f000e069400583c70ff2399c69782732c8217ac2f18d17104e207c62b8a752039002e00582910162001c0d287870db61e5432a86530346399415c82e3297e0d24b20943d1de25044a1e91cb01761064416875705e61d643468caf2976587c89a8eab14ea354a171c2910162001c00586550ca6068c73283f10573069414586db0f0e204c0d280bb007a407c7b08f0520463af4615814102b611742a58f7b299e399c18f826729fa21c4aaa8ff71f260d64790428ba97e3dea0d2c6db0dc638dc9dd8f828267407c30c8f608017001c05882910f0e1e4c3ca86d30efe0664639813300161d6425987f90bd9002e14880b1000e1954a25800b2c821e541a6828a80171e543bf879301621e1c0cc8c73000e0a4400584b304e617b2005c2910162001c0cc81330caa512c00586db0da60fc43ad41338caa512c0058795069a04ccb208c571ebe3c0c79c81411b1d04ce32a944b07e2181a035d4111059002e3ca834d0ca24c5c71b961b14fa29aa003c0bb007a1b9436981a502660a4ca2682cf06663a946a894731716002c22e8e0d06aa196c3998ea11dd60ba40ad88b5000e57ba005d47301763de47818ebb29320894005815b205a1084035413381620a443c387930dca1e543bf8133059e0f1c0cc92a1051f31cc2f64133834a1dfc15c8795026602c414887870db61e4c369819918e60d2cb2086e50da60a3c3ca8349017610647838c571f4e3f747bc835104de285a15cc0b105221e1c3c986e50f2a1dfc0cc8c7305720b8c16742b98f2a1dfc3c980b10f0e066463981a502660a4436d86d305720d2e3af84b3104e17b215cc6e50da60a3c09980b10db61b8c15c95150966119ca6184ea857304cc37286d3051e02c43c382910db60f9c40c882d0bd613520d2c13301620a442df86510caa194c3bf86ab192e3a6415c81a31cca4b1c3ca86550dca1b4c14982ad069a19443558733017600f43c381a518a659045dd8c6923d20fdc53a808f07963d6c7d2900915261ec477884592bdd0ae605882910f0e1e4c37287950caa1dfc0cc8c7305720ab4171c3c7254217b215cc795069a02c40998c97034a590405882910517586c53541a58ca25a9c2349624826702c414886db0da604cc17186510ab21aaa099c6db0da61d847b8901f201e186c7b040b182660694058819d033e0fd41f794bf239638dc79940b18266069471b84cb25e23c64148828b057206840cb942d06961d641d48e6704ce0f1c175856f0d1a02c42468f7f02fa372498d8e9e875304cc14582b90f2a0d1c1d4434b9c6e3deca678af50c490ae61458133034a38dc26592f11e3239aca5f82b90eb2590462b8f5f1f763de40a082271a450ae61458133034a38dc32a865107f60ae47bf94bf2c8239ac26592f11e3257ac6a484bf28050a2e09981a51c6e0fc48eb828a81631b8c37280b0851704cc1f881a504e638dc26592f11e320a44145850328d90a2e71b86552896181c45b933107863d82139c6d30efe09ca0d2c1330db61e5436981a5033a0fbca5f83492c820fd41f4828b0eb6315c811428b8f2a1e1c32886ab116e0daa0d2c13305221e5436986510efe3a6414583c70ff2399c98b834b068e4b1c0d283a9ab7e4d9a0d2c795068e02ec20c94bb2c82069462b943d283a40347dd8f791e063aec0a08ef1044e125413a800b1b910d2e14586d30efe1fe41f8813285173a640998291093613ec14581a1032e0d2ca678e67027a2bd47138e2f0176106426d8470869702ec20c829102663a6424d828b22b6065c0d084fb1ef60fac8e5943d0f2a0d1c1a58fdd1a9a284a1a5cc69288e0ea4a4a428b89f60a2c0d2d4bf1cd60d2c1f5819903490d467ee8f5f1f763de47818f3902823bc411393a6834b52fcb2080bb08321f141a891dd292a0e5c0d293111a1d13ee36d87950ca24c5c3558f832bb21cccbd588b708d21f147338f1903420d1c63484fa8f8b1e54a5f83492c8229aa24dce9902660a4424d8a2f03422562303d023017610643ca865126260d3453e8d3e893702ec20c94bb0f0e1b6c32893170d563e0caec873308d23c64bd583e3116e399c24d81a109f662e463444fb9e92050450e434b8db61b4c1a54351acbe3c8a139c3f10ff104ce148813306a20f1c0d081970bd606743038273099650fc27d942d09a2513405d803d0caa38bc76c813b03f244ac960833289f71dfca2683c72c463a946a89473258e13441aa8ee111723aea139ce990da6) (q (ReplayFast.packedGroup 6 0x1ccc71b8e431f46086c09dc0eb109d04de00380bb1dfa151400587951fa601ac1f98fb706920cac5da40c58176116c27b4049800e02ec20c86d50349007600580071a6a3f4a00dc1c30017001c05d84190ca21954005801b00ea015402b94d7003a3d5ca018f5f16522cfc90181f5078e2d6c2e892fb154d007600d800b0ca20074591861f051e006a00ec01b29ae014c78f80511dc2055402a8007202e015c978817d008e02ec01e94db1d7606fc960401b803651dc05d8419000e031402486d5190d006e05d8419000e0314246800b0ca2012462d95d3239a006c32a8f570282058c30c901309963ff402781370a8a3bf497d89371c060074084813b03f21ad209bc0070176321c54a8759045a3e8a062c00b0ca2012462d80c5039a04dc2e685c303c209cc6fa86891bed09ce00580c525de073209bc0070176194404785c103c23a5c09b41e1a5de4c020e6c00723f10316003800b0ca2012462d95d301761e1c3c986d31eae186480984cb018a07341e381e10ae6151472a84231dfa38cc9b2856c83c302ec003800b0ca2316cae98f570c32404c2658ffd080a013c0b18141239a117401e84190caa321c3ac8fa3045a01bc47c842924aa07e4a22831f2bf63bba0e6c007001619440248c5b1eae186405d81cd1caa108c73e8a331d2e394a0e6c0bb000e002c328804918b6574c7ab86192026132c7fe8405009e058c0a091cd08ba00f464387591f4608b4037890511f210a40e6854b28f61a2421d41cd809202ec003800b0ca2316cae98f570c32404c2658ffd080a1174027814102c600f48e68c870eb23e8c116806f11f210a432c933d2c564e1c74b8ac4818b001c005865118b6574c7ab86192026132c7fe804f02c605048e680bb08ba00f43c3879304e6023c6e68d290eb2151472a856d1f463bf4352822d2b7e3dd418f96231ddd012600d8007001602ec01e90171ebe0504a2e845b0a82058c7008ac71d2e01249848c9f2b1a195410d81e103ea3de2024c0072609006e00380bb0832194435586d5000e002c00d8c971591006e003800b003616148fc401b8016001cae99279287e19443298f57200a05040b1858500365b6c23492b70a963e0cb538f8b28d62b0a00dc0070176002c613801b1eae058c7fe80490b0e248c47d96fe8093002c613801b000e382405d8e0108363d5c0b18ffd29f6125475a879f1596226c96493871be5002e062804929ae015c029860f000e02ec3bf9563051e002c289828b157a073414885d308461fdc5a642918046008473b8ae70d122b42005c28f000e535c02b805500a602ec20c800b068a06fc1488541190d0a46978817d017600f478f8acf20010a3eab194d700ae015402980070ca2405c7c58ffd15962bea062c0c500910a2e02b805329ae558c55e81cd155a15d40474049a75e0122139c6511b9a373ca548dd4826f36e43448db6809304dc4158048811f1944b064049826e001c30780bb0f0e1b8c3c986510d5609cc024808f0c5a16d41458c83099a152c2b584ff02ce0a3c7c68f5f0436050422d854102c65212145c137011e18b4024800701761064369955f0dc61e4c00385b50ca21aac05d828f0a820a2a047c0490ca21aac003860f0176106425c950f011e10d4148828f1ebe40340a08541092636b46d28da71b522a5c6d5879d0f721c4c338895d12c225444ca97a11b9660ba148c0070f2647ca047c0070176106425c80490ca21aac3078e97011e0a3e32889ff190e2a3c2e985c91b6d023e05d84192a1e3d7c8069001028215042498405084a23c448893f0809309cc09b80070c1e02ec01e87870f263d5c0a0845b02c6023c316828f19061334233856b0a163b740b3808d0092086cac6428f800e404c32886ab202e1e1c3c985671ffa154453b408f826e001c32886ab202e208c0478f5702c602ec22d82730c1e106425c863d151e17bc1488f1b051e012c21a91350d22088c6ec8e6e8523001cadf831f0282183c70b8fb72bf62552147c0070ca21aac80b87870f2615b4565962c84e7194435581370c1e02ec1e481a505ce51dc6438f0304e618b480e828f20020a2c2028551091a3b92147c0bb08b60504641854b2d210a2e80e86e30f26001c2da87870ace40042a88d9f1bca172c6f742738ca21aac00381a528ee321c78182e70282183c05d8419097218f480685ef092636b46d28dab1b522b5c27480d4826f001c3228509026d069632886ab000e02ec80b8efd0a8a321a09bc0bb00d6150454e4133990e408a035c0072031002e029805729ae002a003c00700d602c6ab18a3e80d7001c02b80530f0e1e4c2f3806b133a2de2035c5e7000e535c02b805300ee18a431392ff0017558c0058abd039a351c5478b4a8017558ca6b805700a6194457e8b4516a652a40e640078f0e1e4c3ca86d30ca21dfc14880b1000e002c0d0819718e601ac1e387f91cce4c5c75b8273068e207cadf856b185501ae0588787000e067400582910db604dc0358e370266069411f850c826704cc7b84137800e068409b406b8eb201aa0d2d5eb0266309a005c007033a002c1e3800701620a44369877f034a17ac0d081971d321fe414788270caa0ae414581f5011664aa15cc0bb184e006c9628e0524f232145638e011f4e3d7c16e841f02c644d2147d44d0176106436d86d30caa1d7ca8787530f1a) (ReplayFast.packedGroup 6 0x131416e8345039e2f4c1a68c3902ea05dc1d0872125121934327882f106216042c1888311fa216c438889f036a10f406b814704123d3c7638f091e7e111406d834a839f62544cd86ff0f4e073cb9683a117ad0d163d38c0d039e302214dc60f068a2f720edc5e70bd20a6c5f685e90b460a6c5ff86330c5217a46208c450dea15d460794752e4e0f442998bad297a108461d843503b50a6e24d85a30c6618a42ee85e70c1e16fc37187a71d061b3c5f48beb17be1bcc6e289a31342266c4b3895323b657141e5831b252e2f9cac7829b27e51b8e5ee85bf068b2fec4e98bfd026e36cc64d83450a662fe224dc5e91892168c31986290bba17a497385e718022fbc291849b0b7e11d47588c43141e311c0e78c3d05ce14ce39493f32b1e112c5ae829b8a66381a0e7d38d1342254c4d1896713361bfc5a0945b305e365cb9697d50b06073c110858109e60a6c9da46cf99c232aa2d1c5e70bd216fc2d186cf0dda2fb43768bff188231143718c328ddb1bb45f487150de62f743d38e830fd6268c4b38bdf0c024f2427685050a161cfc8dc96cc8ddb1bb451985ef0bee4f24276871b312a268c485973d084630ba38dc7a70dfe11d438a8cab312a268c4d0890b12ce22fc581873b0e7e024c34282d5045a1c6c5288727143e0c141de958304e23ef419a472797822edc6cb946517791c6e5e595751b2e2f5a376c6ff17f61c5409b85ef279213b4282850b23722ff43ce8401271a0b5493846cf8bce16fc5f78c011886311c3718c348b471f942ee85e925ce179c2df947528ce5c9ca2f83d1290e496c12286d904c2098c1fe83fb02e606042e68035047e0c0408393c90bde1b3c2d19449107a26944d986ed0e3631045978dde8e371e9c63c87ea8ddb16fc2f79449107a26cc4d298950e4e31022d1c3ad0b4636b49498da88b4725ec23a871b0b463a1441e879b134a26cc9c688070f6e3882367c5ef0b7e528c6218c7d0ea6512441e89a50d9e378c68e943318fd1b3e23a8a330dda1b3c746844718b91d4e7128daf1a5a323c1e08a7e8e931c544d1899b12ce476c39f926505aa1fa2393cb2f18891c6e64d8def026e37aa376cd09198e31441e08a2a8dcb55c482346e38f4211d42118693149655142f788ec8d9f192c38d86ce8b670be42004007800e16ca36dc007281d1b4e00394068d83001c8974337800e0cda35fc0072d790cee003833a8d6b001c3a446a5800e4aa2348c00725291a3600393488cf7001c8a64677800e5b02162c00705890a0e003828286e3001c1b84671800e3fca32cc0071ff1028e00380a28cab001c5424353800e0d4a329c0071449137e00384de8ca3001cc534647800e27d2312c0070e4d186e0038e948c0f001c95240ad800e02b22e6c0072e61161600397888aff001cb9f42c1800e0b022b7c007260d0ce600383388ab3001cb8b4413800e104a08ec0070239140e00391fa8157001c05544fb800e19da274c00724d5139600386ec89ab001c3cc44bd92a61bcc3d387132faa2d04c17868f043e01342c084bd0e7512fe8e992cf2f4611243fa44bd81e63bfa25cc4050875129e61f8db31815126e3ce87a71c4511c6bce84f888430c541d8925b23f90ade00387230db21bac15b43f38db21b843ad43c997de312460f8c112566311a1e3c9152e1d0ade15b84e48787001c9e796c085cb5f6417243038606306a1dbcc0f0bee3072181cc3117d60c0c60643a9982e267c5d0428f97de2e6c5d98bc717ba2f7c1e6828e868b1e746e289a112a6268c4b386f31682365cbea982f009a087c279834483b71ee434793c503b50d563dc82e886a34b3c8e997a304be47aa1a6cba7079a2f4a1a5c211029a00d21a2c16523490cce60d93e1183d0ba63898b8885cf311c608857518010b8ea848bd285bb3204ae28c38859f1a4cc9842b98f6e1efc60642ad8f6e1f52148c38505690a3e182920885173ec4924427396ce138a0f0c05126e907363d68a4c837f170433d41a581664e5a0bec0e1117105063c48a788277129c9bc41378b96499c957876708ea1dbcabd859e82671eac648410f8bd23c02062c4530afd02ee0b18a4081632c7c36086be811f056478e406b845652aa024d32717c5007622a90b880371c043b5400b844e3ca2003c01b0162001c982800b003a001c74b801b0176106436a84d68017001c9828007003a01aca3b8c87011e012474b801b00164c2464f83f51f4e3f741679460811f01ac024801d28ee04ca035c0071d2e007400d800b017610647fa4049800e4c1400e9477000e3a5c00d800b017610643ca865509ae4c2425c8345055a4414566964114d634ac2e28d20803b002c00380bb083200741a2819b00910076003801b0016031480b801d031e066c79a806b011e1ccc1fa80071d6a3f4c7d18e0d0275023e6438e551f5d007600d8651000e3a5c062901718b602ec22d803d0c8e3bf40d2854502be023c00e8eb5092a401403587591f46383407581372bf62b9470c8e111bf651ec42386590f82043c4b8413787e6002a00ec0071dfa057c05d8545034a405c22d800b007a1b6c369819101fa007479a875d22860434167813501822194b2b8f8b2aaa0edc1f980dd245a0fb4bc640c5800e002c05d86510d561ccc09b818f03363cd475a80930282401424a80ed2da6215c48c80c48283001c7e986510d56)))) (q (q (ReplayFast.packedGroup 6 0x41dc06e825301ae142436f86908373058c30784c52c06411c0d090ab021a45bc31090cb01c6025c0dc81b30656220c8b4887b02f20e5c1ab91728dcf411c5c18b8717262e04a619895146641dc4d186e712162c0a262c621219613148558a512b7d13162f382670f32058c30784c503711e6607480e3208e530c83b44c5821a099c0d9888310f61e6482394c322de41dc1dd84c48f3304b40b981af30411e560d783fc8dcf056c5464621838618843ca917f0c4e460c2aa90fb0c1e1b9c372c19703421b9487047958f2a070c31081a1208e1e540e190fb01e2055430781b31106221443792f50f325b4c05c9179091a5b548be81c30c42065cbb390e08f33070c3108093032e43823cac1c321f603c40aa860f327a42aa3c9d4af20ed1e368bf845f21c2066c823919d0126125cb794761831e42aa3a9d4f32e05188687d863f0c421d843a991788ec343ec0aa91810c1e15043c6907701c65ae40d990ab110a1d8482381952d0643823c6c4d10c7d1b9e0da92752155188687d8155230245fc32086211106221443792f50f1a438437390772e06411c0ca963721551b9e373815523021884444890101e2183c2ff84d909ea123424b9047032a594ca6190ab25a6398cb5c478da1f645fc078860f2d051e1e26690768eff46042a5854122f21dfc8658601230618fc31d8569031e5d2c87090470b2a024c43f477f9f5604640b395bf01b24ae418685588ed7070c87d47538ea616cc823471ba302187c3ae90cb2c0a1f342af871a8ec3116c2a096b48ebb058c82380e90366221c4938f1722fa220c97e84db24dd1d6e8c0861f02c606bc8c1863f0eb6432c2aa8c05051e15a48558195208e03a450c80bb24ae118c22d848d230a36c48bc475ba302187c0d7863f1f5604843ad90ab032a58140b390470f9a152c07480bb08aa45f42b0868d027d1d6e0d7863f2302187c6c5475382c6460430f80e90366220c97e84d124dd1d46266917c8e935a8401995e48dcf114c81a4009a15600e407481bb01aa2214c9c92f510ca5964004800f0dce02e48c2848d2ad51c9e07880e322fe1c8626890768e373eac34695be8ddb1154371c4cb22f91b3e0cc91808b6712bcc3545b181c652ba2d1c2431bb5161ea61826722de0ca4a4e431d863a06049db458192ca24cc48e942f065e2d52299c6ff13761fca279c5430b0d034e03381b280234bf444e801101a513261cb8ea6898b025c0bc42a5854a510a25fcc330b9e2fda25ac72d24ba16c4c8e43458d1e1a1c6c942778e020d14bc08276894f03647429466893712d438696d888832f7c2f4875124f10b7616e8bdf0aea2faa16ecdab0882369424d86931b4617a4414990303860b74c3986d91a2a31c4a338d57104a31d224dcda331b636a2220cbdf0af236aa10ac91700ae0852210c79d0f6e5ff21e4c7b71a7657121d4c82b31990e8e28d8e130ec10e86324869312d50e661c2923886a30c143d483bd19aa5c721a5c7a9077a5c7418289a6868b1c043f64333a43a03b4b29904685bb20a4c6e429b84b24cea147c159021626142a194ec83b7142499a807b80f6626406b407b81ae142432181db08820a3c16e807a851f29441c48e1280f7190c0ed829b0e3e5eac95585ef0bba16fc147807a85370bcc29e83d7042e491a147c64303b61c7cbd585ef0bce1f9c2df828f05350c0e3c1836a83b717bc06b85dd0bce16fc0ed8303053717bc2f385bf0536506c1e58bdd18021bfc98c8bfc8537179cc0389bb0bde180414d4303938237fc6fb8da1139e1c6437f93e683b718042f780d70bba179c2f485bf03b6517c1c2941b0b660f2c95583330a460c0c9fe8345269e0f221a2c5751af10c0e5eb97d706050cce60d9319183d076e2df85e90bce035c31385ef03b61c8cbd5828f05bb0f4416e428f851e0bcc1eb83fc83b7035c2f385dd0c4e1c8cbd581da85bb1f94a3386d9056e422c0e2932905fa0bfc6ed407b80f62f3460f82dd174101ee03d8d8085bb0f3498c407b9cbe34cc03d8cf0851f4844515828e85372f745f88bb517060f049c041dba5ca2f820e7c5090c024f22093c58509924b6a06bc0d710461a2c06bc5e90bba035c60e80d70bba30640ed812701ae1bcc38a86290bba179c2df89c11b8a268c4d0899b12ce254c8ed8bf313c62f844ef8c1b0f6e57141e5829b179a0f345d0857518061f340e784bf182d0a6e1e59297182e519cb9394870752098c5c3818127b23b9a0edc0d70bba306409386f301ae17742df89c11b8a0ccc60d85ef0f6e190c2768748824f035c09341cfb12a26844a989a312c21e9c37f864b0e261ee43478b411b2e60bc55182210b02160c279851f1fce5a32093c5dd183d035e2ee85e925ce179c2df85a30c5218cc24d81db01ae2fb45ff847518821c549e68c0f0dea2f642918c450a6630ec0e795c5024e53544d683a3073260420e7c6f508ea073c94f98272e59073e1e587a10dea25d44c6929681af0a6c29187a71d06035c5f489cd178e2f7c3798dc513462684299896717ce192c3de8fe7097a2faa06bc29b25ce62544d18cab0dfe1e9c30780d717aa129c2998c370c961c6494883a11dbd035ec4a899b23b626844a989a312ce1bfc74187a701ae14cc38a8c0d05722f2cae283cd07960d445cf40d78e2a62544cd91db134625846558eb10dfe11d474187a70a46) (q (ReplayFast.packedGroup 6 0x309a262c1a1208e00243938163035e06c444292f52c96099c02092170801029697580a521c213143ca40a5814a42ac004813909f7065c0ca871a898b04e472a835721962fd408980a52156058c30f8579230205240d0886f208e220c91f40a580121c9c3ca81391caa13141ab80a4898b45bc9b49168814b432c08588990af259d2006c009014a218c97e84d10f250026004854b2306155486596050aa245f430c81af001a411c31090e119fe1002006d1830c32058c004854b0aa245f400681b3110a21942aa90cb2c0a42ac26290e1014a529cc9c9261230113160cc875a801b03c4071878722fd00268c1861902c604e4004917d08aa02ec22680f101d2248c8bf904711f616cc58d91788013460c30c8139180a13ec0b180d3098a432c2b08503215600348708199208e45bc3ca835722d20cac004400d827230140b180d3098a432c2b08503215604343109047001a019c078921f22fe16ccc9c400d827230140b180d3098a432c2b085030c42411c855810d017659d40369939001a5b52310d0ab021a058c07498372cea1234b6a99388a0704e47d58197147a140c35f916f21c240845e744c58dca1312069c87910de24b444180d3089913ee8c1813923021d6c0bf96cb21c1137ea8f89f6898b261485542c982aa52c20fbd077099652bc90e917e801b123425984b7034245fc8bc9939215603c422f800c83ab013c01e84512b1906e61ab90ca829f005c865811302161d84870408ba9d623f200bc1d522fe04140dc90ab02d2022c0c885710326411c83b918101c2053c227846b08ce45e4c9c917d02be005a0a7d16f00a602348dc821b22d20cac2a186dc811706e4855815f037242ac870810d03aa45fc0b48053059245a48389185011607548bf810500a646e2045c4632156022c235846722f264e48be813510c621a447d88f513de25bc0a7854b2dbe1a2425c414f829e00bc1c281f6859343840ea917f059221ac46684c508de5d948c244c582d2014c0ea917f020a023487082c910d623340dc90ab00165d94898823d23090b260dc90ab164e45ba0eac1d5037242ac0d7895b22d245bc26290e1164e21ac46684fa83ab1314870916f22e60e5c1fc81b921563eac148948706b207045d8832f22620b240ea8139179e185c8c142c9a2a645cc83b82c905522e620ead5cd0056075406e924709bd13160c89047037242ac2b8819320ee46048b7970310a22324262916909f7057427d44c58ae241dc0c8904703264604b81884d25fa02440768359098a485227dc37506560fe41bd836121d91316b4f915286670a3484e9124837306e48b4818f023204e4199959d033606741b090472302454c876804d098a41dc31084fb233a13448c1863b8c2232ea310c45f08aa1d448bf44c582ca4604870813901c213148bf84fb0dda460c0bf85950c22304a27dc165006e493cb4644c581c200dc985970286670fe40dcc11902d20d5c1ac923b317256fa09cc139038643ec0b091690c42432c0ad90ab06ae506cadf4139838604e485581b90c1e43ec31f86450e4e1bb4199854b0efe3fea199c621219604e4b0290aa840311bc7d441398372460431090cb0c1e150c09c816b040243ec31f86450e4e1bb4b3a9691021a1312100c139037246042a186212196014c3078333230618ec83a918508c613ec2a5968109e64384495892506ae228c432835922e6454c1118135002a0804aa08299244a41da27dd18508c604140dc91810c42432c30788bb21c25a042a8917d08ce05acace803106b64dda199c621219604e40dc91810a8600e43078fab0c5e0d4c8bf845f0dce4384a53810d2d02218c432854b113a0d5cace802f06b2454c0268333108e555410e918515c644c2199d1531f560194199921d0532491c26d8b15040e137c898939122e104e60dc91810a8645a427d8139065645ba373c6212196180445d4587910e0ddc66f44fb8372183c432888509f643ec31f8727036513ee8b486e7208e06e48c085430c1e21b44969757230a21a444b8621219605a407e858709f611bc73a8fa9043608f48a99131009a0cb4b38949d22f2099c257969c89f7161c31090cb22d206e48c085430c1e21b44969757230a21a448080391f5645fc31d845f09e6152c45d959d21c200c43b5805f257e43b46bd836115060d9c27d476b8372460430784db22fa13d4896848d2ab245e22c3d1690dce411c07e8621219605a40dc91810a86183c436892d2eae461449f8869112e218c44e887b025a019c279854b11764384086858722fe18ec90e84db2ca645f4ace8299225a00bc15a91792bca4ce48988b1522a5161e07e8621219605a40dc91810c1e11bc3178e751f52460c11e91530b2a3d74898848d0b0e451c83b46e7837246042a1860f10da24b4bab8865110a21a444b86e70ed6019c07480e109e643ec83b862f099a460c2a8917c8ed7461405986212196183c0d990fb08de05a40828e751f5208f48a99131065a0104a4e46e790da24b443488530372460431090cb0c1e45fc322845f092e05a42798f13098b152c81341b98ed6183c0dc90e10332065c82390ab098a216483b44c5837243840d785dd0c42432c0539955098a51bca3a922526691316040947501b906e60b181af0bd217742f386212196014c3078fab098a580c82381a121561b9c06380c10372) (ReplayFast.packedGroup 6 0x2ab493392cb10161ed47a645b38b662da45738b1714662ab22d9d47d135a4a1c2d986211532499c56046219caa15d435f45b395622c644b28ae884e7014402b82730e46297c02a807500ee1ac4341877b0ff109be13780088a9f27442e989d88a73015c028917a89eb28044e8938913c9122652d927b148d0b3602b80530f16421a03eca6900fa0b34414882b16c50b3603e853925da18042ff80750b66199431080770e661acc03e85ef259626c44b389610e32183ca45983b0d1e0b34bea87410d761bd43788af708a615d42a780e709ea244449d85d7279a2792166c05700aa014416a82cd0912153c151882914ad153e02880530aae4182244c829160101f697685b30c4217bc96589af12a626c44b389610cca18c4307805700aa011c028805300ea01dc33787330de61acc2ff86010d821e74a45982f0d1e5f540b282d51e6e0b342a78455148a26d4244807c8a9f1e744a987bd0d1e60bc38c87d91166153c19085570cba430a360d2cb135a2c5c4cc8ae68cdf4bb42d986210bde4b2c33786bf8bde17fc3008afd15e6359c9338a9a8cdf4bb42d986210e3219bc5b285ff10562c4a337c9fd0c7b359c4e8462190464bb43108601160918865b8857515e116ce97685b300ae0154394976e8b6717bc5ab86030bfe2d8458787b710522d6c9fa8ad88a7320a45b44503a51a183227dc2471b0d033608080cc868b0d145e944c9aaca5cdc5e044c580a2015c9768d7f282d096638784e504b24fba25cc7090fc61b4c36044499506135219dc5f3126a26c4576859e858f035c31e401988ae19bc00c843a852f0584077848884bb1cc412e4213a746444a0fbd29d052d06e63e692cf042e474c395821304be11243e48e8b029a51c20d2c6ff0a71000e02580e70005053e19794b6817f104419d4025a102069483d814f20d602fc0c890650372053c83580bf004a06440d2907b13960f94a1841b9872e0f948424025829e41ac05f819b20ba0154839805320c6009469881f6804b053c83581a520f6009413381f320de09bc26240bf817e370c814814f20d602fc0ce90910372422424c818f20ca350c0d2907b00aa41cc18f833d136e41ba0dcc14f20d602fc0c790651a8640a40d2907b00aa41cc013807703720c7c19e906f085a09d424696988373370c05fd02900aa41cc029906320ba06e483782c726b6014c831805520e641740dc906f029e41ac0d2907b004a009c03a8077063e2a2c434885303ea10b4133848d017e03ac26242c780a6418c02a9073205206e425c831f058d13161f780088973014c831805520e606e40fb42c780ae4234844845100a6418c0a981a51516218c434886d11f623d449685570a8a50342c484b92aae27ba0dcc2751a61053e0dc814f03ef4d6c837414f8372014c831815500ae423402a907300e601d401d821d03ee42240a78dc320ba34c409c826710d21ba4163908e829f015483981b900a6418c81482751a62053a0fbc05520e6087401d805320c6055402b908d00be11440fb9029242609d46e488411a62126497a905d2122592c0cb906483ef07dc82e81b91b8507de02a9073043a00ec029906302aa015c846807300e201d403b8d310272099c4349011058e123484784b314ba42420dcc1a5070a41ea0d2c05320c606e426281a5260641720d2c4c50372015402990730442418c0ab81a50336065483590650ee227da0d2d029006e015c846802703ee0694264845708a24254b5090888993131402a805320e60884831815700be5a320fbc4c50372014c8318157031e42048328d430226051443b8871119a21f491181f6898b131482e832b2101131618f8dc283ef132400483e9210906e6029906300ae155c846414f9b86417209cc32f1515029602693b0802f28f40d14009801243ec00b90cb02b2053c05290ab09f6460c262855722fa04e48c0854303ee43840c884db208e06e483b875322fd07de00490fb002e432c0ac814f014a42ac09c91810a8604d443192fd098a155c8be84fb03ee460a09cc00921f6005c86584c50aae45f427d91830326067c870916f208e024c0fb885b10fa132409c41f789b607da09cc00921f645bc0c990e1014a42ac4328b270271131605290ab001243ec00b84c5219513ee05290ab001243ec00b90cb0aaa13164c2828f10e24604432887d0326067c870916f208e024c59384c9027348548b440a5801243ec00b90cb033606740c790472302438404980a5230615542ca887e814b002487d80a522fe066c823818f21c2024c0ce9181029e005c86581b910fe052443892f5027241a43904139801243ec09c80a522fe005c865814f0372052443c892d1e2e1b8a0dcc00921f6005c27d40a5801243ec0c7819d230213b430e878c801b64ec6fe4009814a04e461381b9098a06bc311917f001216cc0d140098372438426290ab00121c9cc9c800c8373140c36792eb098a42ac00487270c3e150cb5c81b90f29140e97584c5035e06b40049047098a42ac8b786e522fe140c35f914f0c411b9600481390c461e541ab875d21951afe00484c52156134483b80910a06188418f86bf21962264c9c84ad26dd1afe0b1835706b245cc8a982a92885188626290ab035e4c0c865835707f9140e2a58cff09f7432c265855722f913160048139098a13ec87044c5814a04e426291810c3e))) (q (ReplayFast.packedGroup 6 0xbee306856331ed009e01390ff0c2e4402063c4e3104e0be4b1498c1018e1b8412a8e2b0bee2b8c17d84c50b6625fa063c2f927a2031c0cf8401098a1c8c2fbc98f08de5eaa2d9c19f08010e1e1c381f11a01153e3e6868c8a73183c72a8d050ae638a2223d1f5147d09363078e5517e501c69cd8729090a245c12a8071088e0932271c60f17f6395461f4491888a0932162c0fb05890e8e03d864485b70e14c5c83690f9a58120ffc7bd079a61ec4d8896712c21bcc50f879d0d1e0d54c1d97d5153e07fc16d84551dfd020e248871f09c6020c1d144918e3e14642484277877e092413b45358de2146e349879f0e2a1edc1868af91036077459786171ba10f0e4158258873303643f29467290e0f44253838904c20f0c1cc45158c0207da0a3c155262a051a288c71d1b8d14361dd89888a07474cbd18447067d096631486330c6e0b1a000c00104b112e600084b8858f000416341b9800206e2253c001094d076e00081da8537000414d40d78002035a1d1c001074501ee000807a89ef000428844f5800241c2274c00118b9138e0008a20899f00046b944c780021432262c001237112c6000867a89130004bd7447d80023f3a1dcc001077110b60008e78881300046c443ed800229ca1f3c00114290c4e0008312875f000434d4373800238b21b8c0010c350cfe0008e8a85df000455542e980023a12169c0010a690b360008514854f0004bf9429f8002146a139c001127109760008e72849b000473241378002395a068c0011ca102660009284811b000471e407d800238ea03bc00105dd01d60008e2680e700044be407180022a2202ec0011c25015e0008e0680ab000423e40538002265a028c001246d00d60008034808f000404640278c32188c8c740258e261a3c17495970e750086391848509d5000e38a923c8003009c0018a69000213fc2848021004a27f409b89d0804f279453481c300aa014c2ee85ff265e1e5c3c489ed06de0f9c31f4003941229a40e18829000500860108025004e17dc4ee402793ca17bc53480250002015c028850909fe534c2428e5d29ea27f44e589d9240e640c9cd89bd141227e41e6854f1d89008e378920a8043015c02985690042070c0118d67008d008e01380210386008c03a807300ee0004038851d2b4e0cfc02e40278132000403880770042070c28e95a7091a008c0138a5300a2064c0c89056804f00840c9817300aa0004038807703864a3428e95a70046009440085ef00a20fb41fa825d14ca294c4d68779250e122452b4023800201c403b807c804303440108a611a7100860108601049a0094400882c804309343008027000201c426784c701a2026401095a70046063427487e5091a014403a82cd27da0c041fe83af09ca0dc42588a5320ad0936000850101a31804023c001282e03440238a0881a3209c0134099800201c403b860100ba01f653092c71a72147202ec5ef004a200402a8a09008e551c2818c28808f17bc012805513a2181494689e51c9e27e2013c001270629849639416804b16cc0128823104213143058cbb13ba15e45004025804a1a2c2d940258b664c7c51f4001804e00044fe400380e601c401185e9322e4e0cc3991c68003017400083d71379000602e807d04e64bb42f78051004a01cc038805700aa01d403b8001000645848b18a0d01ce114c7c8871707961f64a0089b1135a22c44b0804700120a7c39c8737130e25b4204809901a210e2023c3cb05aa0fa415790f9049a0a9a001c00100fa01440128057054600241f483e3008e446488f910308a608840ab8002808f01f402880250d3a05546aa400180fa0144012805700aa011c02990d72192435497c80e708a600241f483e3218a4334906822100023ae202ec07d00a2009402a805306e60b4c02e90d3055243221b9c2730b65017602e805100fa4bb42f7802700e2015403a82d3250200241808fb107de0e14b938a01138a272c3db8305079a469c8dd879122250b4e02e89bc854f055475c4273804e01f402b805109c627f4139860b1976015c029872d0a7227744e884f1238a155c86b42738c064bb202ec05700a239c2013c07d04e60dcc013863d091a0174b9c929b0bde182427a89dc80bb015c02898f70dd6519c4e5805100ae63dc169807300e201d403b8a0d079a26f2013c07d04e6009c3e3932a804f0dcc3eb827300fa015c02a8051004e359cc7b8ab908e6121416986ff163a296c5b8879d199200947f6915d054e268a013c2730e6601f402b802700a201dc01291bb236e114c02e90b70cba1234318842d2369017602e831f04e601f48dd8057236e114c028802501ce01548ae805321a60dcc399804700722a040a98a8b237e218c43492fd1202080c95f94af09f213dc8e0821f21d6174424686ff001246f498c87450b5a188202ec27300fa46ec1b9873300b9197607384f7121e244497e92f5295e5c04875819520a50176013807726b644fc02e842f2369017602a915d043a00ec02b91b700a2009402990d3008e101402e8dc3216d18c62498495237a0684829405d88a6039c0a9805d23aa01bc97187a7120a4a0c21c437384e6282402a8053258e1dec3c1837284e7015c02882730bde138a139c27307b216ce039807100ea01dc506427380fa1ccc1e592ed1ace014402b98f7090a09cc2d94621962e) (q (ReplayFast.packedGroup 6 0x461a0d2d13b03f254dc0b985f682f31fcc0d289a313424c84485891d2906128cb9e83ad03c6024c23080ed261904be5f78179178a1eb432487db08ea30042918ecd08462d445259269129e255c94f89212fee2d54049812f039215d42a8855308162234182830716de64ca0e4cc010b8e2f143d68475039213b40bc8733149617bc271844b1ca9138e52585c70f5a11d40e484f108be49a44ab8921075a12a62c585fb124505e60bc8c0083f70214060873c82f307ec0bc8ddd09522f146f185c9169e639463f44a9b1b637720fdc1791caa37820bcc523178a1eb432487db08ea171c5a88a4b24d207244a7895708be185c94f89212fee2d541d68093025e07ec2548929110211342a993e902f107ee5e2926912ae24845a885c70f5a0eb44a389a1149611d40e4861709da117c2f780ed006e07ec271943309de2ddc98e44ef90524f2a271d26916a2253c94f97f70b8e1eb452584750392185c22f80ed09c507ee5e2926916a2253c94f97f70b8e292c23a87ad0392185c22f80ed03f6138eb248857123213e20fdc7db0c9211d421186fb16a2292c5e287ad0b8e0724934894f12ae117c30b8921253e5fdc0498b55025e12a444081e30436251c4d085ef01da099ca1981fb09c64a24388840f0b8e45042f4861708be3a442ba847089c75fdc1248178895303b448084f88897070c16343ad82be2d520e5c52304920c143bb83ab11ae2364990883d23ce151c2d2408584f202141d68bf3089612a4307977b0c362abc5ee94b917fa1c543db869303962ed45c189d713a607945528dd102ca0ddc27744a9818209e40428cbb08961bc432483ad17e61c543ec84a917ba10cc2788475067625a44858967094263d4ab382690d26322a254c279197617cc37887150e1617ac5fe8a7b0d26299c4d8841912ce651c39d444b97ee0eb61d68dbf07a217a485143ad875a183c72a43ad84f2021438a89911a060eb440389ad250e306c2e08ce2875b021460d947504f21db438a87332e4e521ca33923102e609145698beb1bda0ae4191d28d28ca112c9e9935109fa2b52042c085075a15f404283ad0952306c963879b0f06209cc6085eb0b7e183c13c84410afa2fac6828965079624cc1d983b1186224740c983fd0eae0914760805f064512a61d680850afa30fa1d6c5a10b6502160428bf531b62fea042c3ad17f62ff40608b8304f24b1c3c193ed104e6444c608bdd17e617cc30780c1132212a41e5831b07660ec40fc8181030a066401a808520b246c413a9148810b021430644a984f21edc23a860f086617cc67087c2875b09e45f985f301825cdc2f58d3931821e0c7078c3f1912349c9f687b7075a201c4d8932128c6502c3428c3728ca51e224dc7a10f461e7c6924447888226a472344418be632ea219c5c30b8e2fd217ac6890d1e364214ac5c50ed10a4e2e48db283e304141f340d18bde07dc61540c78bbe111a060c6332e6e031c3869459095207c432e81a104aa1f7c1c284410f9a153c03e80c105d60facc5c86db03ee0a52063c0c70c661c34254863d0cba065c90785bf311e1bd414985b315f20bd427881dd0c6215f40684293818e1c543ec86f50e1a18cc254865d034209542f485bf311e1f7c1498bf317ea11d427893cd0676259c39f82d5093603041228b3309c6379a149c4330c661c34254865d032e483c0d085e9311e031c65d94250a3615f41498d05079a33ea28dce551ca510ce06387150dea18cc38684a90bd2623c39987ab084632ec27885730a362be47b781dd1ba21a140df995884ab0954bed408589061114219986b010a2b52337caa9123e2d5232ec2910c6518c65f98d711c461f6c23a863081a306fc72f40c1805a00a406080d085eb1c3431984a90bd218f470a8e551cfd07c6319900b0c661c3425481f103420bd4146463d91d618ceb9380708bef30045f78b3b186911ce8fa85791be101c623980710bee3002318c6f50d2618cc67482eb132651540ee80b32add17de2fb847300e2311a314c72f035111ce239881f30e511ce3148bfd018e11cc65d86290c621c3465d8579103e2604598877b20b632ec2f58bdd0bc62fcc2bc84f10dea11d43ed990519ba18ce38b824b074118c66b68579103e358a314c62908e63952314c81f08e632ec98f9234845308a471a45938ede167a239c5e9103a61ca0d7c94d124901c603881af17ad0a4e2f991ad1b2506be0388bc10b26031c38a870d060a186c65d8c1b0be606bc23a86f50b8613c419d890b12ce1284c7a8f3b01660b5414982451dbe1dcc3b680b0835f32ec2f9830517fa1ebc29192bb197606bc1e68473284e2eaa239cdd72a7a335a0d7c5c10a4617cc3518d11107a05cc2cf847317d6031c38a85eb01964fac0d484ed035e47da30dc70d3205164e38680710bc616cc5fe857323ea3032038c0c70e1a164c2f1861b0bee16cc30189b112ce01c45ee95a731ad01c6ab3868500e2583a310d1f505b9186e2fb80c70d26164c2f1870d0b66180c4d8932112ce5484ab38419315a2f72301d94b23ea2fc22c9c70d0bee2fcc30185b30f3e031c34986f10e2a29ec2f989b114ce4c844b384190cc2559c0ee8bdd0bd6164a301cbf70bef1c34c818e54818f1c3406385b3b20632ea29fc7830ef6602c29f44e380fa153a14ad2331df20a521a4c30d01b2581433b835b0691) (ReplayFast.packedGroup 6 0x11452c4131817a0e4c6008d45025e123409a8d13026239b46548b390b9204ca098cb950b8204c445488ab128e268c9df93a11d2104c609892052aca09240f286f115b601144d583cf039904c612481e50de20c144a788a7117a4d2c761946313560cd45bb86950d2e04c40e54135980204bc18280bd0a46351432487db026a481444687b5180204bc38585b30b8217ac05e8d390f0605740f283bb2aca44ec1e5834f2b4a0daa0aec7df197a1eec3dc8c95196e4a741918a6e826b253c45385eb0e1604d41dd824923ce2b6c20c80b331e104d672a8cbc817b04bc60080cb0182099c6a2848d0c921f6c5e28a0b141e310c62486f10b920ef43f994271342266c5d788bf240a1c5c3ff98af08ee11e40b98175026a0d445b6812d03ba077c0d1828d105e21341f780bd209104d61de86f10b921fcc4d0891d1346259c9908523026a0d2c2a28662826b1bc40ee832d051a152416a97d082671bc43f989a1117e268c4559321060a07941248b4f16e64efc4d583350d2a1a5c920412f980202d605a8133063a095c060815d0b8e11d4291812f0d0a2f1418a93b702e60614bfb893502f25f3c3848215165a3a3a099c0b50182057409a8d9d0eca05745e285230b8e02d406081351b3a05e4bfb817312ca108c3d68549026624244858947134605dca4141338b8e108c37d8475093a04cc30b81c31b1905e621187ad126a24cc41e9321123a2694a41854902ef0cbc299415d826a3584b9380b4826b02d40978bc50f5a163c09a865702ba266c0bb8daf0182378cc2983bd0fe505de0ae899b1236241c09781350cb62f140f1865700760c1405a826708ea07440bc85c728fe2d541d6849d01da0cbc231817710824bd4b2480b7012a236a0bbc0c116ed057609781350cb62f140ef8657007602d4133929f02ba11d40d28aef035e05e42e583bd03a24f0c9bf89a302ea05dc29581c8835f06945778bc5025e02d409a815d240a196c0ef865700760c1413387ad0c921f6c10381af111a14ac29685990b2205e423a8305077a07441d589a304a207264858833093a128c42880ed016d06be5778475253e163c3b781c90b9607442d289a302ea05dc485849d0946118407681af2c91081e0d28aef178a04bc05a813502ba11d494f865b03be195c01d830504ce1eb432487db0b1e14a40e4888d0b9607442ad85a51346212c0ba8177121620cc24e84a310a203b4b2441a5978a04bc0ae929f060a1eb432487db0a4625944468553034906be42888e91066212c335843c834b2f140978305026a195c32d815d253e25943d686490fb6148c44681a50b8e11d43e781af093a242c4d18206835f04bc2318bc5035e0eb448e89a1040f074474841af8c2e12a20d2c0c10169057618287ad0c921f6c6d78523111a1f3c6f0413597de069494f8135049e094436686bd178a0c1405a8267025e1eb40d78aef15d605e42e583bd03a2268c4d09321117e198c19a8331083605741038111822204342d24207906a58fa0d7c6490fb6148c21185c7037e2ceca418b47285e22344ab85530f9e2434490849d075a03b40d7910682f3163c0e44135978a163c0bc852317ba04d44cd827c826b05e42918bdd0df611d45758aef0a5a14ac5e28305025e1eb432487db0b1e481494481c90b960ef424587f3075626840bb88bf16da0cd4117815d026a218c44e882f109219a4155820682f32f1418287ad0c921f6c0d281791119069605a8bc50b1e253c4cd81a5290609f60e481d18b960ef429941a59b5e06940608de2834b0c141de934a82f32f1405a812f02f21ed409786490fb6163c23a86fb2512199c0d281c90846171c0df9483168e50bc4ab84630aa6243424e80ed0e6a11c20e4c1fb1c49069637d87db0c9211d49448711178a4a7c182812f0d0a1eb42e583bd0a66169475789a3134205d40bb9321117e520c331833506622bbc70d841b02ba04d433e886303fa07444174179860a1eb42c78daf0182378c37c9853077a1fcc4d088bf060d02d60978bc50f5a19243ed81a50e7a148c05a8ab7156631fc6b086fd03ca0c141dd824903920c9c9b189ab04fa08b40e58179017204c442883350eee228446088bd02ea4c84902888d0cc6559420e883310920a8414b432787760c140f285230f5a22a445f8ab5060f0cc43e88de0839709241dd830503ca1bf429187ad108a21440e581cd04fa22a445f8ab506621f4492042978cda081a0e6c1790171072e12483bb060a079437e87ad0eee3acc0bb80b883931a646f041798776024c23c81ca816b069439e8523025e2f1423a86fb0846171c0e4860f02f2079447289f1168e50bc4ab8037016a17bc4868921093a0eb40e684ed09dd07366898d9d16ee0c140e6803f0aa641120bcc1a50e7a171c21186fb08ea04bc5e287ad146e28ec14b8d1302f232fa14bc1a5178a04bc39e81c9197a1a143498cb910521c1499441c98d0a0724654829728ca49f214bc5731929072637d81e5037e37e20d2cbc50b1e2fbc13c81c9086617b414b81e5060e38941e081a4860f079437d88e5037e39b214bcc8f197e400c65441c9972a2fbc0e18279178a07e471283c1039107e60f285c713e22cec4ab8173121a248409941c9978a07945f781c30c1e04bc2e58eaf11ca0c9c577841f0392388c3498e1f1056076a0e4d13b22124b5cad2916b052e))))) (q (q (q (ReplayFast.packedGroup 6 0x6be01e88ef034a3d1c0e58f2b034a3d1c479893d11e22494442803b1e22018c36386b90ee606bc0cb81951fa23aa430f84991432175c2ea930f0b4e13720e5c86f00763c44025864f0c9a27dc0898cc30aae20bc7ea8fc7012e072626d8ed2835f23bc01e803b1e22012c327864d0a823f440cb8f2b022620bc04981a11d510696477803d034a15140c58ef2834b23e4436803b1e220694a7f8ef2834b23bc01e818b80763c44025864f0c9a066c0c78ea91e56024c089882e82673f4431b8fde80db08fc0d740698fa6118c1e3815a8077018c01d8f81034a05ac1ab8fc100d23f0c036821b0446087c7ed8f99013204dc08180f901fe3f2c7a38ed31d52188c037c2a9148501b60368ef3007201a47e181a502d600ec7c0804d00c6193c326864b040a22944518905026608ec0c58f99035e3f2c22f884301be119403741af88d6041c29d418b834a04cc11d864f0c9600ec7c08205113a220c0368ef3007201a47e1804d00c65dac7e5846b1cea14ec7a381011c163aa2099c64f0c9600ec7c08205113e224c0348fc3034a05ac3248f6b03d2099c099845f08c63f2c7ed813704863e6437482711d5104ce327864b00763e04102889f112619247b581e9034a01b4452894511463bcc01c80691f8605ac02680631086037c2048fdb0d3e0b7c099406d834a00ec7c0864f0c96192408c95bf2a360c7c7b5821d29cd01a60d2803b1f0201a4779811903160874a8d8f6a80d3116c0d283571f8200ec7c080630c9e192c2a2806d11ee23e4451886d040a082410f829905523e6476980f9277a01a20d2c03b1f02193c3258fad0442081444f88f1034a3bcc0d78fc3036f116c03641af9f5a00ec7c082210c9e192c102889f1126069477981af1ed60ad4452894502b61d247ed41af8c9e192419681ea834b3eb4327864b00763e041108205114a25140ad8fdb1d26062c7e195bf017f11b468080bf047a5b8a0c5c64f0c9600ec7c08205113e23c444e804d00c61934324803d08b620e421485411fa206740d08f4701d23aa20adc64b0c921f4c11784630d4101be21c8fc680770d647d680630c96192401d8fdb0fa608bc23186a1128a233c1c0406d8c9a19242a2842880770d647d6836706be3a4c327864900da06bc1b3835f1d261e040ad818b00763e64036823706b23eb40d28fcb01e601ba0d2c46f1cea3d1c077806f80de10447e1415b80763e64036823706b23eb4031864d0c96152c2b08fc7009e115421d890311f62334911831f2b7e3bcc01c8ccf2ed63d1c7e5846f1ce900ee0ad814d029604dc7e581a50ac214c47e3803b01ce03b476981e11d5106960ad806d06b23eb41b3835f1d26193c324854f034a13520adc06d06b23eb41b3835f1d26193c324815b035f135434681a5950656fc7b58ef3065a0b940f5415b86ce0d7c7498781024a056c01d818b9f8e11a4543415b86ce3a4c0ad8fcb01e219c47a3415b846e11bc73a8f4701d2038c7548ed30576594a01dc455009e01b41ac8fad00c63a4c327864900de3f0c32c8d011ed656fc01d8ef310820cb4879406f88aa013c031864d0c96192401e967100de232c48288f9087610a42ba854506fe493c779406d86b23eb41af8e9300ca01b40ad8227045604947b58f9903a6196415e8fc3034a062c8ef41a58f02018c749864d0c96152c2af841302963f547e3813708763f2c47d94fb2e76185c48785451fa213e465d8ef3033a1ccc06b418b8ca20bbc20a41858a8e16545f9415b9d2608841138f811ed60d7c1b3844882673e641f88fde80d353c479540638c9e192c03480631e8e056c0b081551de63eb478883592b7e3e04a72864f0c9204ca031c06300d2193c325815f02b205947798f111f5a063c08c835906b63cac7c08205113e4bd40c24133863e0cf409941859d2606740cd8fd11d52024c05c96af091a125c7e18fcb26fa0ce20bcc09302ef066c754415d812e04d60c78f2a826707ac7b54131a8720e62097c1131a7904ae11e80988193097c28140bd8de234ea03cc12f008a1c1c03c85130bce11ecbf2955f212663dc7cf965280f304bc02287070e46140403c80cb05f239a43af4079825e01142c780c9322a37e460081331a2602f44d1899b264222ac94f812b0bde01e2095c5230b3e1b34095841930da02cc5e28adb172904ae291859f0d76351409886628193140423d87070fca181c2bf935d0c1a04ac56a80c9026904ae3f2857f04c6098403e85010e0e424c2228563258661b401a81a1033204aa09ac7e50afe1ecc17440798a021c8c23d870709ce06dc30982c1212601e4961819f15bd04ce2e08df882632f140f28b94817b344c67c8c48808b04cc3d98131178a02f4600812f026a01146ce8cd11b36172438b869303164514c988c6f05aa082a022d72702ba3a4465e8d070b920f04a19978100890576a3382e902ba3e1c2ba8c9482bb15d4676413582662f1405e8c011b323a3c61f97270b9232e45a7868529523a1ca3285751c7d04ce0988bc5017a163c09980851b3104ce06086f104f233446cd8c6f22165eda098c58f0262021409781310e1602f460099031caa366a098cbc5017a300409794751b3a17246cc942718de2d3c342868705c502f65e28c43017a04bc098977b072630046a28d13172a312437885c90fe62d3c09989a30d0a1a1c5af88ab2a12) (q (ReplayFast.packedGroup 6 0x42d40368cff21d206cc4428865294e46bc22a910d02ba058c0d98889120232ec03780d723521ccc27c406da16a00e4886816300da61dcac6809fa312089c04f406da21a00e40b1958d231244340b181bb0b0e0352028d10d02ba152c2b191a1039201b40b5905100a2029204fc16f2279014622a804f221a058c307936d0c3e46bc04f84d1039a420424684ad2e02467cc3b885111e6014204fd36d09a2027a0e6d189216a00e424391b3312608bca3d986b30ed05ae0369189039242d401c856323421154027910d02c60574052860f26da187c26891af210212cc0cc90e9115a45bc24391b32eba5c1a036c06d014b180465d406f8c4e32ea036cfe306a6036403781c90ac6468422a804f221a058c0ae936d0c3e13448d7908109660664874809700da00241528357233101b60b5810107ce46cc85a806d26e261dc114913c80df4144037936d02d6072485a80390ac6468422a910d02c605741ab84d123320d64840915901225a7c152885d22de029409b91b280df44340e48fe306a606b43c1905102c6068c1ab8121039a46641ac908100de45620e6c5ad32a60ec4a3a86d90ca60ff20e4c55f1fc606de2a795be828b059c08c8fe30442089c8ac913d1506195208bc45f01eb132c8d4409fa10244348c4809101660024115816101de06c4a218885110e0a8c97a88c922b202dc1338041022e56f2047c4550c32468426591b080e706f409b406b80d6414426691a109a246c42ae804b0226051443a8073231213348d084d123621574089814510ea23fc58d919f00d6023c24391b308ae10dc20195d4811f414401b800901d608ac047407389ea01cc8d98009045a4862035c09f01ea01ac06e418581ae18fa035c1b70da2134420784d12362467c035910d033606440cf90b521d216e40c291ae80d706dc0d78009013e489c89e82252986099c07a84d1236213348d08299001201ac8c481c90c3232ea0e4c00901de183c28281d502a205546f490d106ae491a0dbd4c304a63f8c2b741afa9863f8c0d741a59fc603c407780e3235245bc84081a5298606be14082890add0696071908101e246a425991af0c2a062e26891b082df46247f18221045608bc8ac916f02de46ca0bcc04f00be136c8d0417781da03840ad415d81e2038c0add1a909a2420209ac19d235d04ce0c990e8825b115422d91a1081a467a05fd13d02be04b48288133235204d405f8463236613d49a2918906f62314463889d11262c54a4e829904ce5d240204135a27a04b407080eb210245bc1f7934523125a4c46288c7113a219458a9697053256c487440bf809a057c0968039017d04ce828804d02be04b401c845f01da02fe05f8107809a0fbc1f2800900824dcc8cc40bfa68a3bfc8c440699a9e53c2031c38f32320d1a028c40508a2109201dc48d1d3500ce01d8f1100663bcc08581a51f8604cc325801d1f8e0144ba58ea880a300ec78880331de6042c02881330096133476980e10122077a019c133034a3f0c01d8f1102ba018c75480331fa25d047e38455035e06744828f4710f227dc0e6406382ba04cc0d28fc300763c44ba5819b032a3f1c7a38f2b08aa137c0d740338b7e04cc0d28fc30166041c7b58033047604d2019c1071ed606947e18e931f5a05dc0318fdb2d4200cc05f8cf680c70574028806300d2056c30f896303163d1a0bbc051034a3f0c01d8f110096193c32680310212046cb508f2b1fb6024c41b815a82df5a840188658826b05bca8d811b2dae06a2083c1a51f8604cc2358135044a089c7cc8fad020e133a09ac1770c3e04d47a3417782ba04cc01d8f1100c605dc7ed846300d23eb40bc8889125211347ef86390c5a3d1c50c8fd482f301440d28fc3026611ac01d8f110096018c95f8f2501be133c7cc417780a204cc0d28fc300763c44025864f0c9a192c0bb8f47020a05b40c793391e563e04089809330563fba0bbc15d00763c440748146826b04d40ae805100763c44025864f0c9a044c049981882bb04cc01d8f110aaa155c7ea84cb1f8d01460d28fc3026600e477980371d520404257864b13e611ac01d8f112e9631349be956b1f8e01448598fdb0aae3eb43e98afe826706dc7a38fcb02663bcc01d8f1102ba044c09a415d9f9606dc7a381331de6057476981c902ee063c0bc8f2a839300ec788855503a23f520bbc03b1e22012c327864d029221c40bb883082bb3f2c0db8f4702663bcc0ae81c902ef00dc0bb41c981ce00ec788804b03bd0576099815d1de504ce01d8f11009600e408581331faa07240e88ed301ce077c04880971d52064479541df8c9e19346b241c982663f5401d8f11021600e422f804b0c9e19343258985073e21c443c8fc7106224b40ef861d1fa2067c75480910391077e031844d09e618ac7e8413380763c44085845f0aaa185cb058f150a8604cc72a41d180763c442ab84db1f8d06de7e5862301e2117c0d28fc300763c4403181b3110623ec0d78fc72daa123444541af8c9a192c2ab843a834b193432481a508b606dc2138ef303a206ba0e5d5032a3e072a0e8c1a5036e3bcc326864908b610a42a08fd1033a3d1c01d8f11032e3cac089864b003a3f1c26684cb1da63f542aa94c6839b065c79541af9f9612542498ea903423f420d2c1a51e8e23e4436803b1e2206bc779810b0a8a5d120e5c55724ed) (ReplayFast.packedGroup 6 0x11c02d821b257d016e43e804d00b600248688113012605dc0bd8595236102ee00490d10226023c8d4804d0336414404980bb235e05ec2ca818a8177023c8d4846b009a0024868863500d712b40354097809a025c070805a812f025c00490d102b221d442f88710226013404791a9020a05b4025966f053202ec8b7813723665a1489e8239008e11ac233919f234200f420281cb040620c43329159038e086205dc00921a2056442f804d011e46a4082816d2e8e456410091b308c608b4447805a813300248688113277228440a4408f809a06742769405009a01ce0e18cba80a3063c874404188be0102026c00921a2443402890e9009a183c0089682809b4434026805121d201cc8d781a120a2023c9b6800921a202642ab80a58996468204cc0e900123e14868408f81d20024b4190d080a344340288197235e01ce30f8cba80a3065c88680110c1e013400490d102aa191426890810366220c97e81952d864142026d10d2362186400490d1221a4ee40268011028d013600493b9221a46c400490d102aa034c4fb90e9032e06548d79051143203a492b80bb091a1264231812d233e55648d9401181e201348d44009802246c4004910d0c320142033c0e9034a4142028ccbb00a20044004864280a30024008863f0a12035a026c0ef01d2038c8b79051210213fc0d74009809a063c87480092352117c00891b10c2e06740cd91af20a2125cb7a404d838642d40af80092352117c00891b10c2e01442a5844d124a4bd402690e9032215c40c9905121025c0c8d7404da16a152c8d4845f2362185c0868dbf243d002603390e900e6067485a810d02be067c8288105011e13d41f78359098a46cc0049159089e11ac075822d009a61dc423408f80e605a40ce90b502be067c815905100ce43a408280510a964624047800b227a026473a844f08de11ac8d99877085502668c48231047208f48ac80092366624c02680eb08c64b72039c1c3002246c431d91ae80db13348d04067838600448d8818f216a064c8d786111b15016e0cd905080a3070cace8125117600448d8994f31d230aa009d877027612b485296d525e50046009801102ee4142008c01300a200448d0405189b64204027c0e701e9004602d919f00a200448c4806d0026067c0cd90e9216a04348d78543009e45bc0b28169225a46a49af8137227a624c1c1405b80a200448c4806d0026067c0cd90e9216a04348d78543009e45bca53886d125a037c0b48fe300b646a4a0280e72eae42048d9846d19dd016e31784af0d6a4292027d0b500b6019c85880f302b5010626891a8802701440099051033601440cf91af216a150c03690e9216a0434008918902ca01048d0804f08aa211c115822722de4d7c89e404180da43a4086805101fa00448c4816502d2136c08b805f108e086c1178ddb2365004e008918902ca01b4874805102d2004c8d08563022e5c54b028109216a132c8d4804100d212548cf8179013e211a020c03723120594c3b817909b6027cb6a908110821234ba8401380da43a40498037002246240b2805102d259f47f1804f08aa01045f292bf10a221a405c848d002601bc85a98772d2e60d489e831f26dd01be0db9604802700448c4816508aa00dc0278041257e21a403690e900a205a4a7890b52c0a06742a58012808301b48748093002246240288169045608bc0a2809f22de46cc03781372351004e8d78455009e02cc01b918902ca2f94922801328f62144a02919f312659240828073013208f4020406d8022462402881691176063c2a5856302ca42d48d08039009e11540c890510ae2064c84091af01c2150c0368105011e490477f801331264d14095919e811f086c117804708de46ca036d1af2352501424b8cb0802301441ac915907ca46640369081011e43a4154805101ca041c7f18353014a41440cd819f216a46bc0088863294d039607280be820f014410f80bf87de45ba052c2a901b21abca4d826710ba228458a95a52279023e036908100a23f8c1a981692cfa22ec0c781910ac60d6485a91a122b2057c22a905101c240ac3bd8fe307de0e2c083800905c2099c19b406d80a203dc26c8fe306a603642b890e900da5674b02802f207242d41ac82990e624564047862b235e06aca538863113a2c5489e828303e5023e028835922b2567407b90390e62581485a83570ae213647f1835301b205a4b3e83ef13b60e2c00482cb0b76087c1299043033e02fa036c0510ae243a407b8fe306a61e0c0b4856323420fbc1f2804f001246641d9806d033a067c85a902b20a2057c04984d12d9e46a4037840923661d8c402873905324442036c0510ac6468422a854b0ae243a47f183530ef605a4b3e91af00da5a0485a8119067101be8cf98771d1101b6268940480a34434028806d26da01bc67f835721d2466426881632102025ca2182a9014901be03790e923124434036860f26da187c8d7808f02c601440ae9605216a068c01c84d10966017c456916f039a121c2b991b3045e38d2037d10d00da187c8d7860f00a216b44ed83d90c1901b6886805100da33fc8748357233201bc8d0815d02c606cc44192fd09b6420404b969f014901b603791a109b601bc8d08117221a01440ae805f2c0a01b206ac4db210102961ac915880df0144b028455221a058c027805102ba))) (q (ReplayFast.packedGroup 6 0x2340e18cbb00d201cc0218803020606f402383e907de019c9a383f5003a0b54028921105f2024c04c806d033e032c993807680db019c8889211035601fc2df808f00da0acc38a83bd0f5227a49398bcb0d0a1f34be689d481270d3c1b4408d80d201cc0218803020606f402383e907de019c1b4934707ea00740e1819103261fec90882eb00ee2cd402481830026074c049406980e606f41f483ef0086200c03383690f0a4d1c1fa801d215e04fc08f80692ac101ce1f4804307de070cac28a3e80d70dcc042406985d64842033c31b28ea5022030d7d31df1010e1f7806115f20fa415a82db0086477a030c04307ea01aa026d0eb231642dc04c810d065654d4ade822122b9010e0b4807505d6070c02683ef07d20fd40218af515f20c3415a81ef24765674142827f050e0dac0ce80930c8e3be426b901b0119010e17c82eb00e601a41fa801d009a019c1f783e905aa010c047806100da0acc2e78097877a2f22030c3f5003a0fbc1f4918b00c22f0c2e78bb480c30cacadf90b68087099c03091110086023e5e28bdb077a3122021c06100da0acc38a83bd0f52010c4f492731346266c5e5868512ce476cc7a8bc72aea551c96585f3179901868c591bd21d606740cf90b720a62c9c19598a310d2214c0304069838605a41fa801d009a019c1f783e9031e064c148806905d601d404b8077a37a023c03b4097824222ec04b830b22d9025e0c9819101260c2c26b40938e1e015426093ea811f42ec195919280ef2f14036cbb1079a2e5a035c01d009a019c908406987ea00740268067031e0a44908406782d2040c1f783e90636521ca3a978b062a22ec9e7836b0466419cc5097d3043101361fa83ef00d601a40b481c307d2030465d806d0326178c042807705e60bf4963805d0ef61e0402781fd00ce4b5c04c816902060b543428ddb0d4e048c2b385ef009a0d3465092ca80ef040c0b480c100ee09046ed86ab23a60c0203bc1c300ee519451f407787ea0fa41f7806b00d2070c06092d7197601b40c980990bc602140cf801d00ee024cc5082bb2132022e502808b226e41ec13a817c8117025c1cb8bd305ea42fc005914a80ef070c1fa83e907de01ac65d806d0bc601a406092d700ee022c8e8808e8117158c306407787ea0fa41f7806b00d2070c0b480c125ae32ec03681930132178c0428c2b1a0610fc03b808b2221024e03480c125ae02640499098813342dc8c5913f001643aa049ca05012642b489b90e302be0cbc7ff40938126025e3e990ee81270e5c5e982f51d9e002c85f408f9782340c85e406d818201a48ff87fb0ffa007402798a1042e4b5c84c86ab00da022e61690bf232e494c99b857d0db901b661b8d41217e473c92985431a4d01ae0b483f502320674c6e813e80d33fa4c67831080cf141c77d405187ea51a49639006809f1dec181404d97b630d45ca8891178901061ec86ac8027032c1468ed7098611ac03a401189a60b12004c00921a2013485a81530216004c00e910d0022019c0ae93b901a657ca00ec00921a200749dc85572342035400490d1003a155c8d093b9009e004a00ec0130012434402690b502a60a3c44c91af30ee064c0cf90e920a203b407091a9210218d4235806a80270024868804d216a042c00e80412102004c9b6940500a215cc0cf90510d520522009c04121020024868804d216a01a400988612341004e020801d0c1e0024868804d216a132c8d893b90c32184488691af020a004c44c4069803a013485a800921a215dc2bd88988083007402091b10c2e46a4034845500d901a600e80412362185c8d480fb0c2246bc30c910d00124ee4868804d216a054c01c804b011661dc25695d700d25b5420188392dd24682045c01d008246c430b91a901f6186488680092772434402690b50216054c01c804b099a46840458b1b233e01a49cc408b8012434402690b50216054c045406988d60262020c041003a136c8d084d123524db4a02819301ee00248688557009a42d40a9803921d2067c8288069011e11b48d98b59012e027a047c069003a013485a800921a2026408581530072012c0498847011e100c06240998436027c0b88046811f00e4bb1874a80d30024868804d216a054c8cf9877092a01a200ec00921a2013485a80bb234200744399504803b013485a800921a2054c4438913003a06cc886401d8176468422a804d216a023c0528543235e0024868810b003a46a431a903c803b013485a808f014a150c8d78133009a42d404780a50a8646bc00490d1003a18ac2c6401d8176468422a804d011e0294c3b800921a242d408581530072012c8d88099025e420427c8149003a21d434792bf2366549404f40bb809a42d404780a50a8646bcc3b96d5091a12b48d4845f2a560024868804d216a21cc4c240a58012434402688992169023e00490d1009a42d40479610812f08b405f408f8aea309c00490d10aae468402690b530ee150c8ec96d480b7594c0d1405180124344026961121690136026805100124344089805b011e46a400490d10292540c05293b880b7013409a887110fa00248688159012e420405d919f08b621e449688f10226023c8d4854100b611bc23391b32342155c0e589ef0d12162202dc87110fa00248688159012e420405d919f08b600f443a804d011e46a4082816d0096) (q (ReplayFast.packedGroup 6 0x3d4022803300da01dc5da8abb135a234c4d789b10e2a1edc3ec830513062e0c12498d9075501de07a80e0808b01c401f85f30006011455d89b126421c54036807724621a4c625827b26d6198207accbb007e031c2f980ed000601c42be80f517923ecc5da9175170503d6382882707ae4c9429e82f300d20ff4c5281f0818f007c0638c2317e5031e00f8bf3003e2fec2f18cbb007e000c30189b112ce2fdc3499567018e2f72077c003007e1edc95789b1264235a400193bf18cd03b665d803f00061f7cb9b80c101da03bc2a7851f01ea0932068c0d1182d03d655d89ad250e4e5472a8bdc81df00fc00185350afa635a076d91101c3000c72a8bfa8183191c51f40b19caa35aa055c3d700d102963b98775016100fe060941f04f202ac39e803f091a0294060941f04f202ac39e80030afa32ec05ac8290bfe176a055d911283e310c5579911283e00fc13c8003018232ec070857d0b1e02ac27880b508ea1f6c37a8d71191e385412483a10e2203b2070caaf1976000ca0f80e117e6178c23940ed870a0c3c68040e1955e007a05ac57d1c3502ae37a864b0d1e1c4c2be8f511ae2323c5f989770fba0924136407797160eec69240459ad6349c1dd8c88807f09e401f80453292250440f80c11a3203bc6ae4045986a00fe13c803f283e358402299151b31011613c80771b0a1cccb9b804480ef09e42ef807723ea35e203bd77b000609e42bc8d8c807f000c01f941f00ee02acb9b8e5503f502aea0f8bee80ef507cc6d8076807f178c01f881f096900fe611803f00ef0304001977b038620a4c8b8c7f1bba230c68e403f8bc600f406391f517bd00f62a58a3e803f3954001c01f103e311c0608b91007a178c8fa806b00ee007c4138c3f1052309c01f82dd000617d460640038dee000c16b8ceb0ae63392001c4f10e2a63d400189750f7e4f5c8ed851119d501de01f801f104e30fc01e8829184e01dc342950918590256323834880ef025403b8c30812b178cab3862080ef25e44ba894723b6518cca58bc10c8e303201fc01f007a20a4063403d9836030401f8beb1722007c4148c2717fa030401e80850bd65cdc69c8bd70b822f041e583bb1862079489d834f2b4a013a01fc01f104e30fc01f8715007a207ca5a8829184e1bd427884750b860cec485896731a6559cc7a822d00ee025414e82692b0501de2e1847506761bd438a8b331dbe38443b69942807f007c40f8c46807b007c40f8c47010a007c4138c3f007a01dc01f8dbd01825cdc64e8bf31782394c1dd8c6325c21b2408240778182007c4138c3f1052309c2f9940113624c8403b80b51abe5cdc5274077803e20a46138077104e30fc05a8573015502d600f8829184e17cc00f8827187e50044d688d3172255945e0973717d502ae3428d7528ca0d1203bc01f104e30fc4148c270be6500464589ad11a635b42648bdc807b007c4138c3f0e2a20a461386f509e201dc2f986a301c211d468285c307c220f4486803d08ba4f3419d84a10b3e47dc4b380b30ee603a40b198f51dbe0b54116824504d251ec9008a3080ef007c4138c3f1052309c27886f5103e01dca0083e113621a144b38bf30a72519472c80231ca501de6818c26807f02146c0401fa706030407b80fd007e309c03b80fb178202ac0768c3f0e0a4b1c391877b310203d400483bb18f6322c5c5801f0b0217cc05a40f597e636f464e8c611ca503b606080fb178203f407b80f501da327207dc0fb020504163429958820703dc60d40fb91aa30fc07ac03f184e03dc9c18beb17fa30c42b991ad181a4c7c681407797fa4e0c06080f7007e309c0048c311722007460d8beb04de01da01fc0fd018217a407d803f01ea322a07dc0c101fa17a407d40aba5ae5694200403f81fa17a4b95830531b630fc0e1860f0fba03dc0609383007e2e2c729824918d611d42e388db006644240b981b50352220c05994c325fa2b74588907e807f17a4b9581c331b603dc0609383084600fc64e85c70c7e17bc2c0919b30d602aa01fc42301fa17a4b958305038609246358fc52dde00fa07ec0f700d603049c18d811ada31b46af8d9301fa309c2f481c303f25caa07ec06b1ada364c9c18d5f018231b4381842301ee36042e384750fce01dc0f2800917820f14135827511aa237ca3f8c3f10ce241c337929f02224e9207bc06b0bc665343fd86d70f0216d407b8d6d0c0a262c2f240f78bc61fec3c080f7131632ea07dd38301ea31ea07bc5e3329a1b5c3fd87810b6a030407b8c8b0c0a324a07bc5e301eb31ac00440ef971603b61dd800881d70e441c7804680c70a7c415806281cf1f941b882630069039611a8231068d038623a85c309e2618419d40d58c961c643de912112d1034e18b8d5a814f029c91289b9006903161ec991a817f309462140bb876e3122055c0d70c89029660f80b51869027e416800881335814a3781a281274ab460a408d9b76191465d408b8f6e1c54361926481071c8c05540198446006203cc82b010500063c7800080ef1bec0df407387da0ed2036c49b1e7500be18c802f02420db2034c3f9003a0fea030c1a322ce06b2028ce8100f23982026c0791869010e1798060803b0fd4a2880730086200c1f483ef00ce0da49a383f5003a01a4046805105e60bac96f82bb2b7a484402687fb0d5642640cf808a80a3) (ReplayFast.packedGroup 6 0x2d408381110f6e14320e6cbb117a22d3c5bf4079a8ce521c1e886eb04c609840c08069038a00d420485a300f2105cc598531028101060208f0d19750106c4c872d0082182c0e6815a83eb03bc0f8ce550275072ec6f89b1101d03561e8948702e603544cd929f309217bc05340e5838620acbcd40d5ae4e17243d38ccd28762e2a068c6471002074425387b70f3a03541c2801b02ca32ec0c980690396289c1e58c8101a1006e32386f3061a1f340fd85bf02fe03941e5801b0792172460a40e5861a070c57c98b903e2074c07281f483f71c543ce87b71b8a268c4cd896723b6201c93185ef079607ec27681c3008907ee37987152f4e1cfa06ac1d10f6e129c5ea864718322fec9fa84470a2a30dc2f785230f3a03643e687d903860a4410081fb0406166c9518be9312a1bfc4d180d51341080e60c8bfb0b922f548738cab077e2fa40f88b8e84032fec60c8173032a065c0578cab17d20bc427f84ba83f7070c06b41f38a0e64fa0f8c70f0196120431441efb12a33245f940958fc60e2404a408b8fde1fc43b393e28037006c5ee81f117ea2fdc29a8bfc80371bcc5fb830d0e2a2be40ee81310116006c0f783c903e65004932928f0bde5da40fb8e1883e71e944d889ad264220ec3318661271a583c247953d31ce3392045cd691ada022c16741f1870a2bd42f38071061a04c438a86f303de006c00183c91ad107be64583c9171507ae57c838515ea179c03891df061a514c036836f0f120d020f4c12d171e2fec5d18bd4804b1ee401241e591a226b41de94b325a247b20f1d10320f6412c906915483c3180405341df8f8e5c4a0ead28710760a520e8c003187d03f607e82e8839b15e40019478839717cc2e28a2683930f0c0b2414d8386076a018c031005205349d641c7862a0eca05dc4cf05f238e200fc01f0175027e00f809e80a3007c0284061803e01820dfc01f23c106de00f84be8367007c91441af803e48420d5c01f0565069600f8b7c833f007c24f419d803e4d4a0cdc01f18d1064e00f8b34831f007c4ff418b803e2c1a024c01f009105fe00f8e4a82f7007c8b34179803e426a0bbc01f1a2505c600f84d682df007c9b0416d803e4b9a0b5c01f140d05a600f8a0282cb007c416415f803e33ca0aec01f1989056e00f8c0e82b3007c5d64155803e35da0a9c01f1839051e00f8d82828b007c712413b803e2ffa09ac01f19cd04ce00f8bd8825f007c61d412d803e3102095c01f1a11049600f8e8c8247007c6f1411f803e32fa08bc01f1cc1044600f8bc2821f007c2f6410d803e3362085c01f17d9042600f8c4e820f007c5c94105803e30ca081c01f19f9040600f8d6e81fb007c3d9408f803e023a07bcadf197503d682690e520fa390486740eba23616b456f40cda49a068a05ac01f1891021e3f092b50afe14049ac8a49056e0bfc1ec846901d601a2011c68724d2557401140338fb2476ca0c888c803f00cc00f4085a19a440cb4190e280ef464c8c88497209501ae8c98543215900ce0198829038617a432240338bd201ac05a8085006618bc41498dd0fbe636cbbd8a6d0ef61e04066916d268218a40d680292b7e5fe419c8087010201da066ca6d0f021dec414977b31b617a403580330c5e63743ef81a7035256fc0668101005600a40878339010e01de200853f060100ce41485e92571004e28a8c36800703dc5eb80033162306a001c0f717ae000c62280f50de601dc3f5899b253e00cc6238013184e17cc670927a81ef000c62280f50de601dc3f5899b23b6004c6138033188e27a460680f71a064b2c2888c3901f74a745d540f78066311c3998003188a03d403b8013184e27a4606864717820ef404f4077800631140098c270b9e2ff2019d89b147e004e009803310523112019c01301ea03dca698bd700ee0f2c0198bc1070a2be407d995703ba2e4416a827680672ff478680f7188e03d4a698bd728a6303429082b90fb20ef4b8e83050066508203bcf0d188e1c54379873301ea03dca698bd700362e44009825917fa03ec5e083bd0d920c149ed8ccb181a1ed42f7807681f72ff457c850f03ba30c45708bea81ef2ff460d8f0d188e03ec39980f511ce266c8ed8b2b181a268400981c30de609643ec85230c021f3428a8c390c961ef494789830796029c5eb8305178262e457c80f723bd029ea3a9467290e496c18d86eb04c606040538035088a13aa07dc0fb17220f041df8bc102622f5a07dc73301ea004c78681c30de609646238bfd01ef3a0c2e48c0d0fd6268c30094c112162fac23a8cc1195503d63d38bfc8027004c07a81311781004e7868c4701ea2f04c8b8c450e662ff40e1801318363a0c60686010309004e5eb80f51782645c6228009077e2e440e18bfd0c1e17740098beb0ba6448c0da888711920df41c2919281eb000c62280f517ae0ef400440f5988a00241e09727172103be0018c44802717743f1847f054e5fd45288651002502ae1c280aa81db0e1418687cb07ae6032070c1c307f9031e1428eca81631f343124077a4da05fc2978173062626ec1d34071870e5fd438780cb059a0954244406dac0a0a42035c82930e5011617682c6807f1ccc163401f80d603b4022803f003e342a01fc04501ea000c058804501da01c465d803f018e17cc0018e5501dd0116001803f1976031c72a80ed00e2)))) (q (q (ReplayFast.packedGroup 6 0xbe40e8800f183e310c05a8c01186a1724167400f83a20344082954d0259003600a8001001a0a14133801d07d6005c8a880112266003c81b817d20d5003e142826726ae220c00782d120510046000800d050e0a141f58019005203a44f08ebf002100a61f58001001a0a1400e80191eaa09fc1438f630ade447a00ccd7d002a0004006828504ce005c1f5801d003240dc86e81132c924ba4646401980323e748184019a6ae003e44292f5110621bc05b800f19190056000800d050a099c00e83eb002e4544862902f01d206c444292f5016e592c04890c11afa418a006c3eb002a0f5c000800d20c603e406e802b24fd00361f5801d002a4314006902f002e45448aa40158002477c00b8019044208bc032801507ae003400083eb22ca4104ba49163005241cc9ab8091110a4bd4b6980b90076457a014c3eb002e006411083d7045e45947ca8001047203e4180874d0105006600a83d7003a0fac00b9151000208e400480190602037c9ab8887119200a41bd4019802a0f5c006801d07d6005c8a88019226600dc95e837a806f0fac004802987a205e200cc2ff0002005c1f58d7d00320dec18f96792ed9006646288c910de221c164923f206100561eb800d003a0fac00b9151000200546be90dd0226006496b831f0ef9006611091df21f1005600e83eb206e00dc7b18001002e0f8c8998015003208bc110912721f2074cade83630cf20af415a811d09d1006600e83eb206e00dc8998015223e012c00080170032449c014845308b2446488b840d2d4100a601b968d063e55b200cc01d07d6447c81b9133006e005c1f1868508c24eac92540158096005c1f583e3003a5d24893822f2756118c925400d87ae0004005c0c707d60f8c00e92d7248649fc01590fd273e068409e8cbb09ee36ea000c3eb000200241e88af9035d00061e88267002e0fac004801d0032000486290f502ae0ca4113837b118a231c437889303ce005464640018032002c6be82f904ce005c1f58009003a0584006811b15f2065409f97ef00fe484c0cb8089000206ec442888725ea232401483292cf500a683793f7207d000630791a31b7628fca8b84cb0f9a00042b6400d8032002c6be8267002e0fac0048161001a0ca4113837b118a231c437889303ce0054a9a8c8d212d0036863906f214e038c006401987d6002c6be805f04ce005c00483e3003a2be41b095bf225200640b0802920de429c071803906561b74b46857b0e4900a6194837b118e2194449803c803343d487c90a114720b94a4e400b95f20be417b82eb04ce005c1f5800907b20f2c00e82d500160064b2980dd005a00a405495b7086231dc02d813f035202240a880d72a2e016486290f5206e445c88f91150096089c1928e551eaa492a02cc9e100b20ca4113837b0e4a231c82a894d1f6901668638f9d21bd002eadf8361001605844e3912906f6231c4328893007a429c59390de807b079ca4e80152cb242a2005d0a121ba002c87a4019811e0064194822702222ed45df8b9717621c54125803d218a43740ab81130ef900f6113816106f6231c4648893110e07b4a4e81b51c9222bc1574019a1ea431c837929921bd005e1f183eb002e412c00e91030012058c01e907b01c606c4441888525fa219400c90cd00c60a1489b8139215a065402c406387c60fac00c90cd003a440c0b18017209600f483d80e303622214432888325fa03fc00485b121c6065405090ad151604e418f8179226e0f4cab692b5018d01662d890e280330f8c1f5801720963efc00e91030032465430c8cbb030a190c9cf86b480330f8c1f5801d2206058c00b904b007a41ec07181b1110a2194441889d11f601641e890e3220600241b091570032068485682b5029e06bc14291368033069c04681670232581409b97150a96465c00c918c80b30fac1f1801d2206005c825803d20f6038c0048195033242b40358743065e0f4489b828502f100f615f9652802f005c1f183eb003a440c0b180e91f7e002491f888525ea085c133803d219a0f441b281af0d1a0e24b3e820a807b0fac1f1801d220603a400b860f007a279a00bc3e307d60074881816301d202cc00483cb0376220c442886f25ea085c1338275226e08e400b90cd19760f5c1e88085028601640cd81af032e003c08a8389017207a403b851900b9005e1f583e30012007488180e902c606ec44292f5042e09d489b826701660f440cd8cbb07c60fac7df811902ce0d7400e80b303c606a4066801701ae018c2ac93c883c758147df81970c7e157c037419b856a066cbb681a3035a17748b6405984ce0fac1f1801d0e6601640f14217ac9202dc87180911afa41ea063c239018d05963998164839334340d74081aea6594c1fe83f7277a020491299532ff206b42ee81c919762b7c79781ae842b1ccc0e4420b8c324652104c5071c99081e2238c42816b010405a40f1840a1e740f785cb271a266c94f81c32246183c2848641239217bc30080f1259a28cc9c4937f2d9214b486d96752c0a42ea102c82b188e081460681ef1d062ff2102c82b0a1205340e186010c8108061df84a483df07bc10098e117e615d460141ef840a081c100879d0a2a63840f78bf3182e268c99089eb1829081ec708152840b63845f0984d180608042ba8bf284070efca698bc68403638460d41fb81de) (q (ReplayFast.packedGroup 6 0x4b43d387d7187e3c34621800d177e0ef41829429134215d460594531832148ca2d8012801b30fc09680d10aea302a005c3d103c100261eb82eb066606440ce40078022001c007819700121784006882b0eaa1d641f8800b05f20bcc17e8001003a34340e381af01ee1834a3289d48023003c00096052b7e059c57c82db00860172007c009000e1784006882b0eb20fc400582f30002007400781a32ca612dc06184ab0a6e183417d84830515003e00682910012001c2f0882b19761d1c3ac83f100160bcc17e8001003a5d4c00a8011063609cc033800f05f630ac56f80270cbe0cac68f4015824204a43c28369268e5582008d16d0e0e063402a80ad0c260bec3c24007801a20ac65d8759003a001c28b400f81fa519a003c2f305fe0024383800d0eb2541c06e800b105628fc3a383f10002001c23d95010daa0bec6ac828a800f0024383800d0eb2541c4158a3f0e8e0fc417c82f30002551c12e800703ae09940ec804f01610036004801d001a32ec00785011b75003e000800d00120bcc17e82ff0a0201a40df92b5071a376c20498f72ca661b2006c1cf001200749cf8a3e8017002417c8001003a205c65d882127be20840ef8087035d0026006800100120c6c3f28011001632ec17c82f305fe0074656800f00b21d1c3a780a303520604073844509d1003e0048001001a002c0878605077100360058a3e801300440058cbb001e200417c82f3000200740049753001a05ec51f910f223606943e680d91a1a191c05782fa801b0bcc00497530022002c65d801d0a2e2c2408740098022002c65d800f05f20bcc000801d001a005400492d4802b002c000801d001a32ec008861305f20bfc3a3874f014606a40878adf035e02540e4400d8022002c65d82f905fe0074006810f02e21c8c02c81a90e9e016a006c0110016003c17c82f305fa0bfc000801d0b1e1f8c00a83f10e8e1d543a785cd014601840d48fb90b5616a4272806f1fca072482f80f51a1a0da409f904303ae0224016842f20da00349ff40158022002c65d800f05f20bcc000801d0012084a008c0110a0e0172004d41b034a0022008c75900020074ada800b19760bfc04480bb021e1f8c025803a8017003c17e80011056071414f801700221c74add880105f20bcc17f801d00ae076c00a801f003206ac0fd815500162f1a00cc82b28ce1b6403c83f2802b180400a40178bba015a008c0150c020bf4000882b038a0a7cadd82f905e600741d1815d021a04d40af810903f2040a007d899002e003c179812b19ea336c67480111465005e00b800f05e60be4c4c98b1025631445cc83bf0055005e00b85ef0bfa00e200bc00105e614bc17e82ff003a62d406e803d003247c2007c00f006e005a01ec7cd0ad500de01b8cbb0fc617bc17982ff00020074391803b0eb21d3c0418564807701a410484c4806f00741d44017801e00462f78011002b0bf400e882b008a00dc14f4011803a32ec087803b0eb2145a007c03d00a2005c1f887590e8e1d543a78039003a0be40878001002a32ec17982fd05fe003ca32911b002200644ea40118352028c3f2801080b73d640514039a3e2005c3a787e30e8e000400a8cbb033e0be40c4803909ca001c2d78011235500e60c38189002e0be43ac83f11976000400a82f3003a0b640bb80ea802f005c65d803b00b60004034801505f20074726936d0b5a071c01c4017807614bc3f1800100d20bfc00e86b500be01842628467002d017e17e84c680b7000400a82f900e60044004403b800201a465d82ff003a00ea007c2f9003a003a02cc01d1b75003ea61800e80a3000401e801505f20bf400e882b006e017414f97d30c8a17740ed816d0246051408f8117024a11d438184fb12c900f6000801d007a20ac28498cd00a2015e415801d0c8901464158069102e01ec1c28050807b00f4173404b85fa007426386b500c100f665d82ff0002007441080c500d2182401dc10f1b76141c05d4039870a05da01bc001038900ae004882b147d00a610280ee8033006421f81f30c0a00aa00cc1210e4600a429d86050ac656d465384e920760062015c7230a0e297c81d8ad528ce12c2014c723024214ecada8ca709ce2c2489c805700330c6c25840178ad20d6c2b3401590425ce2007c7570351003663b9033209e35340b192c08017040490d814680030f641f583cb003a002400b8001001a0f5c1e8800b00da58140d7808f05ee0be41428099034606b404481730b7e035c65d800f002a06cc2f88930802b035c2d685e10a3a3932007c111026605640ad8321057217d48d3400b87ae000400782850015003e006814b06ca0f441eb836107d600241ec83cb003a0b5400781af011e0be403a8015005200640e8402993860ef44e440198f6e00645df89bf17622e5c37981ff06862ef434284430d0100661de8bd52a9a2f4200ac111026603bc0ac812d0f6e092c93289ad11a64e4c0b980cc801f0f641f5800907a2003c008831f001a052c1eb80170796007416a8015020e05a40b5813301de05643db871d316e26c4458896724be0ac411080cf2266006409687d31dcd006602e844f1dfd005632380d100ba5f4c00a8b7f17062dec5c38b91171a4f1ca6a89ad07360f7a00ac3bf0e024f545e68bd326462f22008cb95269a02d2007c647000207741ec83cb05aa) (ReplayFast.packedGroup 6 0x1cc43e682cb03fa566433a402fa84e05c2010c0090f7a008c005800d197600842df85cf0ba22f241de830506f200a43f1848500d6012c5cd402980160ef43de864b0f521bcc5118fe70bde6322010c0090046002c0068021259626b441d942927f600a2010c0090f7a192c011800d1976002c2f785f5090a008403791f10b7a1bcc5e5851f1fcd008624287e3001600343d4880102e600841de83050fde266c90283ab048a01c402f4021830617bc65d84850bea1f8c0048023001600344008bcb2b4e0c2c5e39083079600dc025802f088a0204010403797923954001402f8796012c02f829b0f9a00ba004c0130046002c00687a91976200460b8bd30fc60c1401b85f5181212148f891f502e616fc100895f171a2e9c004804a806f002c65d80370b9e2fe201bc023001a002c5e981e5069a004c60b87a9100200dc5c6825300821efc0438c09001247c2020c00b144e018201bc00b001a1ea40118bd319760c140098c17040205cc8f88c390af23022009ccbb001600343d494370882008c00981af03aa26b496585c5006e00f461c800b0f6e65145fc403d80161ea40d787ef13464c8401dd5090d0a4a745c29463180d00de00587a9035e1fbc4d19321006e257c5bd89730d0a518c5d2403780162f2caba80278d0a0732009ccbb001a008c00587a9286e11042e280130fd6266c8ed92cb004e2f5c6068c3912be03ea013c0370d0a32ec00585c508820034011803b000e1ea400987eb1336476c01383cb259626844a982ad06ea0fdc0de81c100860d34032805b008d00de65d800d0046002c2e28441007600c400380410f52004c3f5899b23b6009c1e592cb286e00f402b937b12e600dc03384d11fb1015e0058bd7181a30e44af953d2bf100ee01d800a8083002c2e287a900261fac4cd91db259626844a99437077a2f2caba868517a264c419482ad17ad00ee9f080028027002c2e286b70d761be40098029877a2f42011d7273162003465d800b00462e1c1e894750e020f048f78ba113361c748ed883f1806029c2f7937b1835008e006972719761104a3a800b0f5250dc2e2802900462e7a014c00b0b8a03545ce80238e3a002ca438173286a24bc3db8701172100465d383ff173d00365e08e551769002e00681f50016015a006c1f5016a03bc3db8085001a498c40385ef00ae01040d580110052085494e812f0276070c02292a309da042c0118104805302d40fa801101de1edc042800d100e17bc0e18072802302d407787b7010a003493181ab03ea0f2c40385ef000e00ac016803b0052018c92392b700d10036008813301de0f4402e800d03e101760088133062a26bc4a989b112c2015c3e680ef00ba0f744cf812f307607f41b58375026260bc3d1811080bb004409989b112ce015c0ac9727020e3b9c342946500b900460fa8077002226b40a992870276015cbfb810b0bce63fa03bc011072626b44698057016a191c088830524a2056403b8087020e0924041408784a6018203bc9ad11a602d400880570c8e0444182925102b20e4c4d8896728a632ec03b8083284e54f4085812f00ba3d4203bc3d7010a015c05a86bd049206e4083805d284e559c085401180ae05cc046810b010e04ec291858f002202340858089135a4a1c03b859f003e064a03bc0110b1e023408580b50bde01dc0b7408d81de04ec0b989b12642021402b80b50f6e47c40a988090bde07dc09789eb0209004604480ef02761e844d680b50f6e05ac0b4808d01361b2c1278010811303bc09d87a102e626bc4d680570a9602d43db816b02d21b1c04e808f0216022406c8647061a054cbd6817508ee166c2cb8309106221c40a48e550c02179c17890d9202a104a047c05708ea47c40a9408d936202d43ec808516660412044c13b00ae02d407787b702220c1459b8087aa8e054a042c057016a1c7438c8159253a04ba041c30502f20eaa03cc02b00f1015e0ad813b0aea03ba00fc007006200ac02b400d803e0032004c733001101fe39980d080f703c40064007800e003203cc1ef001901de072800c80eb053400640738e660612038c733013d0086010800c80df12e4006406b98420032034ca910019019e093800c80cb4ecc00640638dbe0032030c6a50019017e348800c80bb1ccc0c7405b841e003202cca550019015ec91800c80ab19fc0064051b1320032027c2d30019012e2c2800c80875e34006403daeb2003201dd343001900e64bf800c806f4b6c00640318e460032016c509001900ae415800c80531d8c006401f800e007a013c5c51019007e41580e0803b1db405240198bce01c200bc02903a100563e68030802717cca1481d5133626b494f8593100d00060e18385000100365fd812d001a173c00993fb185d004e0098c43002a1edc61f40159336476c0098c43001a00540969945316e30645d48017259630dc1ff85731815005e009800d002a183c09687a70bde02fc323852f177e63a41de830502e612940048b8e802b2f540098c43001a183c00a812d0b9e5c9c0988b8f177e1c04a1983c11336476c9658c37133e2ea49bd8c3e802b0f54103401387b20034b6794788023148c29385252ef9003e0e1800188020004034400d997604b400685c90ba630645f49587181615d461f400d997604b40068cd31886534c60c8c3f05260354605400d97aa))) (q (ReplayFast.packedGroup 6 0x300400586f30006005c006851518221eec2908006801b002400185ff0b1e00040028bc5002e002c61e800d22ee268c4b08355086a00dc17340079fce001a004c005183e000c00b800b000a30042e48abf1342254c4d189610a4600045e282e700161bcc3ce80030f9a1454300928b187a192c3dc982f3076427c7f3837503fa1e5c9968bda800b002c37980010006005c3ce860f0f6e1c540048011001a45dc51189a3134225844b38953001e2fcc2c185750bf2300c4a18515182e1a3cc1797d506aa1cec1bb80f308aa0012007d8b1090a002c8bb89a112a6268c4b389610f3a1edc51185ef08420f2c38a86f3001e2f247d98731004a2fe406492ce801f002c3db8421079615d42428003085a4cbc10681410422011a006c00300160ef41e0800f001a1214c58820d0b6d0046000800917722ed4001801728a615d45db400f979a5c9c5c3400d976a002cc5880968013000c00b800100121c5400587b7157e266c8ed926507964abc2f789a312ce1bcc00181c3001a1cfc276803e801b000c0e182d5008a0fdc282850b098900262c787b700161e7400185bf0b9205fc0e18bb529822e0c1e08a232546326a000c003002e000409887b7063e002c148800d001e01fc0088abf1346266c4b091db0aea49945e583cb079a0b6cc348008801f0e140078002801b0e14001800d0022003e015800e802304c45e48af903ba0c34005807f17e22fdc37987b70f3a1f5c32480bd0d260f249578b6b2f4215344d0894f111a0e54473400d82620e14001800b0b92174c03c801b15ea01b400680190aea2f7a006c30d0f6e002c3ce8003001a26b441d88e7002207ac05e8c148023000c005817f04062e02006d26507963432000c0030002514c17340019802000c00b8c1f000200ac005831f0b922afc4d189671416268425e8c3d000615d428a8c10800300040014007b1622f6a001c003000e311c72a8c0080132edc5cf80ed1811000e65d805107b2000cb67857d0af22fc2003c0070182001c65d813100122f5c2be8bc8801332ec005818b0012003460d8ba10f6e024cc5b400d9976002c220800d17562ff438e83cd32810036005879d0f6e4ff42be801d23ca16745ce81cb0df22fda004c007070a32ec0058009001a0efc1488059172215f45c1400d87ae001c1c28cbb10020044009899b23b64b2c2f887cd002a62e4069800c802732ec00594c917e6171422081d5135a022a008c00701da30e472a8bf8801b266c8ed89a312c207f438c87bd0cea4b2c21a85ef08fa0b0c06d807d005d0026003880102ca02aa003c00b001a1ea401180130012008400381b3179a1fbc4af89a317424c84a9e9509170e1a14a318c14800f008400486650046002c00687a9197600c43f7899b23b648140148007006a0c144af83a5175600442ba8fb2800f008c00480210052001c00580272a11001e0068305001632ec0118009004200c40148039000e1ea43f7899b240a476c4d19321090a00ec3df85f5107e101c01986c50796147c041817307b616f201cc00b1da20ffc5e5895f007a2e7a014c00907fe00240058021001a00a44af82b9007254f45cf40399976002c010800d0052257c18287a900621fbc4cd85f5008200cc1298521173900a6005800d0f5232ec0048023007200a45e340398046002c00687a9004232ec01887ef1336476c0049221006b2e6438e883f07fe2f2a018c0210012008c005800d0f5232ec0bc83bd00522f1c01889e92b4e2f2a018c0cb0e1e62b400380391cd20d3c849805480531f8c005938f1336476c24283ff1796652c41f804b0e3a2e62010c023001a002c01083bd005100860058cbb0ba20024011800d004200a4018953d17360e745f54031804600840148cbb0016173c0069427173a0e745fe40299976002c2e78bc8804332ec00585cf00462f2465d800d0016173c5c189d723de21540db40098062064c65d800b001a00243de8021004606bc01885cf006a010c18285bf0f5200a4024817304022e0a024c04f0091010e1828379173900d665d800b0062173c0118bc88063008c01081af00121ef438c800b001a1ea465d87ef1346266c455896123b64b2c947883f0bde00d42428043008e14bc8f8817300a62dfc02b87cd1336476c96585ef1346258438c8031213e000a02bcb99048e015c21a867505424d8c5e8405789d64894270405380161ea4182837904022dea023cbcb0ce62e7a021ccbb0012002c00687a9004600840d787ef1336476c9658035090a1f8c2f78719107e1ef4325873100861394377804717962e141828fe70402147cc7540479976002c0068023001200840d787190f521fbc4cd91db107e4b2c01a80430bde268c4b087bd0a5e00ba021c48500161ea43f7899b23b64b2c2f79205048a096c12f805302e6020c5e5849100161ea43f7899b23b64b2c2f780378f9a564201accbb0012002c00687a9004600840d787ef1336476c965928f079617bc4d1896113421ef438c864b002620043eb8bcd0be20c141bc89831742147c017825b04be00dc3e68435088a19d419f803503fa176201bc7cd0acd00be3e685670e6210d421f867503fa0eba010c0090f7a1c6432580130046002c00687a9197620043eb802103662f341828379080e2e841e582eb04a600bc3f789a31342266c4b0898323b6147c96585ef0be2) (q (ReplayFast.packedGroup 1 0x4003802b00162f7403a807a800f1edc001802b00164fd42f7802d27910006001800500f200040264005800a001c3248c34800f00240008005178a) (ReplayFast.packedGroup 0 0x63c340018005003e000c00b800500f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41216 : (runProg 6 (evenMask 217) (s41216,get4 s41216 0) p41216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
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
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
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
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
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
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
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
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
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
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h44 h64 h78 h79 h91 h94 h96 h103 h106 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s41216 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3211,Z6646,(R u1 Z4 1)⟩,⟨(R Z938 u27 27),(R (R (R Z4112 u15 15) u79 79) u124 124),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u96 (R Z1658 u94 94) 96),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R u103 Z2432 103),(R (R Z5768 u106 106) u114 114),(R u103 Z2432 103),(R u103 Z2432 103)⟩⟩,⟨⟨(R u68 Z168 68),Z3446,(R (R Z7000 u64 64) u94 94),(R u68 Z168 68)⟩,⟨Z1105,Z4374,Z1105,Z1105⟩,⟨(R u117 Z1907 117),(R Z5148 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2663,(R Z5862 u114 114),Z2663,Z2663⟩⟩,⟨⟨(R u68 Z373 68),Z3647,Z7441,(R u68 Z373 68)⟩,⟨Z1231,Z4616,Z1231,Z1231⟩,⟨(R u103 Z2059 103),(R Z5304 u124 124),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2762 53),Z6160,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z631 78),Z3835,(R Z7684 u64 64),(R u78 Z631 78)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z4909 u15 15) u79 79),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u44 Z2256 44),(R Z5563 u124 124),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u121 Z2933 121),(R Z6409 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u96 Z3299 96),(R Z6708 u64 64),(R u65 Z24 65)⟩,⟨(R u4 Z978 4),(R Z4150 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1726,(R (R (R Z5036 u15 15) u79 79) u114 114),Z1726,Z1726⟩,⟨Z2469,(R (R Z5786 u106 106) u124 124),Z2469,Z2469⟩⟩,⟨⟨(R u65 Z206 65),Z3501,(R Z7081 u64 64),(R u65 Z206 65)⟩,⟨Z1134,(R Z4491 u114 114),Z1134,Z1134⟩,⟨Z1948,Z5171,Z1948,Z1948⟩,⟨Z2690,Z5974,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z424 65),Z3713,Z7483,(R u65 Z424 65)⟩,⟨Z1289,(R Z4651 u114 114),Z1289,Z1289⟩,⟨(R u57 Z2086 57),(R Z5374 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2834 117),(R Z6230 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z696 78),Z3876,(R (R Z7753 u64 64) u94 94),(R u78 Z696 78)⟩,⟨Z1461,(R (R Z4929 u15 15) u79 79),Z1461,Z1461⟩,⟨Z2318,(R Z5664 u106 106),Z2318,Z2318⟩,⟨(R u57 Z2949 57),Z6470,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3351,(R Z6817 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1015 68),Z4206,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z1797 103),(R (R Z5052 u15 15) u79 79),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2504,(R Z5814 u124 124),Z2504,Z2504⟩⟩,⟨⟨(R u78 Z262 78),Z3568,(R Z7187 u64 64),(R u78 Z262 78)⟩,⟨Z1165,(R Z4560 u106 106),Z1165,Z1165⟩,⟨Z1975,Z5201,Z1975,Z1975⟩,⟨(R u53 Z2727 53),Z6030,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z493,Z3750,Z7542,Z493⟩,⟨Z1330,(R Z4678 u114 114),Z1330,Z1330⟩,⟨(R u44 Z2147 44),(R Z5404 u114 114),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z2884 u64 64),Z6298,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z4058 u15 15) u79 79),(R Z7796 u64 64),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1518,(R (R (R Z4949 u15 15) u79 79) u124 124),Z1518,Z1518⟩,⟨Z2349,Z5686,Z2349,Z2349⟩,⟨(R u57 Z3013 57),(R Z6533 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3390,Z6915,(R u4 Z150 4)⟩,⟨(R u117 Z1067 117),(R Z4274 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1837 4),Z5086,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2582,Z5837,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z335 4),Z3602,(R Z7342 u64 64),(R u4 Z335 4)⟩,⟨(R Z1203 u32 32),(R Z4576 u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2024 103),(R Z5270 u106 106),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2745 117),Z6094,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3789,(R Z7617 u64 64),(R u4 Z563 4)⟩,⟨(R u91 Z1384 91),Z4708,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2230,Z5531,Z2230,Z2230⟩,⟨Z2909,(R Z6346 u64 64),Z2909,Z2909⟩⟩,⟨⟨Z877,(R (R Z4090 u15 15) u79 79),Z877,Z877⟩,⟨(R u91 Z1597 91),(R (R Z4994 u15 15) u79 79),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u78 Z2383 78),(R Z5706 u124 124),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6566 u64 64) u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3233 u64 64),Z6662,(R u1 Z9 1)⟩,⟨(R Z943 u27 27),(R (R Z4116 u15 15) u79 79),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u1 Z1672 1),(R (R Z5024 u15 15) u79 79),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u103 Z2441 103),(R Z5772 u106 106),(R u103 Z2441 103),(R u103 Z2441 103)⟩⟩,⟨⟨(R u68 Z172 68),Z3472,(R Z7015 u64 64),(R u68 Z172 68)⟩,⟨Z1118,Z4404,Z1118,Z1118⟩,⟨(R u117 Z1914 117),(R Z5153 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2668,(R Z5866 u124 124),Z2668,Z2668⟩⟩,⟨⟨Z387,Z3674,(R Z7449 u94 94),Z387⟩,⟨(R u57 Z1253 57),(R Z4626 u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u103 Z2064 103),Z5312,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2783 117),Z6173,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z635 78),Z3841,(R (R Z7696 u64 64) u94 94),(R u78 Z635 78)⟩,⟨(R u91 Z1423 91),(R (R Z4914 u15 15) u79 79),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2266 44),(R Z5569 u124 124),(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨(R u121 Z2937 121),Z6426,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z3306 96),(R Z6730 u64 64),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),Z4171,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1736,(R (R Z5040 u15 15) u79 79),Z1736,Z1736⟩,⟨Z2483,(R Z5793 u124 124),Z2483,Z2483⟩⟩,⟨⟨(R u65 Z213 65),Z3530,(R Z7106 u64 64),(R u65 Z213 65)⟩,⟨Z1146,Z4498,Z1146,Z1146⟩,⟨Z1954,Z5177,Z1954,Z1954⟩,⟨Z2699,(R Z5989 u94 94),Z2699,Z2699⟩⟩,⟨⟨(R u65 Z431 65),Z3729,(R Z7500 u64 64),(R u65 Z431 65)⟩,⟨Z1299,Z4656,Z1299,Z1299⟩,⟨(R u57 Z2095 57),(R (R Z5379 u106 106) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6246,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z3880,(R (R Z7758 u64 64) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1471,(R (R Z4933 u15 15) u79 79),Z1471,Z1471⟩,⟨Z2322,(R Z5668 u106 106),Z2322,Z2322⟩,⟨(R u57 Z2953 57),(R Z6490 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3357,(R Z6829 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4230 u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1805,(R (R Z5056 u15 15) u79 79),Z1805,Z1805⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5820 u124 124),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u78 Z269 78),Z3583,(R Z7226 u64 64),(R u78 Z269 78)⟩,⟨Z1176,(R Z4564 u106 106),Z1176,Z1176⟩,⟨(R u103 Z2007 103),(R Z5225 u106 106),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2732 53),Z6042,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z3758,(R Z7565 u64 64),(R (R Z519 u15 15) u27 27)⟩,⟨(R Z1337 u94 94),(R (R Z4683 u114 114) u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2161,(R Z5409 u124 124),Z2161,Z2161⟩,⟨Z2895,(R Z6310 u94 94),Z2895,Z2895⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4067 u15 15) u79 79),(R Z7839 u64 64),(R u1 Z814 1)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R (R Z4969 u15 15) u79 79) u106 106),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2354,Z5691,Z2354,Z2354⟩,⟨(R u121 Z3039 121),(R Z6542 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3417,Z6944,(R u4 Z155 4)⟩,⟨Z1079,Z4286,Z1079,Z1079⟩,⟨(R u68 Z1854 68),Z5108,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2620,Z5843,Z2620,Z2620⟩⟩,⟨⟨(R u4 Z345 4),Z3620,(R (R Z7361 u64 64) u94 94),(R u4 Z345 4)⟩,⟨(R Z1208 u32 32),(R Z4584 u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u103 Z2028 103),(R Z5276 u106 106),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2750 117),Z6110,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3800,(R Z7642 u64 64),(R u68 Z577 68)⟩,⟨(R u91 Z1388 91),(R Z4724 u124 124),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2237 u108 108),(R (R Z5545 u106 106) u114 114),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u57 Z2917 57),Z6358,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z887,(R (R Z4094 u15 15) u79 79),Z887,Z887⟩,⟨(R u96 Z1640 96),(R (R Z4998 u15 15) u79 79),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u78 Z2390 78),(R Z5756 u106 106),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3175,Z6580,Z3175,Z3175⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3247,(R Z6672 u64 64),(R u1 Z13 1)⟩,⟨(R u91 Z954 91),(R (R Z4120 u15 15) u79 79),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u65 Z1694 65),(R (R Z5028 u15 15) u79 79),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u44 Z2455 44),(R (R (R Z5776 u106 106) u114 114) u124 124),(R u44 Z2455 44),(R u44 Z2455 44)⟩⟩,⟨⟨(R u1 Z176 1),Z3488,(R Z7033 u64 64),(R u1 Z176 1)⟩,⟨Z1125,Z4415,Z1125,Z1125⟩,⟨Z1931,(R Z5159 u114 114),Z1931,Z1931⟩,⟨Z2673,(R Z5872 u124 124),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z396 1),Z3690,Z7457,(R u1 Z396 1)⟩,⟨(R u121 Z1270 121),Z4634,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2068,(R Z5337 u124 124),Z2068,Z2068⟩,⟨Z2806,(R Z6193 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z680 78),Z3860,(R Z7722 u64 64),(R u78 Z680 78)⟩,⟨(R u96 Z1432 96),(R (R (R Z4918 u15 15) u79 79) u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2296,(R Z5573 u114 114),Z2296,Z2296⟩,⟨(R u121 Z2941 121),(R Z6445 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3319,(R Z6778 u64 64),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),(R Z4179 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R (R (R Z5044 u15 15) u79 79) u114 114) u124 124),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2490,(R Z5803 u114 114),Z2490,Z2490⟩⟩,⟨⟨Z225,Z3540,(R Z7133 u94 94),Z225⟩,⟨Z1153,Z4508,Z1153,Z1153⟩,⟨Z1964,(R Z5182 u114 114),Z1964,Z1964⟩,⟨(R (R Z2716 u114 114) u124 124),Z6002,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨Z456,Z3735,(R Z7511 u64 64),Z456⟩,⟨Z1310,(R Z4662 u124 124),Z1310,Z1310⟩,⟨(R u121 Z2123 121),Z5390,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6270,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z3884,(R (R Z7767 u64 64) u94 94),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1495 u94 94),(R (R Z4938 u15 15) u79 79),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2334,(R Z5677 u124 124),Z2334,Z2334⟩,⟨(R u121 Z2979 121),Z6502,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3375,(R (R Z6847 u64 64) u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4244 u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1822 4),Z5072,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5824 u114 114),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3589,(R (R Z7256 u64 64) u94 94),(R (R Z303 u15 15) u39 39)⟩,⟨Z1180,(R (R Z4568 u106 106) u114 114),Z1180,Z1180⟩,⟨(R u103 Z2012 103),Z5234,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2737 117),Z6058,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z546,Z3776,Z7576,Z546⟩,⟨(R u91 Z1369 91),Z4694,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u44 Z2194 44),Z5414,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z2901,Z6322,Z2901,Z2901⟩⟩,⟨⟨Z833,(R (R Z4076 u15 15) u79 79),(R Z7852 u64 64),Z833⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R (R Z4973 u15 15) u79 79) u114 114),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2362,(R (R Z5695 u114 114) u124 124),Z2362,Z2362⟩,⟨Z3061,(R Z6553 u94 94),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3424,Z6967,(R u68 Z160 68)⟩,⟨Z1088,(R Z4291 u114 114),Z1088,Z1088⟩,⟨(R Z1865 u108 108),(R Z5128 u106 106),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2634,(R (R Z5854 u114 114) u124 124),Z2634,Z2634⟩⟩,⟨⟨(R u4 Z352 4),Z3633,Z7400,(R u4 Z352 4)⟩,⟨(R u96 Z1216 96),(R Z4588 u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2044,(R Z5289 u124 124),Z2044,Z2044⟩,⟨(R u53 Z2754 53),Z6126,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3808,Z7656,(R u68 Z589 68)⟩,⟨(R u91 Z1392 91),(R Z4728 u124 124),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2241,(R Z5550 u106 106),Z2241,Z2241⟩,⟨(R u57 Z2922 57),Z6374,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z901,(R (R (R Z4100 u15 15) u79 79) u114 114),Z901,Z901⟩,⟨(R u96 Z1650 96),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2402,(R Z5760 u106 106),Z2402,Z2402⟩,⟨(R Z3182 u64 64),Z6606,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3263,(R Z6698 u64 64),(R u1 Z17 1)⟩,⟨Z966,Z4128,Z966,Z966⟩,⟨Z1712,(R (R Z5032 u15 15) u79 79),Z1712,Z1712⟩,⟨(R u44 Z2461 44),(R (R Z5780 u106 106) u124 124),(R u44 Z2461 44),(R u44 Z2461 44)⟩⟩,⟨⟨(R u1 Z188 1),Z3495,Z7068,(R u1 Z188 1)⟩,⟨Z1129,(R Z4476 u106 106),Z1129,Z1129⟩,⟨Z1942,(R Z5166 u114 114),Z1942,Z1942⟩,⟨Z2680,Z5958,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z415 65),Z3696,(R Z7473 u64 64),(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4644,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2073,(R Z5357 u114 114),Z2073,Z2073⟩,⟨(R u53 Z2817 53),Z6210,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z687 78),Z3868,(R (R Z7740 u64 64) u94 94),(R u78 Z687 78)⟩,⟨Z1452,(R (R Z4923 u15 15) u79 79),Z1452,Z1452⟩,⟨Z2308,Z5583,Z2308,Z2308⟩,⟨(R u121 Z2945 121),(R Z6453 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3327,Z6798,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),Z4186,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1788 u39 39),(R (R (R Z5048 u15 15) u79 79) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2500,Z5807,Z2500,Z2500⟩⟩,⟨⟨(R Z250 u14 14),Z3548,Z7160,(R Z250 u14 14)⟩,⟨Z1160,Z4512,Z1160,Z1160⟩,⟨Z1971,Z5189,Z1971,Z1971⟩,⟨(R u53 Z2722 53),Z6020,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3741,(R Z7523 u94 94),(R Z466 u14 14)⟩,⟨Z1317,Z4671,Z1317,Z1317⟩,⟨(R Z2131 u106 106),Z5399,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2878,Z6286,Z2878,Z2878⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4052 u15 15) u79 79),Z7783,(R (R Z783 u15 15) u32 32)⟩,⟨Z1499,(R (R Z4944 u15 15) u79 79),Z1499,Z1499⟩,⟨Z2345,Z5682,Z2345,Z2345⟩,⟨(R u57 Z3001 57),Z6524,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3382,(R Z6882 u64 64),(R u4 Z143 4)⟩,⟨(R u117 Z1059 117),Z4251,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1831 4),Z5081,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2574,(R Z5829 u124 124),Z2574,Z2574⟩⟩,⟨⟨(R u103 Z317 103),Z3595,Z7287,(R u103 Z317 103)⟩,⟨Z1189,(R Z4572 u106 106),Z1189,Z1189⟩,⟨(R u103 Z2018 103),Z5256,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2741 117),Z6074,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u44 (R u4 Z555 4) 44),Z3783,(R (R Z7596 u64 64) u94 94),(R u44 (R u4 Z555 4) 44)⟩,⟨(R u91 Z1375 91),Z4702,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2200,Z5524,Z2200,Z2200⟩,⟨Z2905,Z6336,Z2905,Z2905⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R (R Z4977 u15 15) u79 79),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2376,Z5701,Z2376,Z2376⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6560 u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3430,Z6985,(R u68 Z164 68)⟩,⟨Z1099,Z4298,Z1099,Z1099⟩,⟨(R u53 Z1891 53),Z5134,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2649,(R Z5858 u114 114),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z366 68),Z3641,(R Z7422 u64 64),(R u68 Z366 68)⟩,⟨(R u96 Z1223 96),Z4602,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2055 u39 39),Z5294,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2758 53),Z6142,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3828,(R Z7666 u64 64),(R (R Z620 u14 14) u15 15)⟩,⟨Z1410,Z4732,Z1410,Z1410⟩,⟨(R u44 Z2248 44),Z5558,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u57 Z2929 57),Z6394,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z915 u114 114),(R (R Z4104 u15 15) u79 79),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u96 (R Z1654 u94 94) 96),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z5764 u106 106),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨(R Z3206 u94 94),(R Z6626 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3230,(R Z6650 u64 64),(R u1 Z5 1)⟩,⟨Z940,(R (R Z4113 u15 15) u79 79),Z940,Z940⟩,⟨Z1659,(R (R Z5021 u15 15) u79 79),Z1659,Z1659⟩,⟨(R u103 Z2435 103),(R Z5769 u106 106),(R u103 Z2435 103),(R u103 Z2435 103)⟩⟩,⟨⟨(R u68 Z169 68),Z3469,Z7005,(R u68 Z169 68)⟩,⟨Z1108,(R Z4382 u106 106),Z1108,Z1108⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5149 u106 106),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2665,(R Z5863 u124 124),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z377 68),Z3649,(R Z7443 u64 64),(R u68 Z377 68)⟩,⟨Z1235,Z4619,Z1235,Z1235⟩,⟨(R u103 Z2060 103),(R Z5307 u124 124),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u53 Z2763 53),Z6162,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z632 78),Z3837,(R Z7686 u64 64),(R u78 Z632 78)⟩,⟨(R Z1420 u32 32),(R (R (R Z4911 u15 15) u79 79) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u44 Z2258 44),Z5564,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u121 Z2934 121),(R Z6410 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z3300 96),(R Z6710 u64 64),(R u65 Z25 65)⟩,⟨(R u4 Z980 4),Z4158,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1729,(R (R Z5037 u15 15) u79 79),Z1729,Z1729⟩,⟨(R u44 Z2472 44),(R (R Z5787 u106 106) u124 124),(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨(R u65 Z207 65),Z3505,(R Z7085 u94 94),(R u65 Z207 65)⟩,⟨Z1135,(R Z4492 u114 114),Z1135,Z1135⟩,⟨Z1949,Z5174,Z1949,Z1949⟩,⟨Z2691,Z5978,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z427 65),Z3725,(R Z7485 u64 64),(R u65 Z427 65)⟩,⟨Z1290,(R Z4652 u114 114),Z1290,Z1290⟩,⟨(R u57 Z2089 57),(R Z5375 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6234,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z3877,(R Z7755 u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1464,(R (R Z4930 u15 15) u79 79),Z1464,Z1464⟩,⟨Z2319,(R Z5665 u106 106),Z2319,Z2319⟩,⟨(R u57 Z2950 57),Z6478,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3352,Z6826,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4214 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1799,(R (R Z5053 u15 15) u79 79),Z1799,Z1799⟩,⟨(R Z2505 u108 108),Z5816,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u78 Z263 78),Z3570,Z7200,(R u78 Z263 78)⟩,⟨Z1167,(R Z4561 u106 106),Z1167,Z1167⟩,⟨Z1976,(R Z5205 u124 124),Z1976,Z1976⟩,⟨(R u53 Z2728 53),Z6034,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3754,Z7544,(R (R Z514 u15 15) u27 27)⟩,⟨Z1334,(R Z4679 u114 114),Z1334,Z1334⟩,⟨(R u44 Z2149 44),(R (R Z5405 u114 114) u124 124),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z2885 u64 64),Z6302,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z4059 u15 15) u79 79),Z7806,(R u96 (R u78 Z800 78) 96)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z4950 u15 15) u79 79),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2350,Z5688,Z2350,Z2350⟩,⟨(R u121 Z3036 121),(R Z6537 u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3412,(R Z6916 u64 64),(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),(R Z4275 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u44 (R u4 Z1838 4) 44),Z5087,(R u44 (R u4 Z1838 4) 44),(R u44 (R u4 Z1838 4) 44)⟩,⟨Z2585,(R Z5838 u114 114),Z2585,Z2585⟩⟩,⟨⟨(R u4 Z339 4),Z3603,(R Z7352 u64 64),(R u4 Z339 4)⟩,⟨Z1205,(R (R Z4578 u106 106) u124 124),Z1205,Z1205⟩,⟨(R u103 Z2025 103),(R Z5273 u106 106),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2747 117),(R Z6098 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u44 (R u4 Z564 4) 44),Z3793,(R Z7622 u64 64),(R u44 (R u4 Z564 4) 44)⟩,⟨(R u91 Z1385 91),Z4716,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2233,(R Z5542 u106 106),Z2233,Z2233⟩,⟨Z2910,(R Z6348 u64 64),Z2910,Z2910⟩⟩,⟨⟨Z879,(R (R Z4091 u15 15) u79 79),Z879,Z879⟩,⟨(R u96 Z1637 96),(R (R Z4995 u15 15) u79 79),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u78 Z2384 78),Z5707,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z6568 u64 64) u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3234 u64 64),Z6664,(R u1 Z10 1)⟩,⟨Z947,(R (R Z4117 u15 15) u79 79),Z947,Z947⟩,⟨Z1680,(R (R Z5025 u15 15) u79 79),Z1680,Z1680⟩,⟨(R u103 Z2444 103),(R Z5773 u106 106),(R u103 Z2444 103),(R u103 Z2444 103)⟩⟩,⟨⟨(R u68 Z173 68),Z3475,Z7020,(R u68 Z173 68)⟩,⟨Z1121,Z4406,Z1121,Z1121⟩,⟨(R u117 Z1917 117),(R (R Z5154 u106 106) u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2669,(R Z5867 u124 124),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z389 1),Z3675,(R Z7450 u94 94),(R u1 Z389 1)⟩,⟨(R u57 Z1254 57),(R Z4628 u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u103 Z2065 103),(R Z5330 u106 106),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 Z2787 117),Z6174,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z645,Z3854,(R Z7704 u64 64),Z645⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R (R Z4915 u15 15) u79 79) u114 114),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u44 Z2267 44),Z5570,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨(R u121 Z2938 121),Z6434,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 Z3310 96),(R Z6738 u94 94),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),Z4174,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1738,(R (R Z5041 u15 15) u79 79),Z1738,Z1738⟩,⟨Z2484,Z5795,Z2484,Z2484⟩⟩,⟨⟨(R u65 Z214 65),Z3531,(R Z7117 u64 64),(R u65 Z214 65)⟩,⟨Z1147,(R Z4502 u124 124),Z1147,Z1147⟩,⟨Z1959,(R Z5178 u114 114),Z1959,Z1959⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z5990 u94 94),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩⟩,⟨⟨Z436,Z3730,Z7501,Z436⟩,⟨Z1300,Z4657,Z1300,Z1300⟩,⟨(R u57 Z2100 57),(R Z5380 u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2845 117),(R Z6253 u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z3881,(R Z7763 u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1472,(R (R (R Z4934 u15 15) u79 79) u124 124),Z1472,Z1472⟩,⟨Z2323,(R (R Z5669 u106 106) u124 124),Z2323,Z2323⟩,⟨(R u57 Z2954 57),(R Z6492 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3359,(R Z6838 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),Z4238,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z1808 103),Z5066,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5821,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u78 Z274 78),Z3585,(R Z7237 u64 64),(R u78 Z274 78)⟩,⟨Z1177,(R (R Z4565 u106 106) u114 114),Z1177,Z1177⟩,⟨(R u103 Z2008 103),Z5226,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2734 53),Z6046,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u91 Z529 91),Z3759,(R Z7566 u64 64),(R u91 Z529 91)⟩,⟨Z1338,(R (R Z4684 u114 114) u124 124),Z1338,Z1338⟩,⟨Z2189,Z5410,Z2189,Z2189⟩,⟨Z2897,Z6314,Z2897,Z2897⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4068 u15 15) u79 79),(R Z7841 u64 64),(R u1 Z817 1)⟩,⟨Z1553,(R (R Z4970 u15 15) u79 79),Z1553,Z1553⟩,⟨Z2356,Z5692,Z2356,Z2356⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6545 u94 94),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3418,(R Z6945 u64 64),(R u4 Z156 4)⟩,⟨Z1081,Z4287,Z1081,Z1081⟩,⟨(R u68 Z1857 68),(R Z5109 u114 114),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2621,Z5846,Z2621,Z2621⟩⟩,⟨⟨(R u4 Z346 4),Z3621,(R Z7369 u64 64),(R u4 Z346 4)⟩,⟨(R u96 Z1210 96),(R Z4585 u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u103 Z2029 103),(R Z5282 u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2751 117),Z6114,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3801,(R Z7648 u94 94),(R u68 Z580 68)⟩,⟨(R u91 Z1389 91),(R Z4725 u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2238 u108 108),(R Z5547 u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u57 Z2918 57),(R Z6361 u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z888,(R (R Z4095 u15 15) u79 79),Z888,Z888⟩,⟨(R u96 Z1641 96),(R (R (R Z4999 u15 15) u79 79) u124 124),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u78 Z2394 78),(R Z5757 u106 106),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R Z3179 u64 64),Z6594,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3258,Z6690,(R u1 Z14 1)⟩,⟨Z956,Z4122,Z956,Z956⟩,⟨(R u65 Z1700 65),(R (R Z5029 u15 15) u79 79),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2456,(R (R Z5777 u106 106) u114 114),Z2456,Z2456⟩⟩,⟨⟨(R u1 Z180 1),Z3489,(R Z7035 u64 64),(R u1 Z180 1)⟩,⟨(R Z1126 u94 94),Z4418,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1935,(R Z5162 u124 124),Z1935,Z1935⟩,⟨Z2677,(R Z5914 u94 94),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z398 1),Z3691,(R Z7460 u64 64),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),Z4636,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2070,Z5339,Z2070,Z2070⟩,⟨(R u53 Z2807 53),(R Z6194 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z682 78),Z3861,(R Z7729 u64 64),(R u78 Z682 78)⟩,⟨Z1447,(R (R Z4919 u15 15) u79 79),Z1447,Z1447⟩,⟨Z2297,(R (R Z5574 u114 114) u124 124),Z2297,Z2297⟩,⟨(R u121 Z2942 121),(R Z6446 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3321,(R Z6783 u94 94),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),Z4182,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R (R Z5045 u15 15) u79 79) u114 114),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2494,(R (R Z5804 u114 114) u124 124),Z2494,Z2494⟩⟩,⟨⟨Z228,Z3545,(R Z7135 u94 94),Z228⟩,⟨Z1155,Z4509,Z1155,Z1155⟩,⟨Z1965,Z5183,Z1965,Z1965⟩,⟨(R Z2717 u124 124),Z6006,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R Z461 u14 14),Z3737,(R Z7512 u94 94),(R Z461 u14 14)⟩,⟨Z1311,(R Z4664 u124 124),Z1311,Z1311⟩,⟨(R u121 Z2125 121),(R Z5394 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2859,Z6272,Z2859,Z2859⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z3885,(R (R Z7768 u64 64) u94 94),(R (R Z780 u14 14) u15 15)⟩,⟨(R Z1496 u94 94),(R (R Z4940 u15 15) u79 79),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2336,Z5679,Z2336,Z2336⟩,⟨(R (R (R Z2998 u106 106) u114 114) u124 124),Z6506,(R (R (R Z2998 u106 106) u114 114) u124 124),(R (R (R Z2998 u106 106) u114 114) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3376,(R Z6855 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1053 117),Z4246,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1825 4),Z5076,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5825 u114 114) u124 124),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z304 u39 39),Z3591,(R Z7264 u64 64),(R Z304 u39 39)⟩,⟨Z1181,(R Z4569 u106 106),Z1181,Z1181⟩,⟨(R u103 Z2013 103),(R Z5248 u106 106),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2738 117),(R Z6061 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3778,(R Z7577 u64 64),(R u4 Z548 4)⟩,⟨(R u91 Z1370 91),Z4696,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u44 Z2195 44),(R Z5416 u124 124),(R u44 Z2195 44),(R u44 Z2195 44)⟩,⟨Z2902,Z6326,Z2902,Z2902⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4081 u15 15) u79 79) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1581 96),(R (R Z4974 u15 15) u79 79),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2365,(R Z5697 u114 114),Z2365,Z2365⟩,⟨(R u44 Z3072 44),(R Z6554 u94 94),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3425,(R Z6970 u64 64),(R u68 Z161 68)⟩,⟨Z1090,Z4294,Z1090,Z1090⟩,⟨Z1871,Z5130,Z1871,Z1871⟩,⟨Z2635,(R Z5855 u114 114),Z2635,Z2635⟩⟩,⟨⟨(R u4 Z353 4),Z3635,(R Z7401 u94 94),(R u4 Z353 4)⟩,⟨(R u96 Z1217 96),Z4592,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2046,Z5290,Z2046,Z2046⟩,⟨(R u53 Z2755 53),(R Z6129 u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z599,Z3823,(R Z7659 u64 64),Z599⟩,⟨(R u91 Z1393 91),Z4729,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2243 44),Z5552,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u57 Z2926 57),Z6378,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z911,(R (R Z4101 u15 15) u79 79),Z911,Z911⟩,⟨(R u96 Z1651 96),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2404,(R Z5761 u106 106),Z2404,Z2404⟩,⟨Z3183,Z6614,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3292,(R Z6700 u64 64),(R u1 Z18 1)⟩,⟨Z970,Z4134,Z970,Z970⟩,⟨Z1718,(R (R (R Z5033 u15 15) u79 79) u124 124),Z1718,Z1718⟩,⟨Z2463,(R Z5782 u106 106),Z2463,Z2463⟩⟩,⟨⟨(R u1 Z192 1),Z3496,Z7071,(R u1 Z192 1)⟩,⟨Z1130,Z4480,Z1130,Z1130⟩,⟨Z1943,Z5168,Z1943,Z1943⟩,⟨Z2681,Z5962,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z418 65),Z3707,Z7475,(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),Z4646,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2076,(R Z5360 u124 124),Z2076,Z2076⟩,⟨(R u53 Z2819 53),Z6218,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z689 78),Z3873,(R Z7744 u94 94),(R u78 Z689 78)⟩,⟨Z1453,(R (R Z4925 u15 15) u79 79),Z1453,Z1453⟩,⟨Z2310,(R Z5585 u124 124),Z2310,Z2310⟩,⟨Z2946,(R Z6454 u94 94),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3331,Z6800,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),Z4187,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1789,(R (R Z5049 u15 15) u79 79),Z1789,Z1789⟩,⟨(R Z2501 u108 108),(R Z5808 u124 124),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨Z251,Z3550,(R Z7169 u64 64),Z251⟩,⟨Z1161,(R Z4554 u106 106),Z1161,Z1161⟩,⟨Z1972,(R Z5190 u124 124),Z1972,Z1972⟩,⟨(R u53 Z2724 53),Z6022,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3743,(R Z7527 u94 94),(R u78 Z472 78)⟩,⟨Z1322,(R Z4674 u114 114),Z1322,Z1322⟩,⟨(R u44 Z2138 44),Z5401,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2880 u64 64),(R Z6290 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4054 u15 15) u79 79),(R Z7786 u64 64),(R (R Z784 u14 14) u32 32)⟩,⟨Z1505,(R (R Z4945 u15 15) u79 79),Z1505,Z1505⟩,⟨Z2346,Z5683,Z2346,Z2346⟩,⟨(R u57 Z3002 57),Z6526,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3384,(R Z6883 u64 64),(R u4 Z144 4)⟩,⟨(R u117 Z1062 117),Z4252,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u44 (R u4 Z1833 4) 44),(R Z5082 u114 114),(R u44 (R u4 Z1833 4) 44),(R u44 (R u4 Z1833 4) 44)⟩,⟨Z2576,Z5831,Z2576,Z2576⟩⟩,⟨⟨(R u103 Z323 103),Z3596,(R Z7289 u64 64),(R u103 Z323 103)⟩,⟨Z1192,(R Z4573 u106 106),Z1192,Z1192⟩,⟨(R u103 Z2021 103),Z5257,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2742 117),Z6078,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3784,Z7601,(R u4 Z557 4)⟩,⟨(R u91 Z1377 91),Z4704,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2206,Z5525,Z2206,Z2206⟩,⟨Z2906,Z6338,Z2906,Z2906⟩⟩,⟨⟨Z859,(R (R Z4086 u15 15) u79 79),Z859,Z859⟩,⟨(R u96 Z1588 96),(R (R Z4978 u15 15) u79 79),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2377,(R Z5702 u124 124),Z2377,Z2377⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6561 u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3441,(R Z6991 u64 64),(R u68 Z165 68)⟩,⟨Z1100,(R Z4302 u124 124),Z1100,Z1100⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5135 u124 124),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2660,(R Z5859 u114 114),Z2660,Z2660⟩⟩,⟨⟨(R u68 Z367 68),Z3642,(R Z7433 u64 64),(R u68 Z367 68)⟩,⟨Z1224,Z4604,Z1224,Z1224⟩,⟨Z2056,(R (R Z5300 u114 114) u124 124),Z2056,Z2056⟩,⟨(R u53 Z2759 53),Z6146,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3829,Z7671,(R (R Z621 u14 14) u15 15)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z4904 u15 15) u79 79),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u44 Z2253 44),Z5559,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u121 Z2930 121),(R Z6398 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z916 u114 114),(R (R Z4106 u15 15) u79 79),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R (R Z2426 u15 15) u39 39),(R (R Z5765 u106 106) u124 124),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨(R Z3207 u94 94),Z6630,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3231,Z6658,(R u1 Z7 1)⟩,⟨(R Z941 u27 27),(R (R Z4114 u15 15) u79 79),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u1 Z1663 1),(R (R Z5022 u15 15) u79 79),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u103 Z2438 103),(R Z5770 u106 106),(R u103 Z2438 103),(R u103 Z2438 103)⟩⟩,⟨⟨(R u68 Z170 68),Z3470,(R Z7008 u64 64),(R u68 Z170 68)⟩,⟨Z1114,Z4390,Z1114,Z1114⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5150 u106 106),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2666,Z5864,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z378 68),Z3651,(R Z7445 u94 94),(R u68 Z378 68)⟩,⟨(R u57 Z1242 57),Z4620,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u103 Z2061 103),(R Z5310 u124 124),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2781 117),(R Z6166 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z633 78),Z3839,(R Z7687 u64 64),(R u78 Z633 78)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z4912 u15 15) u79 79),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u44 Z2261 44),Z5565,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u121 Z2935 121),Z6418,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3304,Z6716,(R u65 Z26 65)⟩,⟨(R u4 Z982 4),(R Z4166 u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1734,(R (R Z5038 u15 15) u79 79),Z1734,Z1734⟩,⟨(R Z2478 u64 64),(R Z5788 u106 106),(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u65 Z208 65),Z3506,Z7093,(R u65 Z208 65)⟩,⟨Z1137,Z4494,Z1137,Z1137⟩,⟨Z1950,(R Z5175 u124 124),Z1950,Z1950⟩,⟨Z2692,Z5982,Z2692,Z2692⟩⟩,⟨⟨(R u65 Z428 65),Z3726,(R Z7487 u64 64),(R u65 Z428 65)⟩,⟨Z1291,Z4654,Z1291,Z1291⟩,⟨(R u57 Z2091 57),(R (R Z5376 u106 106) u114 114),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2836 117),Z6238,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z700 78),Z3878,(R Z7756 u94 94),(R u78 Z700 78)⟩,⟨Z1469,(R (R (R Z4931 u15 15) u79 79) u114 114),Z1469,Z1469⟩,⟨Z2320,(R (R Z5666 u106 106) u114 114),Z2320,Z2320⟩,⟨(R u57 Z2951 57),Z6482,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3353,Z6827,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,Z4220,Z1023,Z1023⟩,⟨(R u103 Z1802 103),(R (R (R Z5054 u15 15) u79 79) u124 124),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2506 u108 108),(R Z5817 u114 114),(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨Z264,Z3581,(R Z7201 u64 64),Z264⟩,⟨Z1169,(R Z4562 u106 106),Z1169,Z1169⟩,⟨(R u103 Z2004 103),Z5206,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2729 53),Z6038,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3756,(R Z7545 u64 64),(R Z515 u15 15)⟩,⟨(R Z1335 u94 94),(R Z4680 u114 114),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u44 Z2151 44),(R Z5407 u114 114),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2892,Z6306,Z2892,Z2892⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4060 u15 15) u79 79),(R Z7822 u64 64),(R u96 Z803 96)⟩,⟨(R (R Z1523 u14 14) u32 32),(R (R Z4951 u15 15) u79 79),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2351,Z5689,Z2351,Z2351⟩,⟨(R u121 Z3037 121),(R Z6538 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3413,(R Z6931 u64 64),(R u4 Z153 4)⟩,⟨Z1070,(R Z4276 u106 106),Z1070,Z1070⟩,⟨(R u68 Z1848 68),Z5103,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2613,(R Z5839 u114 114),Z2613,Z2613⟩⟩,⟨⟨(R u4 Z340 4),Z3611,(R Z7353 u94 94),(R u4 Z340 4)⟩,⟨(R Z1206 u32 32),(R (R Z4579 u106 106) u124 124),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u103 Z2026 103),(R (R Z5274 u106 106) u124 124),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2748 117),(R Z6100 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u44 (R u4 Z566 4) 44),Z3797,(R Z7632 u64 64),(R u44 (R u4 Z566 4) 44)⟩,⟨(R u91 Z1386 91),Z4718,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2235,(R Z5543 u106 106),Z2235,Z2235⟩,⟨Z2911,Z6350,Z2911,Z2911⟩⟩,⟨⟨Z882,(R (R Z4092 u15 15) u79 79),Z882,Z882⟩,⟨(R u96 Z1638 96),(R (R (R Z4996 u15 15) u79 79) u114 114),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2388,(R Z5753 u106 106),Z2388,Z2388⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6570,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3235 u64 64),Z6666,(R u1 Z11 1)⟩,⟨(R u91 Z948 91),(R (R Z4118 u15 15) u79 79),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u65 Z1689 65),(R (R (R Z5026 u15 15) u79 79) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2450 u79 79),(R (R Z5774 u106 106) u114 114),(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R u68 Z174 68),Z3477,(R Z7021 u64 64),(R u68 Z174 68)⟩,⟨(R Z1123 u94 94),(R Z4410 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1924,(R Z5155 u106 106),Z1924,Z1924⟩,⟨Z2670,Z5868,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z392 1),Z3677,(R (R Z7452 u64 64) u94 94),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4630,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u103 Z2066 103),Z5333,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2788 117),Z6178,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z651 u79 79),Z3858,(R Z7717 u64 64),(R Z651 u79 79)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R Z4916 u15 15) u79 79),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u44 Z2268 44),Z5571,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨(R u121 Z2939 121),Z6438,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3311 u124 124),(R Z6747 u64 64),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),Z4175,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1760 u106 106),(R (R (R Z5042 u15 15) u79 79) u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2488,(R Z5796 u114 114),Z2488,Z2488⟩⟩,⟨⟨(R u65 Z218 65),Z3534,(R Z7127 u64 64),(R u65 Z218 65)⟩,⟨Z1148,(R Z4504 u124 124),Z1148,Z1148⟩,⟨Z1961,(R Z5179 u114 114),Z1961,Z1961⟩,⟨(R (R Z2714 u114 114) u124 124),Z5994,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨Z440,Z3732,Z7509,Z440⟩,⟨Z1302,Z4658,Z1302,Z1302⟩,⟨(R u57 Z2102 57),(R Z5381 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6254 u94 94),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z3882,(R Z7764 u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1473,(R (R Z4935 u15 15) u79 79),Z1473,Z1473⟩,⟨Z2325,(R Z5670 u106 106),Z2325,Z2325⟩,⟨(R u57 Z2955 57),(R Z6493 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3372,(R Z6839 u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1039 53),(R Z4242 u124 124),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1815,(R Z5070 u124 124),Z1815,Z1815⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5822,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z277,Z3586,(R Z7247 u64 64),Z277⟩,⟨Z1178,(R (R Z4566 u106 106) u114 114),Z1178,Z1178⟩,⟨(R u103 Z2010 103),Z5227,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2735 53),Z6050,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u91 Z535 91),Z3763,Z7567,(R u91 Z535 91)⟩,⟨(R Z1339 u94 94),(R Z4688 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u44 Z2190 44),Z5411,(R u44 Z2190 44),(R u44 Z2190 44)⟩,⟨Z2898,Z6318,Z2898,Z2898⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4073 u15 15) u79 79),(R Z7850 u64 64),(R u1 Z819 1)⟩,⟨Z1568,(R (R Z4971 u15 15) u79 79),Z1568,Z1568⟩,⟨Z2359,(R Z5693 u114 114),Z2359,Z2359⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6546 u94 94),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3420,Z6952,(R u4 Z157 4)⟩,⟨Z1082,Z4288,Z1082,Z1082⟩,⟨(R u68 Z1860 68),(R Z5112 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2622,Z5852,Z2622,Z2622⟩⟩,⟨⟨(R u4 Z347 4),Z3629,(R Z7387 u64 64),(R u4 Z347 4)⟩,⟨Z1212,(R Z4586 u106 106),Z1212,Z1212⟩,⟨Z2030,Z5284,Z2030,Z2030⟩,⟨(R u117 Z2752 117),Z6118,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3803,(R Z7650 u94 94),(R u68 Z583 68)⟩,⟨(R u91 Z1390 91),(R Z4726 u124 124),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2239 u108 108),(R (R Z5548 u106 106) u124 124),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u57 Z2920 57),(R Z6362 u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z890,(R (R Z4096 u15 15) u79 79),Z890,Z890⟩,⟨(R u96 Z1642 96),(R (R Z5000 u15 15) u79 79),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R Z2395 u106 106),(R (R Z5758 u106 106) u124 124),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3180 u64 64),(R Z6597 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3259,Z6692,(R u1 Z15 1)⟩,⟨(R u91 Z958 91),Z4126,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u65 Z1703 65),(R (R (R Z5030 u15 15) u79 79) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2458,(R (R Z5778 u106 106) u114 114),Z2458,Z2458⟩⟩,⟨⟨(R u1 Z181 1),Z3491,(R Z7036 u64 64),(R u1 Z181 1)⟩,⟨(R Z1127 u94 94),(R Z4474 u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1937,Z5164,Z1937,Z1937⟩,⟨Z2678,Z5947,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z401 1),Z3692,Z7462,(R u1 Z401 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4638 u124 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2071,(R Z5353 u106 106),Z2071,Z2071⟩,⟨(R u53 Z2808 53),Z6202,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z683 78),Z3862,(R Z7731 u64 64),(R u78 Z683 78)⟩,⟨Z1448,(R (R Z4920 u15 15) u79 79),Z1448,Z1448⟩,⟨Z2299,(R Z5576 u114 114),Z2299,Z2299⟩,⟨(R u121 Z2943 121),(R Z6448 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3323,Z6787,(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),Z4183,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1765,(R (R (R Z5046 u15 15) u79 79) u114 114),Z1765,Z1765⟩,⟨Z2495,(R Z5805 u114 114),Z2495,Z2495⟩⟩,⟨⟨Z244,Z3546,(R (R Z7136 u64 64) u94 94),Z244⟩,⟨Z1156,Z4510,Z1156,Z1156⟩,⟨Z1966,(R Z5184 u124 124),Z1966,Z1966⟩,⟨(R (R Z2718 u114 114) u124 124),Z6014,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩⟩,⟨⟨(R Z462 u14 14),Z3738,Z7520,(R Z462 u14 14)⟩,⟨Z1313,Z4668,Z1313,Z1313⟩,⟨(R u121 Z2126 121),Z5396,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2865,Z6278,Z2865,Z2865⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z3938,(R Z7775 u64 64),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R Z1497 u94 94),(R (R (R Z4942 u15 15) u79 79) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2342,Z5680,Z2342,Z2342⟩,⟨Z2999,Z6510,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3378,(R Z6873 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),Z4247,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u44 (R u4 Z1827 4) 44),(R Z5078 u106 106),(R u44 (R u4 Z1827 4) 44),(R u44 (R u4 Z1827 4) 44)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5827 u114 114),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3593,(R Z7277 u64 64),(R (R Z306 u15 15) u39 39)⟩,⟨Z1182,(R Z4570 u106 106),Z1182,Z1182⟩,⟨(R u103 Z2014 103),Z5251,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2739 117),(R Z6062 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3780,Z7586,(R u4 Z551 4)⟩,⟨(R u91 Z1372 91),(R Z4698 u124 124),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u44 Z2196 44),Z5417,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z2903,Z6328,Z2903,Z2903⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1583 96),(R (R Z4975 u15 15) u79 79),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2370 u14 14),Z5698,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨(R Z3074 u64 64),(R Z6557 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3427,Z6978,(R u68 Z162 68)⟩,⟨Z1093,Z4295,Z1093,Z1093⟩,⟨(R u53 Z1879 53),Z5131,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2639,(R Z5856 u114 114),Z2639,Z2639⟩⟩,⟨⟨(R u68 Z361 68),Z3637,(R Z7410 u64 64),(R u68 Z361 68)⟩,⟨(R u96 Z1219 96),(R Z4598 u114 114),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2052 u39 39),Z5291,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2756 53),(R Z6130 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z618,Z3826,Z7660,Z618⟩,⟨Z1394,Z4730,Z1394,Z1394⟩,⟨(R u44 Z2245 44),(R Z5556 u124 124),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u57 Z2927 57),Z6386,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z913 u114 114),(R (R Z4102 u15 15) u79 79),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u96 Z1652 96),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2407,(R (R Z5762 u106 106) u114 114),Z2407,Z2407⟩,⟨Z3196,Z6618,Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3293,Z6702,(R u65 Z20 65)⟩,⟨(R u4 Z973 4),Z4135,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1720,(R (R Z5034 u15 15) u79 79),Z1720,Z1720⟩,⟨(R u44 Z2465 44),(R (R Z5783 u106 106) u124 124),(R u44 Z2465 44),(R u44 Z2465 44)⟩⟩,⟨⟨(R u1 Z193 1),Z3498,(R Z7072 u94 94),(R u1 Z193 1)⟩,⟨Z1131,Z4486,Z1131,Z1131⟩,⟨Z1945,(R Z5169 u124 124),Z1945,Z1945⟩,⟨Z2684,Z5966,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z421 65),Z3710,Z7476,(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),Z4648,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2082,Z5362,Z2082,Z2082⟩,⟨(R u53 Z2821 53),Z6222,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z691 78),Z3874,(R Z7746 u94 94),(R u78 Z691 78)⟩,⟨Z1458,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1458,Z1458⟩,⟨Z2313,Z5586,Z2313,Z2313⟩,⟨(R u57 Z2947 57),Z6462,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3337,Z6803,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),Z4190,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1790 u39 39),(R (R Z5050 u15 15) u79 79),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R Z2502 u108 108),(R Z5811 u124 124),(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R Z253 u14 14),Z3563,(R Z7171 u64 64),(R Z253 u14 14)⟩,⟨Z1162,(R Z4556 u106 106),Z1162,Z1162⟩,⟨Z1973,(R Z5191 u124 124),Z1973,Z1973⟩,⟨(R u53 Z2725 53),(R Z6026 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z478 78),Z3745,(R (R Z7530 u64 64) u94 94),(R u78 Z478 78)⟩,⟨Z1328,(R Z4675 u114 114),Z1328,Z1328⟩,⟨(R u44 Z2140 44),Z5402,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2881 u64 64),Z6294,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z4056 u15 15) u79 79),(R Z7793 u64 64),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1507,(R (R Z4947 u15 15) u79 79),Z1507,Z1507⟩,⟨Z2347,(R Z5684 u124 124),Z2347,Z2347⟩,⟨(R u57 Z3010 57),(R Z6530 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3385,(R Z6900 u64 64),(R u4 Z145 4)⟩,⟨(R u117 Z1064 117),Z4258,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1834 4),Z5083,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2580,Z5834,Z2580,Z2580⟩⟩,⟨⟨(R Z328 u79 79),Z3599,(R Z7306 u64 64),(R Z328 u79 79)⟩,⟨Z1195,(R Z4574 u106 106),Z1195,Z1195⟩,⟨(R u103 Z2022 103),(R Z5268 u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2743 117),Z6086,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3786,(R Z7604 u64 64),(R u4 Z560 4)⟩,⟨(R u91 Z1379 91),Z4705,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2207,(R Z5526 u114 114),Z2207,Z2207⟩,⟨Z2907,Z6340,Z2907,Z2907⟩⟩,⟨⟨Z864,(R (R Z4088 u15 15) u79 79),Z864,Z864⟩,⟨(R u91 Z1590 91),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u78 Z2378 78),Z5704,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6562 u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3443,(R Z6992 u94 94),(R u68 Z166 68)⟩,⟨Z1101,Z4307,Z1101,Z1101⟩,⟨(R u117 Z1903 117),Z5136,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2661,(R (R Z5860 u114 114) u124 124),Z2661,Z2661⟩⟩,⟨⟨(R u68 Z371 68),Z3644,(R Z7434 u94 94),(R u68 Z371 68)⟩,⟨(R u96 Z1226 96),Z4608,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u103 Z2057 103),(R Z5301 u114 114),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u53 Z2760 53),Z6154,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3830,(R Z7672 u64 64),(R (R Z622 u14 14) u15 15)⟩,⟨(R (R Z1417 u27 27) u32 32),(R (R Z4905 u15 15) u79 79),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨(R u44 Z2254 44),(R Z5560 u114 114),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u121 Z2931 121),Z6402,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z917,(R (R Z4108 u15 15) u79 79),Z917,Z917⟩,⟨(R u96 (R Z1656 u94 94) 96),(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2428,(R Z5766 u106 106),Z2428,Z2428⟩,⟨(R Z3208 u94 94),Z6638,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3232 u64 64),Z6660,(R u1 Z8 1)⟩,⟨(R Z942 u27 27),(R (R Z4115 u15 15) u79 79),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u1 Z1666 1),(R (R (R Z5023 u15 15) u79 79) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2439,(R (R Z5771 u106 106) u124 124),Z2439,Z2439⟩⟩,⟨⟨(R u68 Z171 68),Z3471,Z7009,(R u68 Z171 68)⟩,⟨Z1115,(R Z4398 u114 114),Z1115,Z1115⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5152 u106 106),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2667,Z5865,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z379 68),Z3671,(R Z7447 u94 94),(R u68 Z379 68)⟩,⟨(R u57 Z1244 57),Z4624,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u103 Z2062 103),(R Z5311 u124 124),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2782 117),Z6170,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z634 78),Z3840,(R Z7693 u94 94),(R u78 Z634 78)⟩,⟨(R u91 Z1422 91),(R (R Z4913 u15 15) u79 79),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2264 44),Z5568,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R u121 Z2936 121),Z6422,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z3305 96),Z6725,(R u65 Z27 65)⟩,⟨(R u4 Z984 4),Z4170,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1735,(R (R (R Z5039 u15 15) u79 79) u124 124),Z1735,Z1735⟩,⟨Z2482,(R Z5790 u114 114),Z2482,Z2482⟩⟩,⟨⟨(R u65 Z212 65),Z3527,(R Z7094 u64 64),(R u65 Z212 65)⟩,⟨Z1141,Z4496,Z1141,Z1141⟩,⟨Z1951,Z5176,Z1951,Z1951⟩,⟨Z2698,Z5986,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z430 65),Z3727,(R Z7488 u64 64),(R u65 Z430 65)⟩,⟨Z1296,Z4655,Z1296,Z1296⟩,⟨(R u57 Z2093 57),(R Z5378 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2843 117),Z6242,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z3879,(R Z7757 u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1470,(R (R Z4932 u15 15) u79 79),Z1470,Z1470⟩,⟨Z2321,(R Z5667 u106 106),Z2321,Z2321⟩,⟨(R u57 Z2952 57),Z6486,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨Z88,Z3355,(R Z6828 u64 64),Z88⟩,⟨(R u53 Z1027 53),Z4224,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z1803 103),(R (R (R Z5055 u15 15) u79 79) u124 124),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2507,Z5819,Z2507,Z2507⟩⟩,⟨⟨(R u78 Z268 78),Z3582,(R Z7214 u64 64),(R u78 Z268 78)⟩,⟨Z1172,(R Z4563 u106 106),Z1172,Z1172⟩,⟨(R u103 Z2005 103),Z5207,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2731 53),Z6041,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z3757,(R Z7551 u64 64),(R (R Z518 u15 15) u27 27)⟩,⟨(R Z1336 u94 94),(R (R Z4682 u114 114) u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2154,Z5408,Z2154,Z2154⟩,⟨Z2894,(R Z6309 u94 94),Z2894,Z2894⟩⟩,⟨⟨Z811,(R (R Z4066 u15 15) u79 79),Z7837,Z811⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R Z4967 u15 15) u79 79),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2353,(R Z5690 u124 124),Z2353,Z2353⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6541 u94 94),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3415,Z6940,(R u4 Z154 4)⟩,⟨Z1076,Z4282,Z1076,Z1076⟩,⟨(R u68 Z1851 68),(R Z5105 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2618,(R Z5842 u114 114),Z2618,Z2618⟩⟩,⟨⟨(R u4 Z341 4),Z3613,(R Z7358 u94 94),(R u4 Z341 4)⟩,⟨(R Z1207 u32 32),(R (R Z4580 u106 106) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2027 103),(R Z5275 u106 106),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2749 117),Z6102,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3799,Z7641,(R u68 Z574 68)⟩,⟨(R u91 Z1387 91),Z4720,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2236 u108 108),(R Z5544 u106 106),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u57 Z2914 57),Z6354,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z885,(R (R Z4093 u15 15) u79 79),Z885,Z885⟩,⟨(R u96 Z1639 96),(R (R Z4997 u15 15) u79 79),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u78 Z2389 78),(R (R Z5755 u106 106) u114 114),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3158,Z6578,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3237,(R Z6670 u64 64),(R u1 Z12 1)⟩,⟨(R u91 Z952 91),(R (R Z4119 u15 15) u79 79),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u65 Z1692 65),(R (R Z5027 u15 15) u79 79),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,(R (R Z5775 u106 106) u114 114),Z2454,Z2454⟩⟩,⟨⟨Z175,Z3483,(R Z7026 u64 64),Z175⟩,⟨(R Z1124 u94 94),Z4413,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1929,(R Z5156 u106 106),Z1929,Z1929⟩,⟨Z2671,Z5871,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z395 1),Z3689,Z7455,(R u1 Z395 1)⟩,⟨(R u121 Z1268 121),Z4632,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2067,(R Z5334 u114 114),Z2067,Z2067⟩,⟨(R u117 Z2789 117),Z6186,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z679 78),Z3859,Z7720,(R u78 Z679 78)⟩,⟨(R u96 Z1431 96),(R (R Z4917 u15 15) u79 79),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2295,(R Z5572 u114 114),Z2295,Z2295⟩,⟨(R u121 Z2940 121),Z6442,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3317,(R Z6763 u64 64),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),(R Z4178 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R (R Z5043 u15 15) u79 79) u114 114),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2489,(R Z5802 u114 114),Z2489,Z2489⟩⟩,⟨⟨(R u65 Z219 65),Z3536,(R Z7129 u94 94),(R u65 Z219 65)⟩,⟨Z1151,Z4506,Z1151,Z1151⟩,⟨Z1963,(R (R Z5180 u114 114) u124 124),Z1963,Z1963⟩,⟨(R Z2715 u114 114),Z5998,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨Z450,Z3733,Z7510,Z450⟩,⟨Z1305,Z4659,Z1305,Z1305⟩,⟨(R u121 Z2121 121),(R Z5387 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2847 117),Z6262,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z758,Z3883,(R (R Z7765 u64 64) u94 94),Z758⟩,⟨Z1487,(R (R Z4936 u15 15) u79 79),Z1487,Z1487⟩,⟨Z2330,(R Z5671 u106 106),Z2330,Z2330⟩,⟨(R u57 Z2956 57),(R Z6494 u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3373,(R Z6846 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1041 53),(R Z4243 u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1818,Z5071,Z1818,Z1818⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5823 u114 114),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z281,Z3587,(R Z7248 u94 94),Z281⟩,⟨Z1179,(R (R Z4567 u106 106) u114 114),Z1179,Z1179⟩,⟨(R u103 Z2011 103),(R Z5232 u124 124),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2736 53),Z6054,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z541 u79 79),Z3775,Z7574,(R Z541 u79 79)⟩,⟨(R Z1340 u94 94),(R Z4690 u114 114),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u44 Z2191 44),(R Z5412 u124 124),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2900,Z6321,Z2900,Z2900⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4074 u15 15) u79 79),(R Z7851 u64 64),(R u1 Z825 1)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R Z4972 u15 15) u79 79),(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨Z2360,(R Z5694 u114 114),Z2360,Z2360⟩,⟨(R u44 Z3060 44),(R Z6548 u94 94),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3422,(R Z6958 u64 64),(R u4 Z158 4)⟩,⟨Z1087,(R Z4290 u114 114),Z1087,Z1087⟩,⟨(R u68 Z1863 68),Z5114,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2623,(R Z5853 u114 114),Z2623,Z2623⟩⟩,⟨⟨(R u4 Z351 4),Z3632,(R Z7397 u64 64),(R u4 Z351 4)⟩,⟨(R u96 Z1213 96),(R Z4587 u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2042,Z5285,Z2042,Z2042⟩,⟨Z2753,Z6122,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z586 68),Z3806,(R (R Z7651 u64 64) u94 94),(R u68 Z586 68)⟩,⟨(R u91 Z1391 91),(R Z4727 u124 124),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2240 u108 108),(R Z5549 u106 106),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u57 Z2921 57),Z6370,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z895,(R (R (R Z4098 u15 15) u79 79) u114 114),Z895,Z895⟩,⟨(R u96 Z1649 96),(R (R Z5001 u15 15) u79 79),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2401,(R Z5759 u106 106),Z2401,Z2401⟩,⟨(R Z3181 u64 64),Z6602,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3261,Z6694,(R u1 Z16 1)⟩,⟨(R u91 Z961 91),Z4127,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1706,(R (R Z5031 u15 15) u79 79),Z1706,Z1706⟩,⟨(R u44 Z2459 44),(R Z5779 u106 106),(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨(R u1 Z186 1),Z3493,(R Z7052 u64 64),(R u1 Z186 1)⟩,⟨(R Z1128 u94 94),(R Z4475 u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1939,Z5165,Z1939,Z1939⟩,⟨Z2679,Z5954,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z404 1),Z3694,(R Z7467 u64 64),(R u1 Z404 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4640 u124 124),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2072,Z5356,Z2072,Z2072⟩,⟨(R u53 Z2810 53),Z6206,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z685 78),Z3866,(R Z7732 u64 64),(R u78 Z685 78)⟩,⟨Z1450,(R (R Z4921 u15 15) u79 79),Z1450,Z1450⟩,⟨Z2304,Z5582,Z2304,Z2304⟩,⟨(R u121 Z2944 121),Z6450,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3325,(R Z6792 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),Z4185,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1787 u39 39),(R (R Z5047 u15 15) u79 79),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2496,(R Z5806 u114 114),Z2496,Z2496⟩⟩,⟨⟨(R Z249 u14 14),Z3547,(R Z7144 u64 64),(R Z249 u14 14)⟩,⟨Z1158,Z4511,Z1158,Z1158⟩,⟨Z1968,Z5186,Z1968,Z1968⟩,⟨(R u53 Z2721 53),Z6018,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z464,Z3739,(R Z7521 u64 64),Z464⟩,⟨Z1316,Z4670,Z1316,Z1316⟩,⟨(R u121 Z2128 121),(R Z5397 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2875,Z6284,Z2875,Z2875⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z4050 u15 15) u79 79),(R Z7781 u64 64),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R Z1498 u94 94),(R (R Z4943 u15 15) u79 79),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2344,(R Z5681 u114 114),Z2344,Z2344⟩,⟨(R u57 Z3000 57),Z6518,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3380,(R Z6880 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),Z4248,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1828 4),Z5080,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2573,Z5828,Z2573,Z2573⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z3594,(R Z7282 u64 64),(R (R Z307 u15 15) u39 39)⟩,⟨Z1186,(R Z4571 u106 106),Z1186,Z1186⟩,⟨(R u103 Z2016 103),(R Z5255 u124 124),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2740 117),Z6070,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3782,(R Z7587 u64 64),(R u4 Z554 4)⟩,⟨(R u91 Z1373 91),(R Z4700 u124 124),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u44 Z2198 44),(R Z5522 u106 106),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2904,Z6334,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4083 u15 15) u79 79) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R (R Z4976 u15 15) u79 79) u124 124),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R Z2374 u14 14),(R Z5699 u124 124),(R Z2374 u14 14),(R Z2374 u14 14)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6558 u94 94),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3428,(R Z6981 u64 64),(R u68 Z163 68)⟩,⟨Z1098,Z4296,Z1098,Z1098⟩,⟨(R u53 Z1888 53),(R Z5132 u114 114),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2646,(R (R Z5857 u114 114) u124 124),Z2646,Z2646⟩⟩,⟨⟨(R u68 Z365 68),Z3639,Z7421,(R u68 Z365 68)⟩,⟨(R u96 Z1222 96),(R Z4600 u114 114),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2053 u39 39),(R Z5292 u114 114),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2757 53),Z6138,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z619,Z3827,Z7665,Z619⟩,⟨Z1409,Z4731,Z1409,Z1409⟩,⟨(R u44 Z2247 44),Z5557,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u57 Z2928 57),Z6390,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z914 u114 114),(R (R Z4103 u15 15) u79 79),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2413,(R Z5763 u106 106),Z2413,Z2413⟩,⟨Z3205,Z6622,Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z3294 96),(R Z6706 u64 64),(R u65 Z21 65)⟩,⟨(R u4 Z976 4),Z4142,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1724,(R (R Z5035 u15 15) u79 79),Z1724,Z1724⟩,⟨(R u44 Z2467 44),(R Z5785 u106 106),(R u44 Z2467 44),(R u44 Z2467 44)⟩⟩,⟨⟨(R u65 Z202 65),Z3500,Z7079,(R u65 Z202 65)⟩,⟨Z1132,(R Z4490 u114 114),Z1132,Z1132⟩,⟨Z1946,Z5170,Z1946,Z1946⟩,⟨Z2689,Z5970,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z422 65),Z3712,(R Z7478 u64 64),(R u65 Z422 65)⟩,⟨Z1288,(R Z4650 u114 114),Z1288,Z1288⟩,⟨Z2083,(R Z5373 u106 106),Z2083,Z2083⟩,⟨(R u117 Z2833 117),Z6226,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z693 78),Z3875,(R (R Z7747 u64 64) u94 94),(R u78 Z693 78)⟩,⟨Z1459,(R (R Z4928 u15 15) u79 79),Z1459,Z1459⟩,⟨Z2316,(R Z5663 u106 106),Z2316,Z2316⟩,⟨(R u57 Z2948 57),Z6466,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3341,(R Z6805 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),Z4198,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z1796 103),(R (R (R Z5051 u15 15) u79 79) u124 124),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2503 u108 108),Z5813,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R Z254 u14 14),Z3566,(R Z7172 u64 64),(R Z254 u14 14)⟩,⟨Z1163,(R Z4558 u106 106),Z1163,Z1163⟩,⟨Z1974,Z5192,Z1974,Z1974⟩,⟨(R u53 Z2726 53),(R Z6028 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3749,(R Z7538 u64 64),(R Z490 u106 106)⟩,⟨Z1329,(R Z4676 u114 114),Z1329,Z1329⟩,⟨Z2145,(R Z5403 u114 114),Z2145,Z2145⟩,⟨(R Z2883 u64 64),Z6297,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4057 u15 15) u79 79),(R Z7795 u64 64),(R u78 Z797 78)⟩,⟨Z1509,(R (R Z4948 u15 15) u79 79),Z1509,Z1509⟩,⟨Z2348,Z5685,Z2348,Z2348⟩,⟨(R u57 Z3011 57),(R Z6532 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3386,(R Z6907 u94 94),(R u4 Z146 4)⟩,⟨(R u117 Z1065 117),Z4266,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u44 (R u4 Z1836 4) 44),(R Z5085 u124 124),(R u44 (R u4 Z1836 4) 44),(R u44 (R u4 Z1836 4) 44)⟩,⟨Z2581,(R Z5836 u124 124),Z2581,Z2581⟩⟩,⟨⟨Z334,Z3601,(R Z7319 u64 64),Z334⟩,⟨Z1198,(R Z4575 u106 106),Z1198,Z1198⟩,⟨(R u103 Z2023 103),(R Z5269 u106 106),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2744 117),Z6090,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u44 (R u4 Z561 4) 44),Z3787,(R Z7611 u64 64),(R u44 (R u4 Z561 4) 44)⟩,⟨(R u91 Z1381 91),Z4707,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2228,(R Z5529 u124 124),Z2228,Z2228⟩,⟨Z2908,Z6342,Z2908,Z2908⟩⟩,⟨⟨Z873,(R (R Z4089 u15 15) u79 79),Z873,Z873⟩,⟨Z1594,(R (R Z4993 u15 15) u79 79),Z1594,Z1594⟩,⟨Z2382,(R Z5705 u124 124),Z2382,Z2382⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6565 u64 64) u94 94),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3445,(R Z6997 u94 94),(R u68 Z167 68)⟩,⟨Z1103,Z4310,Z1103,Z1103⟩,⟨(R u117 Z1905 117),Z5137,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2662,(R (R Z5861 u114 114) u124 124),Z2662,Z2662⟩⟩,⟨⟨(R u68 Z372 68),Z3645,Z7438,(R u68 Z372 68)⟩,⟨(R u96 Z1228 96),(R Z4609 u124 124),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u103 Z2058 103),(R Z5302 u114 114),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2761 53),Z6158,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3833,(R Z7677 u64 64),(R (R Z623 u14 14) u15 15)⟩,⟨(R Z1418 u27 27),(R (R Z4907 u15 15) u79 79),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u44 Z2255 44),Z5562,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u121 Z2932 121),Z6406,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z924,(R (R (R Z4110 u15 15) u79 79) u124 124),Z924,Z924⟩,⟨(R u96 Z1657 96),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u103 Z2429 103),(R Z5767 u106 106),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R Z3209 u94 94),Z6642,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41216 ok41216)
