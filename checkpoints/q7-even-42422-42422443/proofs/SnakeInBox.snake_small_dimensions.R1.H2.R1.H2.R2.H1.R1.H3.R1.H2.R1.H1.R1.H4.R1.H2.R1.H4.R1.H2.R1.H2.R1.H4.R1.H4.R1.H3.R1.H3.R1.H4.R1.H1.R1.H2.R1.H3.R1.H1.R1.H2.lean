import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s37198 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244321) (lf 8117396136133673811988) (lf 90117)) (node (lf 11208532131) (lf 105562042433600) (lf 11208532131) (lf 11208532131)) (node (lf 7121298999747529801888) (lf 1117018059967332406) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140202699579599) (lf 1044959919126413348) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1138699) (lf 3342663) (lf 855787294031314976) (lf 1138699)) (node (lf 11611234467) (lf 1035953267547095140) (lf 11611234467) (lf 11611234467)) (node (lf 14564270277) (lf 9371927886321861476428) (lf 14564270277) (lf 14564270277)) (node (lf 16712016041) (lf 1022435875286089788) (lf 16712016041) (lf 16712016041))) (node (node (lf 1237139) (lf 3252619) (lf 8117396151526836600880) (lf 1237139)) (node (lf 12550824083) (lf 7084387488397454164012) (lf 12550824083) (lf 12550824083)) (node (lf 122609439695047) (lf 1130512367516958732) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007251) (lf 855765302456254476) (lf 2007251) (lf 2007251))) (node (node (lf 14698373259) (lf 105562176487470) (lf 14698373259) (lf 14698373259)) (node (lf 172627352576050) (lf 17046683694) (lf 172627352576050) (lf 172627352576050)) (node (lf 122609976631495) (lf 1022405086409916438) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056411) (lf 6936696425724523053070) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1597575) (lf 3375405) (lf 855771900197208086) (lf 1597575)) (node (lf 99517413531813) (lf 981896877879017548) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042054213) (lf 9150512904345811009594) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892579) (lf 1022438072832983078) (lf 1892579) (lf 1892579))) (node (node (lf 9887797121270128132100) (lf 3359063) (lf 8117504229121800667168) (lf 9887797121270128132100)) (node (lf 97318390292645) (lf 10603577374) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198019) (lf 14362001492) (lf 13893198019) (lf 13893198019)) (node (lf 1958059) (lf 120959030550620) (lf 1958059) (lf 1958059))) (node (node (lf 30238650327059) (lf 3473791) (lf 7969876246530466807864) (lf 30238650327059)) (node (lf 103915996995749) (lf 9371873825534146887724) (lf 103915996995749) (lf 103915996995749)) (node (lf 1513254010252492816) (lf 1022408384407977998) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8121131093) (lf 8191075021639542636556) (lf 8121131093) (lf 8121131093))) (node (node (lf 14832607393) (lf 864790093427638324) (lf 14832607393) (lf 14832607393)) (node (lf 4094124077) (lf 7600923348458071916596) (lf 4094124077) (lf 4094124077)) (node (lf 103972048106303450790821912) (lf 1130517865746268182) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1040505) (lf 8117360104038119899150) (lf 1040505) (lf 1040505)))) (node (node (node (lf 1613957) (lf 3359031) (lf 855785094336938006) (lf 1613957)) (node (lf 92370185240710) (lf 119855827861588) (lf 92370185240710) (lf 92370185240710)) (node (lf 56630687899719) (lf 8043699256020504772672) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273252903) (lf 1022439173015715888) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 927820697673220230) (lf 3539291) (lf 855787294299750436) (lf 927820697673220230)) (node (lf 11142049619144025096206) (lf 112160789856286) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 114912724082885) (lf 139652339056726) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927727) (lf 1130517868967493702) (lf 7449927727) (lf 7449927727))) (node (node (lf 3825410071) (lf 1035914784640122910) (lf 8191246184813662093372) (lf 3825410071)) (node (lf 31339772698647) (lf 837768490630152238) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698569923) (lf 972855591482097678) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 855787292689137676) (lf 8523800679) (lf 8523800679))) (node (node (lf 14966595743) (lf 112159112134710) (lf 14966595743) (lf 14966595743)) (node (lf 864795044787683500) (lf 9371927873127721943092) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1558296054712647754) (lf 1022420480244023328) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 3211529) (lf 8117450176030667472910) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1106053) (lf 3195197) (lf 7969930271034297679894) (lf 1106053)) (node (lf 11342766245) (lf 1026940570868416602) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 136352327729216) (lf 1646665) (lf 1646665)) (node (lf 108807751456828358694338600) (lf 1022438074040942648) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11879456911) (lf 3260777) (lf 8560118003799113007142) (lf 11879456911)) (node (lf 106114751766673) (lf 94563637510188) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232238784583) (lf 1022395190134030348) (lf 52232238784583) (lf 52232238784583)) (node (lf 130857454665904) (lf 1130524467245318232) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 14563942553) (lf 94567060373548) (lf 7674737355146901635140) (lf 14563942553)) (node (lf 94300641436780481642561560) (lf 1116998268757737518) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 52232775721031) (lf 1022418280415428628) (lf 52232775721031) (lf 52232775721031)) (node (lf 66527500640313) (lf 7674512145478718750734) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8191210140627843072142) (lf 918836587491065914) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362575921) (lf 981896874993221686) (lf 4362575921) (lf 4362575921)) (node (lf 52232909938767) (lf 1022408385884373028) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195157) (lf 6936696429023057936404) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286731) (lf 3178789) (lf 8117414150532183326740) (lf 286731)) (node (lf 12013854883) (lf 12885991488) (lf 12013854883) (lf 12013854883)) (node (lf 869299194036617376) (lf 864793388674187322) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1144036915530088654) (lf 846767996055027750) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 11476770955) (lf 3457359) (lf 882809991307231264) (lf 11476770955)) (node (lf 12550758539) (lf 1117019160485757030) (lf 12550758539) (lf 12550758539)) (node (lf 15638143177) (lf 139651667968076) (lf 15638143177) (lf 15638143177)) (node (lf 893003) (lf 999902478013808700) (lf 893003) (lf 893003))) (node (node (lf 1728659) (lf 3219847) (lf 7969840213335401267248) (lf 1728659)) (node (lf 33538661834773) (lf 8043618180232095678508) (lf 33538661834773) (lf 33538661834773)) (node (lf 131406606491791) (lf 1130522263121756172) (lf 131406606491791) (lf 131406606491791)) (node (lf 2023635) (lf 6124994649384040972300) (lf 2023635) (lf 2023635))) (node (node (lf 1548449) (lf 9060384814) (lf 1548449) (lf 1548449)) (node (lf 105016045559979) (lf 98961684086836) (lf 105016045559979) (lf 105016045559979)) (node (lf 122609976533143) (lf 1022408384944848918) (lf 122609976533143) (lf 122609976533143)) (node (lf 892989) (lf 8117288046444081840142) (lf 892989) (lf 892989)))) (node (node (node (lf 1335443) (lf 3359023) (lf 6936714444521079078934) (lf 1335443)) (node (lf 8412490009117514285188) (lf 1035940073541779532) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115941660810297348) (lf 117660227125306) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 59930430971973) (lf 1022418282294476848) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 13758505101) (lf 3490135) (lf 8191345248612301635616) (lf 13758505101)) (node (lf 103915728511141) (lf 98966650126366) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698504331) (lf 1026940568519524436) (lf 14698504331) (lf 14698504331)) (node (lf 2056363) (lf 1022425980218163268) (lf 2056363) (lf 2056363))) (node (node (lf 84023517546404981246148614) (lf 8925921287) (lf 8191345261806441168952) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 117659287601196) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027448521) (lf 1130504671069667342) (lf 14027448521) (lf 14027448521)) (node (lf 958517) (lf 8191093036038052151308) (lf 958517) (lf 958517))) (node (node (lf 990895282853150860) (lf 12080685108) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 4094074925) (lf 9371810779537410097204) (lf 4094074925) (lf 4094074925)) (node (lf 136903762043033) (lf 1130524462816133142) (lf 136903762043033) (lf 136903762043033)) (node (lf 3162371) (lf 8117396132835138928654) (lf 3162371) (lf 3162371)))) (node (node (node (lf 319495) (lf 3522871) (lf 7969840199041750106134) (lf 319495)) (node (lf 126455045701766) (lf 1106004) (lf 126455045701766) (lf 126455045701766)) (node (lf 98531217821732469624815622) (lf 8486430120989594075200) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407277777095) (lf 1022420481854636088) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1140973581) (lf 3424613) (lf 882809991575666724) (lf 1140973581)) (node (lf 11142328842320922066958) (lf 8486430102297896402974) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 112713566560397) (lf 136354072559706) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958119) (lf 1130524466037358662) (lf 1958119) (lf 1958119))) (node (node (lf 5972893717) (lf 94567060062252) (lf 8191345264005464424508) (lf 5972893717)) (node (lf 11437512781245968695318) (lf 119852807667758) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 48933972369477) (lf 1130524462279262222) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986798647) (lf 8191201122429109239820) (lf 7986798647) (lf 7986798647))) (node (node (lf 122606352326799) (lf 1089590) (lf 122606352326799) (lf 122606352326799)) (node (lf 140200551866527) (lf 139650057355316) (lf 140200551866527) (lf 140200551866527)) (node (lf 14832853203) (lf 1130511269347491872) (lf 14832853203) (lf 14832853203)) (node (lf 3326217) (lf 8117504219226196017166) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1646727) (lf 3547567) (lf 8191345243114743496726) (lf 1646727)) (node (lf 11879653541) (lf 15301927012) (lf 11879653541) (lf 11879653541)) (node (lf 7047028807) (lf 9371981922920320254016) (lf 7047028807) (lf 7047028807)) (node (lf 136904835916005) (lf 104466221916220) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14026940557) (lf 3391851) (lf 8191201136722760400934) (lf 14026940557)) (node (lf 12953460881) (lf 6862999537914772619308) (lf 12953460881) (lf 12953460881)) (node (lf 43435743043599) (lf 1022405085738827788) (lf 43435743043599) (lf 43435743043599)) (node (lf 958547) (lf 1130525567025397852) (lf 958547) (lf 958547))) (node (node (lf 1302667) (lf 11543830572) (lf 8191345268403510935620) (lf 1302667)) (node (lf 136901614280873) (lf 1117004865827602478) (lf 136901614280873) (lf 136901614280873)) (node (lf 48934106488855) (lf 1130506870495608852) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775325369) (lf 6124994650483552600078) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1297054836638023696) (lf 12482723845) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 4362543137) (lf 1144026463994478646) (lf 4362543137) (lf 4362543137)) (node (lf 52232909873183) (lf 1022420480512458788) (lf 52232909873183) (lf 52232909873183)) (node (lf 3326229) (lf 7969714097152671875092) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 972881983049498644) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 1035933476337795136) (lf 55528357437477) (lf 55528357437477)) (node (lf 13624713411) (lf 7600977394952135344186) (lf 13624713411) (lf 13624713411)) (node (lf 1144036915261587614) (lf 138001461329958) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 13624270987) (lf 3244369) (lf 990896382364319776) (lf 13624270987)) (node (lf 33538124898317) (lf 1144050653854679160) (lf 33538124898317) (lf 33538124898317)) (node (lf 5167996939) (lf 13825114190) (lf 5167996939) (lf 5167996939)) (node (lf 909355) (lf 1130531062436134972) (lf 909355) (lf 909355))) (node (node (lf 10182981044251920580612) (lf 3441021) (lf 8191345257408394657840) (lf 10182981044251920580612)) (node (lf 31339638464533) (lf 9371783753541599313964) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781650092566125297806) (lf 1130525561656688652) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056371) (lf 8117243009348296425484) (lf 2056371) (lf 2056371))) (node (node (lf 1810581) (lf 125353251864622) (lf 1810581) (lf 1810581)) (node (lf 12819325099) (lf 7084387492795500675124) (lf 12819325099) (lf 12819325099)) (node (lf 8191327264458147414166) (lf 846759199962005526) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1720444884563640414) (lf 7231862345302922264590) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1089541) (lf 3522863) (lf 7969741119849947774998) (lf 1089541)) (node (lf 1368103) (lf 963883579015348302) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 8412697184591615311930) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304280612) (lf 1022424879364341808) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 43432789794827) (lf 3277145) (lf 7305658340891777351716) (lf 43432789794827)) (node (lf 846773498580123812) (lf 8043618172535514284062) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 42336231399437) (lf 17046683732) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 1022435875822960708) (lf 7315693645) (lf 7315693645))) (node (node (lf 711652314142883974) (lf 86870478667806) (lf 972881985733853244) (lf 711652314142883974)) (node (lf 6936804533563976614036) (lf 125355869110316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 941365585509941392) (lf 104463134908430) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16712114405) (lf 7969786150348663422988) (lf 16712114405) (lf 16712114405))) (node (node (lf 52229017165839) (lf 1035926879268028468) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953559227) (lf 9371873829932193398836) (lf 12953559227) (lf 12953559227)) (node (lf 1117012018962432152) (lf 1022407286104293408) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3293443) (lf 8117414147233648443406) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1368199) (lf 3309881) (lf 990896381693231126) (lf 1368199)) (node (lf 3825541159) (lf 139647037456468) (lf 3825541159) (lf 3825541159)) (node (lf 118211393151171) (lf 12885590080) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076870068535266394310) (lf 1022424879901212728) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2214731789) (lf 3359079) (lf 6789194543922755797030) (lf 2214731789)) (node (lf 35737416605737) (lf 119857371365406) (lf 35737416605737) (lf 35737416605737)) (node (lf 121509793800333) (lf 139653278580836) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 1022435876628267088) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268893333) (lf 837764097616855084) (lf 1044942878441013316) (lf 10268893333)) (node (lf 35737953558581) (lf 12482723886) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133264076821) (lf 1044959917650018318) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130775) (lf 8191237151226128269324) (lf 16712130775) (lf 16712130775))) (node (node (lf 14966579351) (lf 125353386082358) (lf 14966579351) (lf 14966579351)) (node (lf 1144019871287689374) (lf 927843783054671926) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1810525) (lf 1130517866417356832) (lf 1810525) (lf 1810525)) (node (lf 3293453) (lf 8560280120191559106574) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1646725) (lf 3260741) (lf 8191102054232423186464) (lf 1646725)) (node (lf 15637815465) (lf 16643981317) (lf 15637815465) (lf 15637815465)) (node (lf 5973352521) (lf 981896874993287244) (lf 5973352521) (lf 5973352521)) (node (lf 136904835915977) (lf 1130511271226540092) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1204243) (lf 3285391) (lf 972881984257458214) (lf 1204243)) (node (lf 3959857203) (lf 810742496564248620) (lf 3959857203) (lf 3959857203)) (node (lf 100949364644899552838074382) (lf 1022418279878557708) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974899) (lf 6051171644292049518604) (lf 974899) (lf 974899))) (node (node (lf 1794195) (lf 1144008872278605868) (lf 8191327260602071187536) (lf 1794195)) (node (lf 864792845361676440) (lf 688174) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 122610110882003) (lf 1022425976996937748) (lf 122610110882003) (lf 122610110882003)) (node (lf 136904835801273) (lf 855766402102116366) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1297071879269580816) (lf 1026922978548154426) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 106115691421857) (lf 981902372551442486) (lf 106115691421857) (lf 106115691421857)) (node (lf 69825364418591) (lf 1130511269615927332) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277079) (lf 8117306064141126238228) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 8191345242015231868948) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 927853682350473292) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161633475) (lf 8412634134196832010298) (lf 14161633475) (lf 14161633475)) (node (lf 843875) (lf 1022431475763118118) (lf 843875) (lf 843875))) (node (node (lf 42334217707533) (lf 3375445) (lf 8117450185926272122912) (lf 42334217707533)) (node (lf 33538124849165) (lf 7084324430306089467934) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893214411) (lf 126457662455886) (lf 13893214411) (lf 13893214411)) (node (lf 13355938164704931299370) (lf 124808529952848) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 12147957909) (lf 3359103) (lf 8191201146618365050936) (lf 12147957909)) (node (lf 93091568025196665124454420) (lf 8486367059599694495788) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1513254010252525640) (lf 1130485979371716622) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 9224480056518695862450) (lf 7231844329804901122060) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805747853) (lf 139647037456430) (lf 10805747853) (lf 10805747853)) (node (lf 35738222026797) (lf 8043618184630142189620) (lf 35738222026797) (lf 35738222026797)) (node (lf 9076798001593970114710) (lf 1022424877619511318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1148555360443678910) (lf 855775198195269646) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 565253) (lf 3309873) (lf 855780696290361366) (lf 565253)) (node (lf 56628540203047) (lf 1035941173053407310) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026932878448541828) (lf 136351925076026) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1099005867797004484) (lf 1022435874480783408) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 81605370723237347941498886) (lf 3391835) (lf 8191147092427720228900) (lf 81605370723237347941498886)) (node (lf 846773498580074636) (lf 864777995511398430) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 51132727140365) (lf 119861129461846) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315497005) (lf 1022439174357893188) (lf 7315497005) (lf 7315497005))) (node (node (lf 963857191810515078) (lf 927828393717252126) (lf 7969876248729490063420) (lf 963857191810515078)) (node (lf 9002857884217955877012) (lf 9371972904725949218860) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107619411) (lf 1022425976594284558) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 7231952416195958210572) (lf 2023543) (lf 2023543))) (node (node (lf 1288081172555022350) (lf 102263507337270) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 106115557138605) (lf 1026919677798547508) (lf 106115557138605) (lf 106115557138605)) (node (lf 52233044189267) (lf 1022413883174158368) (lf 52233044189267) (lf 52233044189267)) (node (lf 3514795) (lf 972881982646845454) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598033) (lf 3440955) (lf 7969876227838769135638) (lf 598033)) (node (lf 7046766629) (lf 1035945571099918422) (lf 7046766629) (lf 7046766629)) (node (lf 8486430125394151096454) (lf 119859653066816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 1022431476971077688) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5436088337) (lf 3539303) (lf 6936804525309719674918) (lf 5436088337)) (node (lf 11215908654132681310224) (lf 139648580960286) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 990904631520952460) (lf 9150621013826612281444) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040730801) (lf 1130525566220091472) (lf 16040730801) (lf 16040730801))) (node (node (lf 10805780629) (lf 918828890909671468) (lf 990906279982235728) (lf 10805780629)) (node (lf 94298575369917379513745432) (lf 963875879145439278) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 102762974726248130400632852) (lf 1022407285298987028) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 5534689832924518449166) (lf 2039929) (lf 2039929))) (node (node (lf 105014031999119) (lf 139646903238710) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738222010417) (lf 1144016568389681206) (lf 35738222010417) (lf 35738222010417)) (node (lf 6241820749) (lf 1130524463487221792) (lf 6241820749) (lf 6241820749)) (node (lf 3244303) (lf 7674521155976508391444) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384601) (lf 3211591) (lf 8191147090228696973344) (lf 1384601)) (node (lf 3154485291) (lf 17046683653) (lf 3154485291) (lf 3154485291)) (node (lf 14027399367) (lf 9371909871923351961676) (lf 14027399367) (lf 14027399367)) (node (lf 15638241449) (lf 936852083230507068) (lf 15638241449) (lf 15638241449))) (node (node (lf 10134659219) (lf 3424627) (lf 8117459196424061763622) (lf 10134659219)) (node (lf 12550840499) (lf 9371756731943835041836) (lf 12550840499) (lf 12550840499)) (node (lf 131405666967751) (lf 138001461116940) (lf 131405666967751) (lf 131405666967751)) (node (lf 13651122103079349665842) (lf 8117206980551277395980) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 12550660243) (lf 8925921326) (lf 12550660243) (lf 12550660243)) (node (lf 1116998273120665752) (lf 1144034160575987758) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 135804653084887) (lf 1022438071625023508) (lf 135804653084887) (lf 135804653084887)) (node (lf 9187586568371679461560) (lf 6051252710184853962766) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12953329809) (lf 1144016568994218042) (lf 12953329809) (lf 12953329809)) (node (lf 106115557171377) (lf 15435874358) (lf 106115557171377) (lf 106115557171377)) (node (lf 122610245099679) (lf 1130517866685792292) (lf 122610245099679) (lf 122610245099679)) (node (lf 3490079) (lf 8117360107336654782484) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155653) (lf 3277089) (lf 855787293226008596) (lf 155653)) (node (lf 11476967587) (lf 105562176651328) (lf 11476967587) (lf 11476967587)) (node (lf 869299194305118384) (lf 1144039658134208566) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 122609976598687) (lf 1022413883576811558) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 1006739467) (lf 3457357) (lf 7969840204539308245024) (lf 1006739467)) (node (lf 12550774955) (lf 1035953267681312868) (lf 12550774955) (lf 12550774955)) (node (lf 15638012101) (lf 125358016593996) (lf 15638012101) (lf 15638012101)) (node (lf 9150634525732254580904) (lf 1130522266342981692) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12013723795) (lf 3375481) (lf 8560118009296671146032) (lf 12013723795)) (node (lf 837768498751226002) (lf 7527109346167288709164) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122609439694991) (lf 1022431474018287628) (lf 122609439694991) (lf 122609439694991)) (node (lf 2007219) (lf 7231790286609372577804) (lf 2007219) (lf 2007219))) (node (node (lf 981886983952547978) (lf 112159246352430) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 172627352576042) (lf 1144039658134208558) (lf 172627352576042) (lf 172627352576042)) (node (lf 122609976631447) (lf 1130491477466808342) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056379) (lf 855771899660337166) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1204363) (lf 3440941) (lf 7969714098252183502870) (lf 1204363)) (node (lf 125905692598437) (lf 13691297868) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042086981) (lf 9371873833230728282170) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859779) (lf 1130524463889874982) (lf 1859779) (lf 1859779))) (node (node (lf 9887797121270329483268) (lf 3408215) (lf 8191291205416773091360) (lf 9887797121270329483268)) (node (lf 103915728511147) (lf 6862999530218191224862) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698537163) (lf 1026938369496236116) (lf 14698537163) (lf 14698537163)) (node (lf 1859787) (lf 138003474792540) (lf 1859787) (lf 1859787))) (node (node (lf 47832447049751) (lf 3506559) (lf 8117450199120411656248) (lf 47832447049751)) (node (lf 103915996995733) (lf 963864884029325356) (lf 103915996995733) (lf 103915996995733)) (node (lf 1513254010118275088) (lf 1130494775464869902) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 8121131061) (lf 6125057699778824273932) (lf 8121131061) (lf 8121131061))) (node (node (lf 12684796045) (lf 864790093561856052) (lf 12684796045) (lf 12684796045)) (node (lf 35738221977645) (lf 8043645206227906461748) (lf 35738221977645) (lf 35738221977645)) (node (lf 12691900403601495359512) (lf 972859989528608790) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1040449) (lf 8191147080333092323342) (lf 1040449) (lf 1040449)))) (node (node (node (lf 1105927) (lf 3408183) (lf 8117396137233185439766) (lf 1105927)) (node (lf 1035920284480454790) (lf 688133) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 56630687948871) (lf 112163071557696) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798918) (lf 1130525564072607792) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 927828394321764486) (lf 3318163) (lf 7969840206738331500580) (lf 927828394321764486)) (node (lf 11142328842871013457958) (lf 8412634118803669221406) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 121510062301387) (lf 8486529212276024311894) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523735119) (lf 1022435875957178438) (lf 8523735119) (lf 8523735119))) (node (node (lf 5972893719) (lf 1035914784774340638) (lf 8191291220809935880252) (lf 5972893719)) (node (lf 30239992635415) (lf 12080021550) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698569875) (lf 1022435872199081998) (lf 14698569875) (lf 14698569875)) (node (lf 8523800663) (lf 7231970430594467725324) (lf 8523800663) (lf 8523800663))) (node (node (lf 88521357582479) (lf 113258623778870) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115691405471) (lf 125356405981236) (lf 106115691405471) (lf 106115691405471)) (node (lf 1558297154224275530) (lf 124807321747488) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227913) (lf 8117459183229922230286) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1187975) (lf 3277117) (lf 8117504223624242528278) (lf 1187975)) (node (lf 11879653543) (lf 1035947770123173978) (lf 11879653543) (lf 11879653543)) (node (lf 4899528773) (lf 139650862661696) (lf 4899528773) (lf 4899528773)) (node (lf 13282196222757367775272) (lf 1130524465097834552) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 14026940559) (lf 3309929) (lf 855787294433968166) (lf 14026940559)) (node (lf 12953460909) (lf 981879282806931500) (lf 12953460909) (lf 12953460909)) (node (lf 61028331806791) (lf 1130481581190922252) (lf 61028331806791) (lf 61028331806791)) (node (lf 15973613744) (lf 1022439175700070488) (lf 15973613744) (lf 15973613744))) (node (node (lf 14564139161) (lf 963864887183458348) (lf 8117459212916736180292) (lf 14564139161)) (node (lf 106115288703145) (lf 981896874993221678) (lf 106115288703145) (lf 106115288703145)) (node (lf 65427317923927) (lf 1130504671472320532) (lf 65427317923927) (lf 65427317923927)) (node (lf 113643491687329514818043960) (lf 8117234003248553295886) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1318945) (lf 927843786880041018) (lf 1318945) (lf 1318945)) (node (lf 4362575905) (lf 13690830902) (lf 4362575905) (lf 4362575905)) (node (lf 69825364451415) (lf 1022418281489170468) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227925) (lf 855771900062990356) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 286739) (lf 3195173) (lf 8191201126827155750932) (lf 286739)) (node (lf 12013887651) (lf 12886007872) (lf 12013887651) (lf 12013887651)) (node (lf 869298094524989600) (lf 105565599039546) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1004422578034032798) (lf 1022420480646676518) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 13624254603) (lf 3490127) (lf 891817190561988640) (lf 13624254603)) (node (lf 837764100167843978) (lf 1144040758115811430) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1663051) (lf 9150621000632472748108) (lf 1663051) (lf 1663051)) (node (lf 892971) (lf 1022439173821022268) (lf 892971) (lf 892971))) (node (node (lf 1220629) (lf 3375485) (lf 8117414165925346115632) (lf 1220629)) (node (lf 29140480991253) (lf 102266124582956) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092566125297862) (lf 1022438071088152588) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023603) (lf 855766401967898636) (lf 2023603) (lf 2023603))) (node (node (lf 1810593) (lf 117656804573230) (lf 1810593) (lf 1810593)) (node (lf 12819341499) (lf 981883680853508148) (lf 12819341499) (lf 12819341499)) (node (lf 135804653068439) (lf 1130494776001740822) (lf 135804653068439) (lf 135804653068439)) (node (lf 761917) (lf 6125057700878335901710) (lf 761917) (lf 761917)))) (node (node (node (lf 1597587) (lf 3408175) (lf 6789149499130388987926) (lf 1597587)) (node (lf 8412526037914533249156) (lf 1144026464464650316) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943860034904068) (lf 8412679170193105797178) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 59930430971941) (lf 846773493613166640) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 13758734477) (lf 3178841) (lf 6789149506826970382372) (lf 13758734477)) (node (lf 97318390243469) (lf 9371756724247253647390) (lf 97318390243469) (lf 97318390243469)) (node (lf 8043708269824413548682) (lf 15301640276) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1663147) (lf 1130512371275055172) (lf 1663147) (lf 1663147))) (node (node (lf 84023517546408279848181766) (lf 112159112134663) (lf 882809993186279484) (lf 84023517546408279848181766)) (node (lf 134702591025317) (lf 9150548925446248644652) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027448465) (lf 846754801915494414) (lf 14027448465) (lf 14027448465)) (node (lf 7852564565) (lf 6936723446222775697420) (lf 7852564565) (lf 7852564565))) (node (node (lf 1302559) (lf 12080701492) (lf 1302559) (lf 1302559)) (node (lf 11658630518499585720364) (lf 112162266251316) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 136354006221000) (lf 1022439171270885398) (lf 136354006221000) (lf 136354006221000)) (node (lf 3195139) (lf 8191183109130111352846) (lf 3195139) (lf 3195139)))) (node (node (node (lf 581639) (lf 3211577) (lf 8117414151631694954518) (lf 581639)) (node (lf 1384489) (lf 126452763508820) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768226848774) (lf 9150512907644345892928) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407277777063) (lf 1130506872911527992) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 2214731791) (lf 3457381) (lf 990896382632755236) (lf 2214731791)) (node (lf 1450033) (lf 10603888670) (lf 1450033) (lf 1450033)) (node (lf 121510062301381) (lf 139652607492186) (lf 121510062301381) (lf 121510062301381)) (node (lf 2089199) (lf 1022439174492110918) (lf 2089199) (lf 2089199))) (node (node (lf 3825475609) (lf 810742499852582956) (lf 8560280145480326545468) (lf 3825475609)) (node (lf 11437512781245968597014) (lf 442414) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 51132995625029) (lf 999877189246369806) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 882809989965053964) (lf 7986667575) (lf 7986667575))) (node (node (lf 122608365609119) (lf 442375) (lf 122608365609119) (lf 122608365609119)) (node (lf 105565935583390) (lf 9371972909123995729972) (lf 105565935583390) (lf 105565935583390)) (node (lf 14967070931) (lf 1022425977802244128) (lf 14967070931) (lf 14967070931)) (node (lf 3195149) (lf 8117540248023215046670) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1187973) (lf 3178821) (lf 6125057710773940551712) (lf 1187973)) (node (lf 12416524453) (lf 15435874309) (lf 12416524453) (lf 12416524453)) (node (lf 5436416069) (lf 113263388508236) (lf 5436416069) (lf 5436416069)) (node (lf 16712016103) (lf 138001461510204) (lf 16712016103) (lf 16712016103))) (node (node (lf 11879587985) (lf 3457387) (lf 8560136018197622521894) (lf 11879587985)) (node (lf 864788446778294416) (lf 7084360466799689891884) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 52232104501263) (lf 1022407284762116108) (lf 52232104501263) (lf 52232104501263)) (node (lf 958515) (lf 1044959922884509788) (lf 958515) (lf 958515))) (node (node (lf 1532063) (lf 1026915281966759980) (lf 8117504250012521594950) (lf 1532063)) (node (lf 136901614280857) (lf 13825065006) (lf 136901614280857) (lf 136901614280857)) (node (lf 52232641372183) (lf 138001461182484) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905641238745) (lf 6493929531958414721038) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1297071879269629976) (lf 12483338298) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 4362477601) (lf 13825065014) (lf 4362477601) (lf 4362477601)) (node (lf 69825364451359) (lf 1130506871569350692) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162391) (lf 8117288049742616723476) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 990896381559013396) (lf 1138821)) (node (lf 55528894341157) (lf 1035933476472012864) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 918836584202731578) (lf 14161584323) (lf 14161584323)) (node (lf 9371950412022486253726) (lf 1022424878693253158) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1400971) (lf 3260753) (lf 999903581619077152) (lf 1400971)) (node (lf 33538393350181) (lf 774706000413687838) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107553867) (lf 117661569302606) (lf 6107553867) (lf 6107553867)) (node (lf 811083) (lf 107764891017284) (lf 811083) (lf 811083))) (node (node (lf 10182981059645284720644) (lf 3473789) (lf 8560280138883256778800) (lf 10182981059645284720644)) (node (lf 33538661720085) (lf 8043645201829859950636) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781650092566125265038) (lf 1044959917515800588) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1859795) (lf 8191029985643268849676) (lf 1859795) (lf 1859795))) (node (node (lf 1548429) (lf 125353386082350) (lf 1548429) (lf 1548429)) (node (lf 9224227824150620029098) (lf 7527109350565335220276) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076798002144061571222) (lf 1022420479572934678) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310257855) (lf 7305649321597894688782) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 106501) (lf 3211569) (lf 8117315072439892623382) (lf 106501)) (node (lf 30239724216359) (lf 981897977524863054) (lf 30239724216359) (lf 30239724216359)) (node (lf 918844288368394372) (lf 9150566947541339553850) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076771388835266596) (lf 1022425978875985968) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 43433863667727) (lf 3293529) (lf 6936768495413189017636) (lf 43433863667727)) (node (lf 792728653582860428) (lf 102265185058846) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 51132458688525) (lf 1144039658134208596) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315693613) (lf 1130522266879852612) (lf 7315693613) (lf 7315693613))) (node (node (lf 7895918115861830975622) (lf 810734803271188510) (lf 990896384243367996) (lf 7895918115861830975622)) (node (lf 9002857885867424759972) (lf 126455380754476) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 138001461133326) (lf 1728595) (lf 1728595)) (node (lf 16712114357) (lf 8117360102938608271372) (lf 16712114357) (lf 16712114357))) (node (node (lf 52228882882575) (lf 1035926879402246196) (lf 52228882882575) (lf 52228882882575)) (node (lf 103916399665325) (lf 963869282075836468) (lf 103916399665325) (lf 103916399665325)) (node (lf 1117012018962432152) (lf 1130493677161185312) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3326211) (lf 8191201123528620867598) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1630343) (lf 3326265) (lf 999903580947988502) (lf 1630343)) (node (lf 7046766631) (lf 981902375571374166) (lf 7046766631) (lf 7046766631)) (node (lf 127007486173379) (lf 1035933474257272896) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870068535266394278) (lf 1130511270958104632) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288473613) (lf 3408231) (lf 6936768496512700645414) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 125354929586206) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 990906280989769924) (lf 136354877866086) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 17114718415) (lf 1130522267685158992) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805780631) (lf 837764097751072812) (lf 972886383914582086) (lf 10805780631)) (node (lf 66524279136309) (lf 1026922976333217838) (lf 66524279136309) (lf 66524279136309)) (node (lf 48933972254741) (lf 1022399588717477908) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783975) (lf 8191291194421656813580) (lf 17114783975) (lf 17114783975))) (node (node (lf 12819095695) (lf 126452763508790) (lf 12819095695) (lf 12819095695)) (node (lf 139650863194270) (lf 981886979388424246) (lf 139650863194270) (lf 139650863194270)) (node (lf 51133398294605) (lf 1022435873407041568) (lf 51133398294605) (lf 51133398294605)) (node (lf 3326221) (lf 5903633724897170210836) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1253521) (lf 3293509) (lf 6936768493214165762080) (lf 1253521)) (node (lf 15637881001) (lf 16644087928) (lf 15637881001) (lf 15637881001)) (node (lf 7047094345) (lf 13690896460) (lf 7047094345) (lf 7047094345)) (node (lf 136904835915945) (lf 891816086956720188) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1543675923) (lf 3482023) (lf 990896382766972966) (lf 1543675923)) (node (lf 3959873587) (lf 7896017206044386557996) (lf 3959873587) (lf 3959873587)) (node (lf 114912858300615) (lf 1130504670935449612) (lf 114912858300615) (lf 114912858300615)) (node (lf 811091) (lf 6124958620587021942796) (lf 811091) (lf 811091))) (node (node (lf 1532043) (lf 1144008872412823596) (lf 8191345275000580702288) (lf 1532043)) (node (lf 1116998273120764072) (lf 14362001454) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 119311441748167) (lf 1130512368053829652) (lf 119311441748167) (lf 119311441748167)) (node (lf 1121531563521933528) (lf 7305586271203111387150) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12953329823) (lf 1026922978682372154) (lf 12953329823) (lf 12953329823)) (node (lf 106115691389105) (lf 14362001462) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825364353055) (lf 1022425978070679588) (lf 69825364353055) (lf 69825364353055)) (node (lf 3293463) (lf 855775198597922836) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 6493974572352735019030) (lf 1138823)) (node (lf 99517413499043) (lf 927853682484691020) (lf 99517413499043) (lf 99517413499043)) (node (lf 8338874188302428700867) (lf 9150503897146556252218) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811075) (lf 1130517866820010022) (lf 811075) (lf 811075))) (node (node (lf 9887652990688889487364) (lf 3424597) (lf 8191237162221244547104) (lf 9887652990688889487364)) (node (lf 90673421238059478307651620) (lf 8043555122140730982430) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980291) (lf 136353267253326) (lf 13758980291) (lf 13758980291)) (node (lf 1958115) (lf 138002669486160) (lf 1958115) (lf 1958115))) (node (node (lf 810731505810817156) (lf 3383707) (lf 882809992917844024) (lf 810731505810817156)) (node (lf 103916265447603) (lf 112161729380396) (lf 103916265447603) (lf 103916265447603)) (node (lf 12396576851988690042896) (lf 1022405085873045518) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007157) (lf 7674566187574735667212) (lf 2007157) (lf 2007157))) (node (node (lf 14832378005) (lf 98964972421172) (lf 14832378005) (lf 14832378005)) (node (lf 4362575931) (lf 102266661453876) (lf 4362575931) (lf 4362575931)) (node (lf 1777753) (lf 1022425977131155478) (lf 1777753) (lf 1777753)) (node (lf 1148555360443547838) (lf 8191102044336818536462) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1155205) (lf 3375413) (lf 8117360108436166410262) (lf 1155205)) (node (lf 88858040197222780681601030) (lf 1144027564110495822) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026932878649892996) (lf 139650460008506) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1099005867797004452) (lf 1130522265537675312) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 113810124972175) (lf 3440987) (lf 6936804524210208047140) (lf 113810124972175)) (node (lf 26941189316623) (lf 8043645194133278556190) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132458639373) (lf 125358687682646) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 1130525565414785092) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 981871589245796382) (lf 8117450201319434911804) (lf 1253401)) (node (lf 9002857885867424645268) (lf 9371981911925203976236) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698602707) (lf 1130512367651176462) (lf 14698602707) (lf 14698602707)) (node (lf 8121147495) (lf 7674674273965792755724) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805829783) (lf 102263641554998) (lf 10805829783) (lf 10805829783)) (node (lf 12953559221) (lf 117659824472116) (lf 12953559221) (lf 12953559221)) (node (lf 12765570287955625001034) (lf 1022418281220735008) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3547567) (lf 990896381156360206) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598041) (lf 3473723) (lf 8117450180428713984022) (lf 598041)) (node (lf 3825606697) (lf 1144031962157006934) (lf 3825606697) (lf 3825606697)) (node (lf 8486466154191170060422) (lf 8486484164185122619456) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273498697) (lf 1130517868027969592) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5436219409) (lf 3178857) (lf 855785095410679846) (lf 5436219409)) (node (lf 11215908654132547092496) (lf 810742494416715820) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 990906280989720716) (lf 9371981942711529554020) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 15638077617) (lf 1044959922079203408) (lf 15638077617) (lf 15638077617))) (node (node (lf 12416393365) (lf 918828891043889196) (lf 990910678028746840) (lf 12416393365)) (node (lf 94300641436780481776877592) (lf 981890277923356718) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 102762974726246480931749908) (lf 1022408384810631188) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121032793) (lf 5903624714399380570126) (lf 8121032793) (lf 8121032793))) (node (node (lf 122606218043535) (lf 139647037456438) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738222010401) (lf 981890277923356726) (lf 35738222010401) (lf 35738222010401)) (node (lf 14832853197) (lf 1022439171941974048) (lf 14832853197) (lf 14832853197)) (node (lf 3293455) (lf 7969669061156398088212) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1646745) (lf 3227975) (lf 6936804522011184791584) (lf 1646745)) (node (lf 3959791659) (lf 17046741118) (lf 3959791659) (lf 3959791659)) (node (lf 14564270279) (lf 119860458373196) (lf 14564270279) (lf 14564270279)) (node (lf 136904835899593) (lf 1022431477239513148) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1220755) (lf 3473779) (lf 8191345251910836518950) (lf 1220755)) (node (lf 12148170915) (lf 837764092583657516) (lf 12148170915) (lf 12148170915)) (node (lf 114912858267791) (lf 1022424876948422668) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023669) (lf 5534689831825006821388) (lf 2023669) (lf 2023669))) (node (node (lf 12550660235) (lf 102263507337262) (lf 12550660235) (lf 12550660235)) (node (lf 9150449853405299277976) (lf 15301640238) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 122610110881943) (lf 1022439171136667668) (lf 122610110881943) (lf 122610110881943)) (node (lf 1121531562716496056) (lf 6125039686479826386958) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 864779649745617040) (lf 918839886025949248) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115557171361) (lf 16643981366) (lf 106115557171361) (lf 106115557171361)) (node (lf 140202699612367) (lf 1022435873675477028) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522847) (lf 855785094202720276) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155655) (lf 3293473) (lf 7231970434992514236436) (lf 155655)) (node (lf 12013838499) (lf 963875882433953856) (lf 12013838499) (lf 12013838499)) (node (lf 869299194305118368) (lf 1117019159478976566) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 140202699579551) (lf 1130500274633703462) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 9597722763) (lf 3490125) (lf 8117414157129253093408) (lf 9597722763)) (node (lf 11611234443) (lf 1144039658604183652) (lf 11611234443) (lf 11611234443)) (node (lf 14564335817) (lf 126457528238156) (lf 14564335817) (lf 14564335817)) (node (lf 909421) (lf 990895278759051324) (lf 909421) (lf 909421))) (node (node (lf 14161207443) (lf 3449251) (lf 855787295105056816) (lf 14161207443)) (node (lf 1482805) (lf 837764094328520748) (lf 1482805) (lf 1482805)) (node (lf 131406606491847) (lf 1130517865075179532) (lf 131406606491847) (lf 131406606491847)) (node (lf 2056439) (lf 8191020978444014092300) (lf 2056439) (lf 2056439))) (node (node (lf 1319061) (lf 113258757996590) (lf 1319061) (lf 1319061)) (node (lf 1414163272303001642) (lf 1144050653250650158) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 118211661586583) (lf 1022407285433204758) (lf 118211661586583) (lf 118211661586583)) (node (lf 958525) (lf 7674566188674247294990) (lf 958525) (lf 958525)))) (node (node (node (lf 1335435) (lf 3457325) (lf 8117288050842128351254) (lf 1335435)) (node (lf 125906229502117) (lf 13691314252) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 12482936890) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859747) (lf 1130525563401519142) (lf 1859747) (lf 1859747))) (node (node (lf 13758472331) (lf 3424599) (lf 8117540257918819696672) (lf 13758472331)) (node (lf 97318390292621) (lf 7084360459103108497438) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893197963) (lf 1035945568885194836) (lf 13893197963) (lf 13893197963)) (node (lf 1859755) (lf 138003609010270) (lf 1859755) (lf 1859755))) (node (node (lf 84022336846697872777953286) (lf 3539327) (lf 8117504242315940200504) (lf 84022336846697872777953286)) (node (lf 99517816152213) (lf 11543412780) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027448525) (lf 1022413881966198798) (lf 14027448525) (lf 14027448525)) (node (lf 958565) (lf 855774098549407756) (lf 958565) (lf 958565))) (node (node (lf 14832279693) (lf 927840488210939956) (lf 14832279693) (lf 14832279693)) (node (lf 4362575925) (lf 105565196386356) (lf 4362575925) (lf 4362575925)) (node (lf 12691900403601361141784) (lf 1022435872735952918) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 991297) (lf 6936804512115580141582) (lf 991297) (lf 991297)))) (node (node (node (lf 122887) (lf 3424567) (lf 8191183113528157863958) (lf 122887)) (node (lf 1035920284480454790) (lf 1089620) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98530627489893313900199942) (lf 9371864829330008408128) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 1044959919931719728) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 927828394254614662) (lf 3514795) (lf 8117414159328276348964) (lf 927828394254614662)) (node (lf 11142328842871013457934) (lf 9371864810638310735902) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 114912724082829) (lf 125358956118106) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735087) (lf 1130522267014070342) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214797333) (lf 1144001175697211422) (lf 8117540273311982485564) (lf 2214797333)) (node (lf 65424633159703) (lf 102258474139694) (lf 65424633159703) (lf 65424633159703)) (node (lf 981902380672499858) (lf 1130522263255973902) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8523800631) (lf 7674692288364302270476) (lf 8523800631) (lf 8523800631))) (node (node (lf 105014166282391) (lf 113258757996598) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200686117051) (lf 126455917625396) (lf 140200686117051) (lf 140200686117051)) (node (lf 122610379350227) (lf 138001461280800) (lf 122610379350227) (lf 122610379350227)) (node (lf 3260681) (lf 8191246159524894654478) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1253511) (lf 3309885) (lf 8191291199919214952470) (lf 1253511)) (node (lf 12416524455) (lf 1144034161180262490) (lf 12416524455) (lf 12416524455)) (node (lf 5436416071) (lf 8486529200181396406336) (lf 5436416071) (lf 5436416071)) (node (lf 13282196222757233557544) (lf 1130525564609478712) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 10805715085) (lf 3342697) (lf 7305757421183091310630) (lf 10805715085)) (node (lf 11879686289) (lf 11543101484) (lf 11879686289) (lf 11879686289)) (node (lf 44535523106831) (lf 1022398488668962828) (lf 44535523106831) (lf 44535523106831)) (node (lf 15570960560) (lf 1044959922616074328) (lf 15570960560) (lf 15570960560))) (node (node (lf 7969822190145161576596) (lf 11543814188) (lf 8117504248913009967172) (lf 7969822190145161576596)) (node (lf 106115288703129) (lf 13690830894) (lf 106115288703129) (lf 106115288703129)) (node (lf 52232775720983) (lf 846758100450377748) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905775456473) (lf 8191020979543525720078) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 35736342749201) (lf 102263507550266) (lf 35736342749201) (lf 35736342749201)) (node (lf 35737953509409) (lf 1035940071326974006) (lf 35737953509409) (lf 35737953509409)) (node (lf 52232909938719) (lf 1130504672546062372) (lf 52232909938719) (lf 52232909938719)) (node (lf 3277077) (lf 7231844334202947633172) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548883) (lf 3260709) (lf 882809990501924884) (lf 548883)) (node (lf 8338730055520019054755) (lf 1026926277083037760) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 8412580091001303466042) (lf 4765294659) (lf 4765294659)) (node (lf 1144036915530088606) (lf 1130506871703568422) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 1171595) (lf 3178833) (lf 936853186835775520) (lf 1171595)) (node (lf 1417261) (lf 1144040758250029158) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 9371981929517390020684) (lf 5302231115) (lf 5302231115)) (node (lf 909411) (lf 1044938474623098940) (lf 909411) (lf 909411))) (node (node (lf 46732801155093) (lf 3391869) (lf 8191201142220318539824) (lf 46732801155093)) (node (lf 33538930286629) (lf 8412553061706957799468) (lf 33538930286629) (lf 33538930286629)) (node (lf 8191291231262545068174) (lf 1130524462145044492) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056419) (lf 7674521151578461880332) (lf 2056419) (lf 2056419))) (node (node (lf 1220749) (lf 1089582) (lf 1220749) (lf 1220749)) (node (lf 12685107371) (lf 12080037940) (lf 12685107371) (lf 12685107371)) (node (lf 135804116066455) (lf 1022413882503069718) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711431637323710524) (lf 6789140487533087719438) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 1597603) (lf 3440943) (lf 6936723451720333836310) (lf 1597603)) (node (lf 8412526040113556504708) (lf 1144026464598868044) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713432342723) (lf 9150548933142830039098) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731139018789) (lf 1022420481317765168) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7527046280383705464964) (lf 3211609) (lf 6936723459416915230756) (lf 7527046280383705464964)) (node (lf 103915728511117) (lf 10603642910) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679437) (lf 15435874388) (lf 1679437) (lf 1679437)) (node (lf 1126030763894587562) (lf 1022431477776384068) (lf 1126030763894587562) (lf 1126030763894587562))) (node (node (lf 118207768879251) (lf 774706006252159006) (lf 891817192441036860) (lf 118207768879251)) (node (lf 134702591025301) (lf 119858310889516) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027432137) (lf 1022420479036063758) (lf 14027432137) (lf 14027432137)) (node (lf 7852564533) (lf 855775198061051916) (lf 7852564533) (lf 7852564533))) (node (node (lf 18144022421519) (lf 1026919680013271092) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557187765) (lf 9371864822732938641460) (lf 106115557187765) (lf 106115557187765)) (node (lf 119311374549144) (lf 1130525562327777302) (lf 119311374549144) (lf 119311374549144)) (node (lf 3227907) (lf 855787292823355406) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1171591) (lf 3227961) (lf 8191201127926667378710) (lf 1171591)) (node (lf 2751782949) (lf 126452897726548) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821735768159698950) (lf 963875879145603136) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805324288167) (lf 104465953480760) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3288473615) (lf 3506533) (lf 8117450188125295378468) (lf 3288473615)) (node (lf 35737416622125) (lf 1026907583170641950) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724033677) (lf 126459138850916) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958095) (lf 1130525565549002822) (lf 1958095) (lf 1958095))) (node (node (lf 5972959257) (lf 810742499986800684) (lf 972885284402954308) (lf 5972959257)) (node (lf 11437512780695877238806) (lf 102260219002926) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 51132995624981) (lf 1022439170734014478) (lf 51132995624981) (lf 51132995624981)) (node (lf 17114800375) (lf 972881982512627724) (lf 17114800375) (lf 17114800375))) (node (node (lf 10671546511) (lf 1105974) (lf 10671546511) (lf 10671546511)) (node (lf 139650863194298) (lf 9371981916323250487348) (lf 139650863194298) (lf 139650863194298)) (node (lf 14967070923) (lf 1130512368859136032) (lf 14967070923) (lf 14967070923)) (node (lf 3244301) (lf 8191327224318187470862) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1253509) (lf 3195205) (lf 8117306070738196004896) (lf 1253509)) (node (lf 15637749925) (lf 15436128358) (lf 15637749925) (lf 15637749925)) (node (lf 5973286981) (lf 9371873843126332932172) (lf 5973286981) (lf 5973286981)) (node (lf 15638257865) (lf 882808887701962812) (lf 15638257865) (lf 15638257865))) (node (node (lf 14027071633) (lf 3506539) (lf 882809991709884454) (lf 14027071633)) (node (lf 1466419) (lf 7527082324569524437036) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 1022408384273760268) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974947) (lf 1044959923018727518) (lf 974947) (lf 974947))) (node (node (lf 1794207) (lf 1035922481221517356) (lf 8191327255104513048646) (lf 1794207)) (node (lf 136902151184553) (lf 1144027563506122798) (lf 136902151184553) (lf 136902151184553)) (node (lf 103367511432038939215151174) (lf 1022424877485293588) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905641238713) (lf 6789077437138304417806) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1297071879269629968) (lf 12482723847) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 106115691421881) (lf 688182) (lf 106115691421881) (lf 106115691421881)) (node (lf 69825364418639) (lf 138001461313572) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211543) (lf 8191075026037589147668) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 999903580813770772) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 1144019867394883648) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 8043699252721969889338) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 1022425978204897318) (lf 1859683) (lf 1859683))) (node (node (lf 1663115) (lf 3293521) (lf 7674728328156437577760) (lf 1663115)) (node (lf 26941055082509) (lf 6641602572536254922782) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107521091) (lf 119860592590926) (lf 6107521091) (lf 6107521091)) (node (lf 811051) (lf 124807724646468) (lf 811051) (lf 811051))) (node (node (lf 10268876947) (lf 3506557) (lf 855787295641927736) (lf 10268876947)) (node (lf 93091568025198314593337380) (lf 105564659515436) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8781650092016033906830) (lf 1022398488803180558) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1859763) (lf 6051252709085342334988) (lf 1859763) (lf 1859763))) (node (node (lf 1810573) (lf 136348502523950) (lf 1810573) (lf 1810573)) (node (lf 1548349) (lf 7600896326860307644468) (lf 1548349) (lf 1548349)) (node (lf 9076770979996205891734) (lf 1130506870629826582) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140203773386943) (lf 6789149494732342476814) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 172037) (lf 3244337) (lf 8191102048734865047574) (lf 172037)) (node (lf 56628003282983) (lf 13825531982) (lf 56628003282983) (lf 56628003282983)) (node (lf 8412634141899923931268) (lf 125356808634426) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134705812644005) (lf 1130512369932877872) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 81604190059559036492267526) (lf 3342681) (lf 855780697229885476) (lf 81604190059559036492267526)) (node (lf 846773498580123788) (lf 8412553054010376405022) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 51132727140421) (lf 1144040757645852756) (lf 51132727140421) (lf 51132727140421)) (node (lf 893005) (lf 1022438074846249028) (lf 893005) (lf 893005))) (node (node (lf 963853893275631750) (lf 86870344515614) (lf 999903583498125372) (lf 963853893275631750)) (node (lf 9002857885867424759956) (lf 136350985551916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 1022424877082640398) (lf 5839167571) (lf 5839167571)) (node (lf 16443547829) (lf 8191147079233580695564) (lf 16443547829) (lf 16443547829))) (node (node (lf 1288081172622204950) (lf 1144013270325116980) (lf 1288081172622204950) (lf 1288081172622204950)) (node (lf 12685107381) (lf 981883680853753908) (lf 12685107381) (lf 12685107381)) (node (lf 136354006106264) (lf 1022408385615937568) (lf 136354006106264) (lf 136354006106264)) (node (lf 3416479) (lf 891817189354029070) (lf 3416479) (lf 3416479)))) (node (node (node (lf 204817) (lf 3359035) (lf 1044939577221775382) (lf 204817)) (node (lf 3288670245) (lf 14362402902) (lf 3288670245) (lf 3288670245)) (node (lf 127008023109831) (lf 8043744292016778559552) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870067985174806694) (lf 1022425979412856888) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5435957261) (lf 3424615) (lf 855780697364103206) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 126454441230366) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 936861435992506508) (lf 139653412798566) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040927441) (lf 1022438075651555408) (lf 16040927441) (lf 16040927441))) (node (node (lf 12416393367) (lf 864785695381127212) (lf 990900782424096838) (lf 12416393367)) (node (lf 35737953558553) (lf 1116994970222805038) (lf 35737953558553) (lf 35737953558553)) (node (lf 51132995510293) (lf 1022405086275698708) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114783959) (lf 8191345237617185357836) (lf 17114783959) (lf 17114783959))) (node (node (lf 14966579343) (lf 126452897726518) (lf 14966579343) (lf 14966579343)) (node (lf 139650796044446) (lf 12482723894) (lf 139650796044446) (lf 139650796044446)) (node (lf 6241869909) (lf 1130522264463933472) (lf 6241869909) (lf 6241869909)) (node (lf 3162383) (lf 6789077440436839301140) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1384593) (lf 3342661) (lf 855780696961450016) (lf 1384593)) (node (lf 8560118009301034123428) (lf 16643981319) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047159881) (lf 1144026463994544204) (lf 7047159881) (lf 7047159881)) (node (lf 16712016101) (lf 1022425979681292348) (lf 16712016101) (lf 16712016101))) (node (node (lf 3422724115) (lf 3359091) (lf 1044939578295517222) (lf 3422724115)) (node (lf 3691405347) (lf 8043591158634331406380) (lf 3691405347) (lf 3691405347)) (node (lf 122609573945547) (lf 846753702403866636) (lf 122609573945547) (lf 122609573945547)) (node (lf 811059) (lf 6493893502061884063756) (lf 811059) (lf 811059))) (node (node (lf 1794187) (lf 98964972404782) (lf 8191345279398627213400) (lf 1794187)) (node (lf 1116998273120764056) (lf 14630469678) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 119311441748119) (lf 1130517865612050452) (lf 119311441748119) (lf 119311441748119)) (node (lf 1121531563521933496) (lf 8117243010447808053262) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 106113677910169) (lf 1035930177937129530) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691389089) (lf 14630469686) (lf 106115691389089) (lf 106115691389089)) (node (lf 122610245099727) (lf 1130512369127571492) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326231) (lf 8117315071340380995604) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204359) (lf 3260715) (lf 6789122477532624715798) (lf 1204359)) (node (lf 125905692565667) (lf 112159112200268) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 9371864826031473524794) (lf 1613893) (lf 1613893)) (node (lf 811043) (lf 1022435873809694758) (lf 811043) (lf 811043))) (node (node (lf 9887797105876965343236) (lf 3473749) (lf 7969885240535582031904) (lf 9887797105876965343236)) (node (lf 90673421238059478307651596) (lf 94568603549726) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698520779) (lf 139651802185806) (lf 14698520779) (lf 14698520779)) (node (lf 2056431) (lf 118760007295064) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 3408255) (lf 990896383974932536) (lf 1237015)) (node (lf 101716973740197) (lf 9371864818334892130348) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396576851988690042896) (lf 1130491476929937422) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 991349) (lf 7969714092754625363980) (lf 991349) (lf 991349))) (node (node (lf 12684894349) (lf 837768495663366196) (lf 12684894349) (lf 12684894349)) (node (lf 33539064504365) (lf 9150422829054728552500) (lf 33539064504365) (lf 33539064504365)) (node (lf 66526426882133) (lf 1130512368188047382) (lf 66526426882133) (lf 66526426882133)) (node (lf 1148555359906676926) (lf 6936768483318561112078) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1220741) (lf 3424565) (lf 8191147084731138834454) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 117656804573268) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 9371972912422530613306) (lf 1630279) (lf 1630279)) (node (lf 1044961022799544484) (lf 1022438073504071728) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 711647915559436422) (lf 3473755) (lf 855785095276462116) (lf 711647915559436422)) (node (lf 25841409253391) (lf 105563719991326) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947140) (lf 126458199326806) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735143) (lf 1044959921273897028) (lf 8523735143) (lf 8523735143))) (node (node (lf 1677910037) (lf 10604306462) (lf 8191237177614407335996) (lf 1677910037)) (node (lf 31339772796967) (lf 9372062976718496792620) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134467) (lf 1022431474152505358) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 8117396131735627300876) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805829775) (lf 105562042269750) (lf 10805829775) (lf 10805829775)) (node (lf 12953559213) (lf 9150548929844295155764) (lf 12953559213) (lf 12953559213)) (node (lf 1558297154291458130) (lf 1130504672277626912) (lf 1558297154291458130) (lf 1558297154291458130)) (node (lf 3383707) (lf 999903580411117582) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598057) (lf 3506491) (lf 8117459187627968741398) (lf 598057)) (node (lf 7046832169) (lf 14630821978) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489772093574) (lf 125357211287616) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500738633) (lf 972878681226281016) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9731956877) (lf 3211625) (lf 7231952430489609371686) (lf 9731956877)) (node (lf 106114751766697) (lf 837764092583591980) (lf 106114751766697) (lf 106114751766697)) (node (lf 1695823) (lf 9372063008604333998182) (lf 1695823) (lf 1695823)) (node (lf 15973810384) (lf 990910671921840216) (lf 15973810384) (lf 15973810384))) (node (node (lf 14563877013) (lf 927836090164428844) (lf 999917877283504216) (lf 14563877013)) (node (lf 94300641405253634983526424) (lf 12885426222) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1761367) (lf 1022413882368851988) (lf 1761367) (lf 1761367)) (node (lf 8121032761) (lf 6051198666989325418510) (lf 8121032761) (lf 8121032761))) (node (node (lf 122608365592727) (lf 864793391962521658) (lf 122608365592727) (lf 122608365592727)) (node (lf 4362575929) (lf 12885426230) (lf 4362575929) (lf 4362575929)) (node (lf 14832845004) (lf 1130525562998865952) (lf 14832845004) (lf 14832845004)) (node (lf 3326223) (lf 8191029990041315360788) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1646761) (lf 3260743) (lf 8117396142730743578656) (lf 1646761)) (node (lf 3959808043) (lf 17046683655) (lf 3959808043) (lf 3959808043)) (node (lf 15638012103) (lf 8412697194487219961932) (lf 15638012103) (lf 15638012103)) (node (lf 136904835899561) (lf 1130517868296405052) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12013707411) (lf 3506547) (lf 8560280133385698639910) (lf 12013707411)) (node (lf 12148170899) (lf 11543167020) (lf 12148170899) (lf 12148170899)) (node (lf 131406606508239) (lf 1130511268005314572) (lf 131406606508239) (lf 131406606508239)) (node (lf 2056437) (lf 6051198665889813790732) (lf 2056437) (lf 2056437))) (node (node (lf 14698373279) (lf 102263641554990) (lf 14698373279) (lf 14698373279)) (node (lf 1531963) (lf 15435874350) (lf 1531963) (lf 1531963)) (node (lf 119311441649815) (lf 1130525562193559572) (lf 119311441649815) (lf 119311441649815)) (node (lf 1121530463204868280) (lf 6493974567954688507918) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1335331) (lf 918839886160166976) (lf 1335331) (lf 1335331)) (node (lf 106115557105825) (lf 17046683702) (lf 106115557105825) (lf 106115557105825)) (node (lf 122610245034143) (lf 1022438072698765348) (lf 122610245034143) (lf 122610245034143)) (node (lf 3178785) (lf 7231952420594004721684) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 155659) (lf 3326241) (lf 7969840197942238478356) (lf 155659)) (node (lf 11476983971) (lf 981890280943468608) (lf 11476983971) (lf 11476983971)) (node (lf 869299194305052832) (lf 1144050653250650166) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 140202699514015) (lf 1022418281623388198) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 1155211) (lf 3359055) (lf 8191201133424225517600) (lf 1155211)) (node (lf 12550758563) (lf 1144039658738401380) (lf 12550758563) (lf 12550758563)) (node (lf 15638077641) (lf 136353133035596) (lf 15638077641) (lf 15638077641)) (node (lf 893027) (lf 1022438074309378108) (lf 893027) (lf 893027))) (node (node (lf 1466515) (lf 3187075) (lf 7674692308155511570480) (lf 1466515)) (node (lf 33538661834789) (lf 7896044227642150830124) (lf 33538661834789) (lf 33538661834789)) (node (lf 122609439662223) (lf 1022435872064864268) (lf 122609439662223) (lf 122609439662223)) (node (lf 2023651) (lf 5903633720499123699724) (lf 2023651) (lf 2023651))) (node (node (lf 1319053) (lf 8926167086) (lf 1319053) (lf 1319053)) (node (lf 172627285393450) (lf 837768490630168628) (lf 172627285393450) (lf 172627285393450)) (node (lf 135804653068487) (lf 1130493676490096662) (lf 135804653068487) (lf 135804653068487)) (node (lf 893021) (lf 7969714093854136991758) (lf 893021) (lf 893021)))) (node (node (node (lf 1597579) (lf 3522861) (lf 6125057705276382412822) (lf 1597579)) (node (lf 6641602578041397330052) (lf 1035940073407561804) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 1026922976333430842) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 1044959919260631078) (lf 1876069) (lf 1876069))) (node (node (lf 11611021453) (lf 3473751) (lf 8191327234213792120864) (lf 11611021453)) (node (lf 95119232770189) (lf 8043591150937750011934) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504387) (lf 14630469716) (lf 14698504387) (lf 14698504387)) (node (lf 2056395) (lf 127558584090728) (lf 2056395) (lf 2056395))) (node (node (lf 84023517438318590189256710) (lf 3309953) (lf 8117540271112959230008) (lf 84023517438318590189256710)) (node (lf 103916265447589) (lf 1116987273641623596) (lf 103916265447589) (lf 103916265447589)) (node (lf 114912858316945) (lf 1022418280012775438) (lf 114912858316945) (lf 114912858316945)) (node (lf 958549) (lf 7969732107153134878732) (lf 958549) (lf 958549))) (node (node (lf 14832607373) (lf 963869285364187188) (lf 14832607373) (lf 14832607373)) (node (lf 4362575917) (lf 8412580087702768582708) (lf 4362575917) (lf 4362575917)) (node (lf 136903762043081) (lf 1022438071759241238) (lf 136903762043081) (lf 136903762043081)) (node (lf 211114689232960) (lf 7969822180245194080270) (lf 211114689232960) (lf 211114689232960)))) (node (node (node (lf 188423) (lf 3473719) (lf 855787293360226326) (lf 188423)) (node (lf 126455112851590) (lf 688135) (lf 126455112851590) (lf 126455112851590)) (node (lf 98531217785703672605851654) (lf 113262583201856) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563297027211302) (lf 846777891659677752) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1187857) (lf 3375461) (lf 8191201135623248773156) (lf 1187857)) (node (lf 11142328842871013425166) (lf 113260301500446) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 121509793849541) (lf 126458467762266) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449731119) (lf 1022438074980466758) (lf 7449731119) (lf 7449731119))) (node (node (lf 3825410069) (lf 94566925844524) (lf 8191327249606954909756) (lf 3825410069)) (node (lf 11437512781245968695334) (lf 112155286749230) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 51133264076883) (lf 1022438071222370318) (lf 51133264076883) (lf 51133264076883)) (node (lf 7986798679) (lf 7969840193544191967244) (lf 7986798679) (lf 7986798679))) (node (node (lf 122606352326807) (lf 117656804573238) (lf 122606352326807) (lf 122606352326807)) (node (lf 140200686117023) (lf 136351522422836) (lf 140200686117023) (lf 140200686117023)) (node (lf 14967087323) (lf 1022424878290599968) (lf 14967087323) (lf 14967087323)) (node (lf 3293449) (lf 7969930266636251168782) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1384583) (lf 3350935) (lf 8117540252421261557782) (lf 1384583)) (node (lf 15637749927) (lf 15301910628) (lf 15637749927) (lf 15637749927)) (node (lf 5973286983) (lf 9371972915721065496640) (lf 5973286983) (lf 5973286983)) (node (lf 15638257893) (lf 1044959920468590648) (lf 15638257893) (lf 15638257893))) (node (node (lf 11879456909) (lf 3359083) (lf 8117414160427787976742) (lf 11879456909)) (node (lf 12953460905) (lf 810742494550982700) (lf 12953460905) (lf 12953460905)) (node (lf 52232238784527) (lf 1022399588180606988) (lf 52232238784527) (lf 52232238784527)) (node (lf 958563) (lf 1022439175968505948) (lf 958563) (lf 958563))) (node (node (lf 1302675) (lf 11543085063) (lf 8191291225207982391364) (lf 1302675)) (node (lf 136902151184565) (lf 1026932871938015278) (lf 136902151184565) (lf 136902151184565)) (node (lf 65426915254343) (lf 1022420479438716948) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775456441) (lf 6051207674188580175886) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10625612834976808763408) (lf 963872583899070522) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 4362543153) (lf 1117004865827602486) (lf 4362543153) (lf 4362543153)) (node (lf 69825364451407) (lf 846766896543399972) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293461) (lf 7674566191972782178324) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548899) (lf 3309861) (lf 891817189756682260) (lf 548899)) (node (lf 1351717) (lf 1026926277217255488) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 9371810782835944980538) (lf 13356277955) (lf 13356277955)) (node (lf 1144036915530023070) (lf 124807321796646) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 11476787339) (lf 3211601) (lf 972881983854805024) (lf 11476787339)) (node (lf 24741897609229) (lf 1144050653720461432) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107537483) (lf 9372062994310682837068) (lf 6107537483) (lf 6107537483)) (node (lf 909387) (lf 1044959920737026108) (lf 909387) (lf 909387))) (node (node (lf 10182836929063844724740) (lf 3416479) (lf 990896383438061616) (lf 10182836929063844724740)) (node (lf 33538930286613) (lf 9150422824656682041388) (lf 33538930286613) (lf 33538930286613)) (node (lf 8781587041621250719886) (lf 1022439170599796748) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056403) (lf 7969669056758351577100) (lf 2056403) (lf 2056403))) (node (node (lf 1548437) (lf 1105966) (lf 1548437) (lf 1548437)) (node (lf 12819325107) (lf 1144013269854765108) (lf 12819325107) (lf 12819325107)) (node (lf 9076798002144061571270) (lf 1130500273559961622) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089087) (lf 6936714440123032567822) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3457327) (lf 855775198732140566) (lf 7158066364012550996100)) (node (lf 8412526040113757855876) (lf 113258758045774) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125907840311491) (lf 119859250413626) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280644) (lf 138001461411888) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 25840603766799) (lf 3227993) (lf 855775199671664676) (lf 25840603766799)) (node (lf 103915460010125) (lf 1026907583170396190) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132458688581) (lf 16643981396) (lf 51132458688581) (lf 51132458688581)) (node (lf 893029) (lf 1130517868833275972) (lf 893029) (lf 893029))) (node (node (lf 118208171548823) (lf 86870344450078) (lf 936853188714823740) (lf 118208171548823)) (node (lf 134702322458773) (lf 9371927868729675431980) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027432081) (lf 1130506870092955662) (lf 14027432081) (lf 14027432081)) (node (lf 7852433461) (lf 6936768482219049484300) (lf 7852433461) (lf 7852433461))) (node (node (lf 52229017165847) (lf 1026919680147488820) (lf 52229017165847) (lf 52229017165847)) (node (lf 106115557187757) (lf 113261777895476) (lf 106115557187757) (lf 106115557187757)) (node (lf 136354006220952) (lf 1044959918186889238) (lf 136354006220952) (lf 136354006220952)) (node (lf 3260675) (lf 7969840194643703595022) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1237127) (lf 3277113) (lf 972881983183716374) (lf 1237127)) (node (lf 3288670247) (lf 139646903238740) (lf 3288670247) (lf 3288670247)) (node (lf 127008023060679) (lf 981890277923520576) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608413863) (lf 138001461477432) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5435957263) (lf 3539301) (lf 8191345250811324891172) (lf 5435957263)) (node (lf 26941189365777) (lf 117658348077086) (lf 26941189365777) (lf 26941189365777)) (node (lf 121510062301325) (lf 136354743648356) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718439) (lf 1044959921408114758) (lf 17114718439) (lf 17114718439))) (node (node (lf 5973155865) (lf 94566925910060) (lf 990899682912469060) (lf 5973155865)) (node (lf 1515577) (lf 981886979388424238) (lf 1515577) (lf 1515577)) (node (lf 51133264076869) (lf 1130525561790906382) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130791) (lf 990896381022142476) (lf 16712130791) (lf 16712130791))) (node (node (lf 12819095703) (lf 125353251864630) (lf 12819095703) (lf 12819095703)) (node (lf 1144019871287689374) (lf 918836583665713206) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 9224371956933029675210) (lf 1022431475360464928) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260685) (lf 8191345238716696985614) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1384581) (lf 3227973) (lf 6789149504627947126816) (lf 1384581)) (node (lf 12416589993) (lf 15436144742) (lf 12416589993) (lf 12416589993)) (node (lf 7047028805) (lf 963882476215369804) (lf 7047028805) (lf 7047028805)) (node (lf 15638257833) (lf 1022424880169648188) (lf 15638257833) (lf 15638257833))) (node (node (lf 14027202705) (lf 3539307) (lf 891817190964641830) (lf 14027202705)) (node (lf 3691421747) (lf 7600869300864496861228) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929432590) (lf 1022413881831981068) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 974931) (lf 5903597691702104670220) (lf 974931) (lf 974931))) (node (node (lf 1532051) (lf 1035922481355735084) (lf 8191345269503022563398) (lf 1532051)) (node (lf 136902151184537) (lf 119852807913518) (lf 136902151184537) (lf 136902151184537)) (node (lf 103367511432038939215151126) (lf 1130511268542185492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641107641) (lf 6936651389728249266190) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10625612834976808763408) (lf 12483354682) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115691421873) (lf 126450682986550) (lf 106115691421873) (lf 106115691421873)) (node (lf 52232641437727) (lf 1022424878559035428) (lf 52232641437727) (lf 52232641437727)) (node (lf 3227927) (lf 855774099086278676) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1335429) (lf 3260711) (lf 1044939577087557652) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 1144019867529101376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161600707) (lf 112162668904506) (lf 14161600707) (lf 14161600707)) (node (lf 827491) (lf 1130512369261789222) (lf 827491) (lf 827491))) (node (node (lf 1155085) (lf 3342673) (lf 7969876233336327274528) (lf 1155085)) (node (lf 33538393350157) (lf 6862963501421172195358) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107521035) (lf 125358150811726) (lf 6107521035) (lf 6107521035)) (node (lf 614443) (lf 138001864179780) (lf 614443) (lf 614443))) (node (node (lf 12147925139) (lf 3539325) (lf 8117414170323392626744) (lf 12147925139)) (node (lf 93091568025198314593337364) (lf 8412580083304722071596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712209) (lf 1022399588314824718) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 6493974566855176880140) (lf 1728691) (lf 1728691))) (node (node (lf 1810621) (lf 139646903238702) (lf 1810621) (lf 1810621)) (node (lf 35738222026805) (lf 837768492375031860) (lf 35738222026805) (lf 35738222026805)) (node (lf 9076798002144061472918) (lf 138001461198870) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1148555360443678942) (lf 6936723447322287325198) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 303109) (lf 3260721) (lf 6936768487716607623190) (lf 303109)) (node (lf 56628540153895) (lf 1026933973664432206) (lf 56628540153895) (lf 56628540153895)) (node (lf 1026930679425286276) (lf 126456320278586) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108474179749) (lf 1022431476434206768) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81605370651179753903570950) (lf 3359067) (lf 7969786163542802956324) (lf 81605370651179753903570950)) (node (lf 846771849111306380) (lf 7527136360068471586846) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388872717) (lf 1144050653250650196) (lf 44535388872717) (lf 44535388872717)) (node (lf 892973) (lf 1130524465903140932) (lf 892973) (lf 892973))) (node (node (lf 963857191877664902) (lf 86870478733342) (lf 1044939579771912252) (lf 963857191877664902)) (node (lf 9002839869819446395028) (lf 139649520484396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6107603027) (lf 1130511268139532302) (lf 6107603027) (lf 6107603027)) (node (lf 136355885383860) (lf 6936804511016068513804) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 1288081172622204942) (lf 1144013270459334708) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 12685107373) (lf 12080283700) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 1130494776672829472) (lf 1794139) (lf 1794139)) (node (lf 3482023) (lf 936853185627815950) (lf 3482023) (lf 3482023)))) (node (node (node (lf 335889) (lf 3391803) (lf 7674728322658879438870) (lf 335889)) (node (lf 3825541157) (lf 1026938371845161046) (lf 3825541157) (lf 3825541157)) (node (lf 7896134315035445444742) (lf 117660629778496) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1908841) (lf 1130512370469748792) (lf 1908841) (lf 1908841))) (node (node (lf 3288604689) (lf 3457383) (lf 8560081975002093977638) (lf 3288604689)) (node (lf 11215908654132681342992) (lf 136350046027806) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 990906280989769868) (lf 139654620758136) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16040927409) (lf 1130524466708447312) (lf 16040927409) (lf 16040927409))) (node (node (lf 14563877015) (lf 864785695515344940) (lf 972891881472720976) (lf 14563877015)) (node (lf 66524279119913) (lf 927847081589604398) (lf 66524279119913) (lf 66524279119913)) (node (lf 102762974726248130400632900) (lf 1130491477332590612) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781975) (lf 8560280119092047478796) (lf 16577781975) (lf 16577781975))) (node (node (lf 14966841503) (lf 136348502523958) (lf 14966841503) (lf 14966841503)) (node (lf 1581121) (lf 1026922976333217846) (lf 1581121) (lf 1581121)) (node (lf 6241869901) (lf 1022438072430329888) (lf 6241869901) (lf 6241869901)) (node (lf 3211535) (lf 855766402504769556) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1646737) (lf 3162439) (lf 8117360113933724549152) (lf 1646737)) (node (lf 1400875) (lf 16644104312) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 117661435084876) (lf 13490512069) (lf 13490512069)) (node (lf 15638241481) (lf 1130512370738184252) (lf 15638241481) (lf 15638241481))) (node (node (lf 5570207763) (lf 3391859) (lf 8117450189224807006246) (lf 5570207763)) (node (lf 3691405331) (lf 98967589650476) (lf 3691405331) (lf 3691405331)) (node (lf 122609573945543) (lf 1022420478901846028) (lf 122609573945543) (lf 122609573945543)) (node (lf 679987) (lf 7674485122781442850828) (lf 679987) (lf 679987))) (node (node (lf 1794235) (lf 98965106622510) (lf 8560289170271767347292) (lf 1794235)) (node (lf 1116994424494424216) (lf 1026940568519524398) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 122610110881991) (lf 1022435872601735188) (lf 122610110881991) (lf 122610110881991)) (node (lf 1121531563521802424) (lf 8191029986742780477454) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12953329817) (lf 1144016568860000314) (lf 12953329817) (lf 12953329817)) (node (lf 106115691323553) (lf 15301640246) (lf 106115691323553) (lf 106115691323553)) (node (lf 140202699612375) (lf 1022431475628900388) (lf 140202699612375) (lf 140202699612375)) (node (lf 3408159) (lf 6936768486617095995412) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335431) (lf 3309867) (lf 6936696430122569564182) (lf 1335431)) (node (lf 125906229436579) (lf 112159246417996) (lf 125906229436579) (lf 125906229436579)) (node (lf 46734412161093) (lf 113262180548666) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876195) (lf 1130522264866586662) (lf 1876195) (lf 1876195))) (node (node (lf 81000834017446539126980612) (lf 3490133) (lf 7969930276531855818784) (lf 81000834017446539126980612)) (node (lf 90673421238057828838834188) (lf 981871586225537054) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 8486529207877977800782) (lf 13758980235) (lf 13758980235)) (node (lf 1958091) (lf 138003206357080) (lf 1958091) (lf 1958091))) (node (node (lf 47830836387863) (lf 3441023) (lf 7674728341350577111096) (lf 47830836387863)) (node (lf 101716973740181) (lf 113261241024556) (lf 101716973740181) (lf 101716973740181)) (node (lf 1513254010252525584) (lf 1022407284896333838) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 8121131109) (lf 8117288045344570212364) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832377997) (lf 837768495797583924) (lf 14832377997) (lf 14832377997)) (node (lf 4094124085) (lf 9371783757939645825076) (lf 4094124085) (lf 4094124085)) (node (lf 12691760790363645214744) (lf 1022431474689376278) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 9408965512754617893054) (lf 855780695753490446) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1351813) (lf 3473717) (lf 6936804516513626652694) (lf 1351813)) (node (lf 88859811120682653817520134) (lf 119855693643860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 47834058006599) (lf 918839882737614912) (lf 47834058006599) (lf 47834058006599)) (node (lf 1099004218327990436) (lf 1130524464560963632) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 7600770206283894702214) (lf 3490139) (lf 8117396144929766834212) (lf 7600770206283894702214)) (node (lf 61026049777679) (lf 7600977379558972555294) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939107644646129676) (lf 136353804124246) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927759) (lf 1022431477910601798) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214797335) (lf 1026907585519583262) (lf 8117459208518689669180) (lf 2214797335)) (node (lf 31339772796951) (lf 98959670804526) (lf 31339772796951) (lf 31339772796951)) (node (lf 14430134419) (lf 1130517865209397262) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 8191183108030599725068) (lf 8121147447) (lf 8121147447))) (node (node (lf 12819112095) (lf 105562176487478) (lf 12819112095) (lf 12819112095)) (node (lf 12685058221) (lf 119858847760436) (lf 12685058221) (lf 12685058221)) (node (lf 1558297154291458122) (lf 846764697520144416) (lf 1558297154291458122) (lf 1558297154291458122)) (node (lf 3178761) (lf 7969876223440722624526) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79791760605869320014184452) (lf 3522875) (lf 8191246163922941165590) (lf 79791760605869320014184452)) (node (lf 7046897705) (lf 14630838362) (lf 7046897705) (lf 7046897705)) (node (lf 8486466157489704943750) (lf 126456722931776) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282128667113555558440) (lf 1022435875017654328) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10805715087) (lf 3228009) (lf 8117396146029278461990) (lf 10805715087)) (node (lf 11879686313) (lf 918828887084220460) (lf 11879686313) (lf 11879686313)) (node (lf 44535523139655) (lf 138001326563388) (lf 44535523139655) (lf 44535523139655)) (node (lf 15973810352) (lf 1022438076188426328) (lf 15973810352) (lf 15973810352))) (node (node (lf 12416458905) (lf 94566926155820) (lf 999920076306759772) (lf 12416458905)) (node (lf 94300641436780481776779288) (lf 1035933474257109038) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 52232775721043) (lf 1130500273425743892) (lf 52232775721043) (lf 52232775721043)) (node (lf 8120901689) (lf 855765302590472206) (lf 8120901689) (lf 8120901689))) (node (node (lf 122608365592719) (lf 864793392096739386) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738221944865) (lf 1144019866924613686) (lf 35738221944865) (lf 35738221944865)) (node (lf 1826911) (lf 1044959918857977888) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 6789122476433113088020) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7379454317793767374980) (lf 3293511) (lf 8191183119025716002848) (lf 7379454317793767374980)) (node (lf 90067113590792198824411146) (lf 17046757502) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027399365) (lf 8486484170782192386124) (lf 14027399365) (lf 14027399365)) (node (lf 16712016073) (lf 972880880249536572) (lf 16712016073) (lf 16712016073))) (node (node (lf 14161191059) (lf 3539315) (lf 6936804530807277813808) (lf 14161191059)) (node (lf 12550824099) (lf 1116987273641377836) (lf 12550824099) (lf 12550824099)) (node (lf 122609573945487) (lf 1022425976460066828) (lf 122609573945487) (lf 122609573945487)) (node (lf 2007267) (lf 6124985642184786214924) (lf 2007267) (lf 2007267))) (node (node (lf 14698373267) (lf 105562042269742) (lf 14698373267) (lf 14698373267)) (node (lf 1414163272303001642) (lf 16643981358) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 135804250415255) (lf 1044959918052671508) (lf 135804250415255) (lf 135804250415255)) (node (lf 2089211) (lf 6789122473134578204686) (lf 2089211) (lf 2089211))) (node (node (lf 2617548835) (lf 927847085414924352) (lf 2617548835) (lf 2617548835)) (node (lf 106115288670369) (lf 1035953265466703926) (lf 106115288670369) (lf 106115288670369)) (node (lf 140202699612319) (lf 1130525563267301412) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211553) (lf 7969822183543728963604) (lf 3211553) (lf 3211553)))))))
set_option maxRecDepth 524288 in
private def p37198 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32ac2ea88be9c5f0e543c087831b6e16a461a8ccd198a32ec65587410a6a2fdc39385d51c0b0bcc8d34db785d2264e5338a6900fd08de193877f253e09cc33f866b046e4a6c34e83ed07f21b8c4c9806301c638bc699824716f60aec7084c67864e300e3bf929a846f08dc94f87710cd609cc3bf878300ca04ec1b5815f06de0f041468c67180636dc6e2c3cd1b8936de06b83eb05b620e40f888c31009357e3bf8783079a46e2633c28d0efe1e0c36d82ad05520f341238e9f1c22012474d8cf91bda11c401980d503fe017c10b880b0f81300e3c1836f0efe357a11bd29f0cd619fc13983270efe1e0c601823706d60dbc1e08c67049e357e1e68e2e98cf09cc33f866b046e056c0af836b0ee20e546af825518ce0fac6d9833b1b6d319e1b7866b0cae0d3c3bf8783181a319c63291bd0c321af43a0872905e20c543229277107d357e3548d5f1c76381419d82b3034e38fc2a88caa846f1dfc94d83ed1326018c6668bf7046e46e61238e10932746e4533807f009a264c7178e11057634ca94dd29b19a1300e33583f918054ab68c58842980746dc3bf8783079a4a6c6018cdb046e3842955c5a50f8b017c3e288b0a5474a8c3e152a988e205342d292a78a464a9645792a392022242950c2e500fd4a7e193877f0e0a1a7437e86df0dba1dcc1fc826f01de12140b1929b253b2a14543807ea5371e8c62e43278e1a1c1434e87830dfa19d419386df0eea18ec1fc82a907814a663bf878307a14a5e071807ea52b103c22d529382c601fa45fc7430bc614e42de88bf118a2174491838325231a443c843278e1a1c1439986750eea0c9c31d528f85d20b9c03f528d84f60e841c1528b8a76105c22b52898312065c848528785e60e1c2de928590be21a446052838efe1d4c3678798a4d71d2c935528181d607ea929d2530f31229648288a491172314445527f82c609bc93ec0ef00fd49ee434885ea4f3211c93bc8f311ad483634c920d10b549d622a8650a4e7467c485527187060e0434b91b0a4df488c35648879236221a90ac619242949b607080bea4d7048c1a652698886190a933c26f06f54996292850ea4c712642695261890601fa91bc8b911d248da92fc80324bb1f1402f525b90024966480884c90a3230c42852578a7215ba92ac64f0d051ef63de8820a4a71c2c1c948eb91d61a62928c6cb0f2d493e2519240921b15448ae47b58f6a2432926c283076e492e05582b4916f246c45b52498d8a46b2923c6cb0f3916be08081388b5716ac03d85aea48b1e0c1e4879e817702ec175524384e20baa2cbc123047240ba2c8c5970e121642920c6cd0d59129625284a1005d191e30c8646a47f12648ea523d8eaa1e5a91dc26704c218ea91cc6210c4a090a91bc5bb0de61a6291ac7bd11ce1a62919c699058623a4487882aa4631e3434c890b1236239a8bdc8bf22f646b23dcc7b9117d48be05582b6a45b243c45c522b812a05fc253802ea453127c24d802ea33b467445c5227812a1064084802ea44b235448f52238c46189401752219226220e4798882a43f14dc2e985baa43b187c8ea48318c321a6447487b51056234c48e82c90c8e13ac3c847b78c32215c42d87b50f6e20ac46988eb0592191c27486988f771eec418521b8c8a486641688d5920a235290bc27d05850dd61ba8698a42b110c323521391ae23cc45352118f224804161520f8d3222f4906c8f311d5482e179837ea41309f4903c2f3070d481645b891b1215480e479882ea40320bc4798920a3ff03e408d51fd80a209021afc35f00be213c3e2c8f10f8947ee20784588c9701443258242867700fc130820104550cc61988703067547e60288263048147de3f091f592121ffa07fc0d103cd03f607f80fd0e3147ce17c83928af315c42bc8718a3e304242e58544a3df00f40ad807ea39b193c23e91cca3db080411482270e6a0cd28f5c201045147a61368682a3cf014c20a849908ad479602882810485478e8ea86ad0f02060a8f0c26304c20ac28efc501082a115a8eec391040e0a2a8edd1d723b2117422d84f7081e134a8ecc47708f2134a8ebc50122f147563c182830d59474e0b1848923a1473602891cca3a30144132807ea39f127435651cd848a00b422d51cb8b0e160438c51c980a611f403f51c78c421dfc3a98718a38b0de41b887330671470e0cc819d0671470637a86f10d321914474890f11a5202e484880aa37f09848dd51bd86d619d45d351bb80a2080412251b980a20994122801700fd46de0288263048d21de4838876a36b0e1c0dc87f790ae243c3fb46eb8dd216fc1c088b70dd61ef4485878c8dd3215442e87bd0f72242c45f85bd0b7e1ba4344878ca36702cc0db51b18dee17028d7c36d06de01fa8d6c7450f2146ae243807ea3531c9c3a18535234f469c3c6890b0f7a215447a837f0d2a1be28d3c6870d161be41bf91a591f2241442c51a380e616b28d0c7510b4e163a8cfc91b10a946763da891ca30f185c39686b3230d466e17c8338a333187c31c519786ce0cd28cac4810ee5464e217802ea32307dc110807ea31f1e0429d85f50946173a8c6c91d2317243c42b518985e20dfa8c3c2130c6546163ea89071119460e34c891d06eb243c474437386ea01e41b951818a6e17542dd517f881e11dc3988436a2fb246c48c517b8f72248a8bcc41508bd) (ReplayFast.packedGroup 6 0x28f648487e093cf2a343d18a1293131e043bf870f0e0a1e0c1b3836f235e47248e8804f003a165408d898913ea2a345318a4d14b227544d982f30baa269e1cf91a893131c3c02787050b2a1dfc4c48a5b138e1d044d34989809a262471d8d451c3e3b1415d84431309262602689e71c6a34ec7558d731c2e154c15d898893cf013402785690886363c68c8d8b057626124d3c7810f0628f44f38a53134e175429b82f31d753b363c0877f0e1e1c143c18eb7009e01440298a6f0b2a263c4e682391c3e362c70b8ec98ad2295275bc07f235e0dac75b92cd1d221e8c2ea8cca9d6f3a4475b8c6318be302c62c8ba50e8214dc7644eb78f460f8c6658c3b19aa2f245fe853705e21d248d34e91996238fe3d18c508a931c1437e89f3046e268c19f87770db61c9433586270f021dfc3c18759018e03b4295852f087617746d68ee11d6e38fc6ec83eb1d2215242118c851886322460b874106ce2eac764c2f11d770e7c8d34e91829a1e043bf8d49194e324465888af0bce240471288010c1e06ac0f74e639996175c6444e438c124b547664da9873e2c2a57ccaf9073e2c426a4c46d0b4934468de87c09a1b20040f8433f8db619ac34086270f021d643b8833f00c6031c07480ed01c614ac2978d11087617746d48e251b5a3a4471f8e631a923764686825b008a06c404192df048e388a6d4c57b1b5215dc6d68ec89b5336b40258e911d6e36a471f8e630072118c0a0825b06be091c96d4e259dd236b696e92e49a23031c03187810efe182422e92d51a224ad47328e431d9a37746a7808304b6012c75d8dad035a389496fc2d9016a20e446187da9d77018c75d8e258576091c7124ebb84b6031c039806305b220e446187db016a06ac09b433f8ee21b6c3358681067d388e71f8d490576388a19fc6af0f020cfc29885dd0c4e10ec75d807f02ae4b8496f92e58f024b8e65385d918f54b8696e92df9d6e091c96d8be308462fb296ec5d70baa31ca96dce231b520d047314ebb8d4e1a743c1804d00a614544c785df1d7627bc52489cd04fa175429b92869d771e0452f433f8f021dfc3c18525067e297c4c78a7f14de28d44f789cd0d8a1d04249827d047220c26bec0f3024d0cfe3c0877f0eb201fc09d85a902c2055c0ae860908ba4b547328e431bba36b46be8ecd25b64ad475d833f08154b6e6638c95088632e219fc395006a011c06b825b25aa1dfc3c192d9067e32446498c99183e17548d4844105e60d7a19fc03509260cfc6508c290baa1baa19fc047088610fc61b8cad06be175419f91a8a5b33274660844319a94b563bf92d525af4b5c64e85e119814b5e2f185e719254b563c0877f25a7332c64a85ed19714b463c0877f259f318c62c85e318ad3aee3c08e651c8637746d68d7d1d9a096c06b8047006a4b3477484cb1d76118c1af83411abd4b3662c85d518a14b2e3bf878307994b260ab8130a58f02740f391f5a3ea1f2a962c0250052060a961c90510894b0639688f9920a23e437c52bf920222ba95ec7fd2577241c3ea52b983d222bc95bc90110014ad66ee83eb1c854ac63a086bd0b2a4ac42c952b38e821af4288850f2563177c21e8791244a190a957d27710b54a7e40081e8a4271d1c2b692130c8548de44791bd92121f2a748ce6307d23762738c0e100fd37ae2d48db7a51e0f326b4c161180703ac03f49a3846e27cc34e86df0dba1bf438287750efe1e0c4d1803f1ad20d9c1fc82e307e6300c586899d12a2084c6f64d6994121e8c53d4c03807e01047488deb0c5a39c2586c3a1073e252a4d1c0ef0dfa1c143ba826f1ad21c3434e878300fe474400f80530ca62c344d1836707f20b8c1f98c0d18ce300c3c189ef074225a2633c9f5136625bc109839f21812c363bf89bf8f4629fa4d1c69d0e1a1c148e8865304de01fc4c0ca1312af1dfc3c18981079a26fc45fc2391c2108de4f9870d0e0a1a743c186fd046e2c3445f86750dbe1b7431c87750c7609bc077804100fe474400f80530ca6303463389df1426300c1d0839f12ae08944d14c678d3a1c34382865300a61dfc3c18c6718061e8c5464c67874e0e941cd8953044a267a606c26f06ce0b8c1134c039d2238343208e76917f27cc34e8c67117e09bc34086de93e71c1434e86fd0cfe1b744d7c4850ee522fe6338b0d046e36dc45f8783135e300c1f98e6a935f26bc17482e513e522fe586869d0dc61b7c33588be93e730341d08b16935f26bc5068a0f00fd26be1b389af235e27c41cf89ac935f27cc1cf89aea37303b403f4db787ae300a633cb0d0dfa1c143ba86810cfe319c3bf8db72535319e586869d18ce1b8a717c2e5014e0ad2586cd690cea2c326b4c7050dfa1dcc0b18774961b08dc3bf869d1c5e1b8c586836f25352c363bf87050dfa1ddc0ae8b0d05c64a6a586c7110dfa0cd45e1806d00f21e0c1178d69073e0ea45864d698e221bf419a8e4b1ad237ac1888bc29c5f1dfc66887a31c5e0dbc62e4e2f8e0a1bf43ba87770db605842058c5c98cf1bf438287750cd619fc34088bf8efe46e46684327808e1fb40934237846e0c9c3bf8c6719a21bf438287750cd619fc3408777072a1a7471786e3117e46e63c08783186a33345338a69198a1af43a0807f0a5614bc64b8c830bce124c35a85d70f222474487923704fa2dea45fc7810f0616a461a8cc51976)) (q (ReplayFast.packedGroup 6 0xd8442589090fc2043a321c7810efe03643218d870e1e148444988f1100607bc0d581af0c1a37fa387c46508d637d494a8df08c87189c30b87810efe190c232846b0e1e0c445dd8bc9177e2f1429c86bd0bc6484a387cd6f1ae6103c21b464384ae00dc2908891120221343e1836100be084c4b344e391922414488424389c6090a309c15500fd138e26e823713460cfc2a4869d0dc619ac31389f30f021dfc38286a70dfa0ba494791af0eee16a422e860925aa267c76c84e51a9e03040138085086e13542ee8e24848713744f989a30d3a0cfc37182370a9219ac3c0878309c61164013802b0c26060c33591fb1d5e1bf43828681115e374422e855d08b200b43bf87830eb206ac74d82431c3601246f587771da6053423685a31156241c3f58db7025e056c6d08d7d1ae9184e4f984dd134619ac11b833f0a92138c22c80270d3a1b8c30980e10181184e4f989a3067e08dc2a484e309ba19ac22c802700561f2c4d989f3046e185c4d1833f0d3a1b8c2a484e30d021374335845d23f61164013802b0c2627d421e86570c8615dc2c4870f07c6075c74f8e6b1d2e22fc0cb8ea28e1f1dfc387870518c64ac462f46438e0a19ac38786430b26073c75246438cae1e043bf87710c860fa473249f589ba19ac22e8459004e00ac3e5843d0e0a195c3c0877f0e1e177c27389b313ea164c3b8864307d234a24fac1cf1a6526ce3bf8abd12a71e8c56c47cb8f021e0c4a946138f021e0c3e5861312a706ac0c148af9ad226043bb47cb8e1e1c1437e85df09ce22bc3bb8593130205543e548af9ad216a43e5ce711a39184e38286fd0c261ddc6b485771bb9184e2ae87590ee226046ea8dc91bba11c445f85891bb2360c02381430b4622ac48387eb1afa06446ab44e389ba08dc4d1833f0a921a7437186af0cd61a0430b89f30f021dfc38286fd0eb226cc02584e30eee26044a987cb08ca139427088af1baa34746ee80e10c2601fc8f781ab03b604ec6ab8d8301e615a42d181271156279e48387ea915f1c1437e87770f96138427284dd0e4a1e043bf88af01c218246a748af8e0a1bf43bb87810efe1e0c75b47cb9302012c26e87810efe1e0c3ac8ed31ba2119c0a687cb00fe47bc0aa8d751b4215a42d188ab120e1fac6be81ab035e184c1e78ea48f97053423384dd0c4e1e043bf80c701ce03846828d3f0066020c2758ed90c2606ac0f487ff1002242448087cb115e02742d284ad084610ec757495393e6268c340869d067e1b8c11b85490e0a1bf430b86af1366138c3bb89810e1e1d642ae859502aa01fc06380e701c2254c7698dd108ce05342d188af120220044efc33f13e6268c340869d0dc608dc2a489811ba207a40d592991d35254e313846509ca351468e8ce3029a168c45789011122148c25684b7087634da271c66b0d021e043bf87830ee235a44ef85a900fe031c07380e112a6279c27284e309be138468e83e918163a445ae8c59230209f490749e789ba1e043bf8dd11a0a34fc1f4814b0066020c27592cd1db23b5c30785dd035612b496349df89ba1dfc96c87a318ae110c62f49b3846e268c19f85490d3a1b8c33586810cae185c4f987810efe26cc3b88d691cae37341f4864398be318c62c8e910d7e1d042f384932302190c93b88bc93670cfc76082371346152434e86e30d02189c4f9870f0e0a1bf43ac87771d8a11c44c08dcd01b205344d9855d0b2a168c0aa88af00fe240407388911a02148c25b84ad08763aaa4d9c4dd133f1e043bf8e429303057c60148bf883a1dfc35385d1096a153c2698c3f0f4631d22a4c69d0dc61c94357866b0cae185c3bf870f0e0a1a9c027804d00a6143c2a48395117e1dc41fc85951302279c35f899f08863b04762874724d2234448d88c7121618bc3c6841d0ba212d42a784d3143d23de48788f70df1267e52d87a3140926063bf899f147522fe353804d0d3a014c287804f0efe273445f8da11a3236742728d97130228ea4cfc7a313fd22fe353804d0d3a014c287877f117e28ec4cf83411302393a4cfc77f1476014470889818f460fbc4ff48bf917e014402689530682386c2728d2292a7396c2728d28917f014c0288e570682385a2a4c6a7009a1a74029850f00a2013c33586810c4e152445f8e7d1c9634bc7068e771b2a0d0427289c4917f007c38887830dfa22fc1718229066627d245fc05112a61dfc3c1899e8a9319ac3bf87830ee2152445f8981133f27e43d189de930301444a9c39b130122fe387804f00a61c142ca86a7009a1a742878e7d1d0634bc73b8d9509ca15a451845498e1e013c02987050b2a007c3c1836705c60fcc6068c67117e15244d98e831cee15a46ca45498f06254c4cf83a91cd50cfe11b89a313e6152419f49f59366254c1d4899e93670e7c1d0894c931727d41cf89b2917f01444e388bf13152c064c48b01073e2baa4c4c3a107522e424abc1e9256e1fba19fc7050dfa0cfc3bb86db0e4a19ac34086270f0234ec4ab836f235e47440268021086e2624292898f0bba36b471149578efe362c02889e7137e255a6c5c7050dfa1ddc313807f23de057c0aa8d571baa362c21b843b099637642a8840f1b06375438787050b2a37342b48ca09b17355c6ea8dc90aa61dfc7484d3b8e0a1bf419f87770e4a19ac3408ecc94a7035c0f84a4d8072154c6a48111115a) (q (ReplayFast.packedGroup 6 0x26d450fc733143d1fae67187ea94431e3c036830500de0dc40308017048200f401f83cd0f4625fc4de8a110472436c7f98311215d1fae030806f002e09046828041046e01b4035805b0fd615243a68d008a9301b4182806f06e2018400b824113b228544cb8a8515160bbc1a886170d821d2411c8549068e195c424864510d223623f5c06100de005c1208d0500da0c141b8805b0fd634244ec83cd142a265c5108a8a9a131d3492887cb03ae0f2a601c27d23111fae0378041046e01ac02d87eb05d6300c3a692510d961f2c371838b007a00ec00980190352171c1c886ad09ea130c2554c0398062a12682c66b0e9e13a2680d2510f96072c0fd42a385461ab267ecc67046233e616582c299e7075c0c14ce38f462822633c66b181b1b2436f4c0380d601bc175803f142a265c4b883a5059a084c859838b21692e465c89136911323cc4444b918c5a44aa52dc5c70305292e35786170e5200ec02089f71496265c13e82f106fe122c42a891b118e242c317878d0ba212bc26c8a2a949f15cc38c4a4b93ee265c13e82f106fe1b049064705807a00fc3824a3f86061c62511c27d06fd278617189e0944308e41a890da93bf49e44ef47eb807600fc3f54a1f85f20ed419c4a1d862a232e46588f3107d27d613d8399241527ce1b383bb06612796171803f007627861de82b893bf0bbc1a8834693831a8437149b3a406216a4d1d00d0622446a4afd1a50df1256636087490472486c1634829923620a245fc2131bd122be1268e26909b017c68880a28fd70a0c1db82b68d4f1a9c01d803f1de203447bc46a7807600fc35347d58a4a1b723e5c6cb0f311c3e01d803f0dbe1a8415946a78196032478a424384f21acc10982428a9300fc02090ab21c218b486e44e98d92194a19fc60524a1090e3a086c304723e2c85884e9106108de30f87310cea18e202dc23700b61e8c3bf8a7a846f016c01d803f0082268c32b82370d521a9c19f86db0566090c26c85d10a911c161b383368a932594357803d007e1c4437e8705066e0d9c50442438cd6288c35886570c2e1e043bf87830e4a090c2a447058e4a185c4d483a904261e3427186308c8723cc465433f80b600ec02089a30cd6195c11b86170f021dfc353869d0f061b8c26a86af0e4a2824171833f0a9327944af8a1d149e292c51f83a104f61af424785d724610cfe39287810efe1e0c1218a2b144e27844ac8a210e820e842ea8537234e0bcc4e042438e4a1abc01e803b007e010430b87110dfa108c2ec862f19fa35bc6f888c9120a24443c6839505320c4c19c894a80b7268c340823713e61c1434e86fd0eb20cfc3718549115e016c12183d705c60ba494791af02761ddc6de815702ba360c6ab87cb006a03cc3878db284870cfc37e870513e6268c340869d0dc608dc2a488af00b61dfc3c18dc480b7090c11b89a3067e152434e86e30e4a1a0430b89f30c861f5402d83e90fd621340d587810efe22fc070807f0b524b443068ed8917f06ac69f88bf036206b476c8da10af60404099484d87d22af41f48681136619ac32b884c9367038403f85a925a23b640ef8e9a8fd727cc11b861713461c9419f869d0dc6152412186430faa016c0a583e90b3619ac34086570f021dfc35380d90fd6038403f85a925a2315c6238c6318b2317c29c86bd242610f4232850b0a42183444981ab11e2200c0f747eb93e608dc30b89a30e4a0cfc34e86e30a92090c32187d500b60fa433586570efe1a9c3f548bf8f021dfc353869d0b5218342888c468fab190c12186fd0e0a27cc4d186810d3a0cfc37182370a9219ac313877f0f061ddc45f89f5018e039c07089df13662234449890711e21f544018a1f1a1235140228083016e06ac1e88e9e943f05340f849df8d3a0cfc37189f3046e189c4d186810cd6152412186430e0a1bf43bb89f501c2039c063877f0f063b4c6828d3f029a011404189df0ffa241c3ea80b703560f4474d49f5917e27d49658e9a93eb01fc09d80d91366224c478880303e126ce290851f08e2119423584ad1d8a3acc2078434933f14840f7889311e2200a45fc3e30efe1e0c45f80e100fe47bc175813b079a357c74f8e6b1d3635ac02484710552036401a85211bda224412687c392021f0c02f48bf8efe1e0c45f807f027605541e68e9f1a663a6c6cb8471019e06b42908967912e07a44338806917f1dfc3c18073133e22fc6db8e9a917f01cc4b388bf035606b46cb81010261267e039877f0f0636dc699496781ce031c02288bf1d3e33e423880830a42461405b48bf80e61dfc3c18db68fc31484951805e80b719ac34086570efe1e0c3b88e5b01b21f8403f80e701c233cc69480450106393c1e881ab016e1f5448387fd111a07a402d8520909b1dfc353869d0fd7311c63192b318bd1f863c0877f0d4e1a7403985a902ba3a4417587e1188e318c9688c5f1cca393c95981df0c191f866b187810efe1c443c186fd0f460f8c6608cd51876332c72585390e8e175415491a7066e37941858bc88c87090c11b89a3067e152434e86e30cd61a0432b862713e61c1437e875907ae0b8c174928f235e04ec3bb859b0b52055c0ae87cb0c86396c06c81f1100623c444985210a3e11ac256843b1ca51f2e31387110dfa08bc1dd83348c871c4437e83370c8636846ba8df901e600d4387c31104ae) (ReplayFast.packedGroup 6 0x644738061002e01bc0188241131a2774109803f13ee42ba018c05b071208d400c88e7131a09e410986170d6e1ca41c4893507ae00f401d8031007e01043ac8f251fde43244f582f11806215448d88c7104220ec48589550c620a6c18a878d0d3e097423782cf028e174425d835f09b224aa00cc38900b608d449a8041046e018400b806f125209044ee801912ea26b44ce89b10c2e1abc13e82f306fe08e43a486c110b61edc479870f13490066030806f002e016c1c48235126a24a412089dd008208dc35386b7003226444f88a8104f2300c30c82390e921b0442d87b711e628dc387c82f11ae1b3416188e90c89090e32b86de8033016c1c48235126a24a435382ef042600644bd827b06fe215448d8919130d006602d8389046a24d449486a70426185c00b80130d6e1ca4030806f04822774035803b003200fc020807104f227ac60188551236231c410890b12aa18cc14f878d0d3e1b2c36685d10976030422c84d9144e28641218a2a8d4f018403780170482277411a8041046e1a9c4c889f112d62a0460182e30c3208e43a486c110b61c3c479865711ae1912353c03b007e1a9c4f089468d4f018403780170482277411a88450d4e2594171870f0cae1b143a2861713d6300c42d88f314da235c496c2390c892116030806f002e09044ee82350e9a49441e386af05de250413e8c0310b2241442289e512da24b411c87490d821edc935895d0c02258a4a0c03b007e27844a84935807600fc1ca8933161a26741d4895092670b8c15c4929846a239c4d486b707ae010411b80310eb21ca44dc89cf125225e413e82f11806185c10988551236231c410883b0c6218cc14d83150632097423782cf125f051c1af47bd8f7a2152473c03b007e27844b247058e0215d43bb46a7808208dc542897105c61c3c633865714962a2a11ac2350e660be4382423580c201bc00b824113ba00fc01d89a1008208dc11a897f13921a9c47383a912ea26c411c90af05323cb2473c03d007e251c4a5896d047242bc1898ff28d4f01840378017048200ec01f8041125e1a9c3a288e712ea26b44d886c504f2185c11c90ed215e3cb431682950c8a486416148e780c201bc00b8241007a00ec01f88e713222a0411c90af21c63cb47f98295062243541fc90da91cf084c47346a7807e265c4da8a851516084c353492f928e25b411c83b121c5239e01f83b1218108d6030806f002e01b412089dd007e00ec4d08041046e01ac00a80130eb20f141e180bd0262251411a874511ce25941d48975126626c43628279047224bc8138f8b1e4606cc14b9210925f09e436282930532484478481b31de5239e020823714ce01bc00b806100da00fc01d89a1048227741e18015026225944d4801300d601841e180bd007e084c47389bd14da08e44c649198e4a1abc30b88c71076242c31983190aaa1e32473c3c3007e24bc4a086a784720ec48564235807e00ec4d083c50786251400a806d00c204c4009806b017a01bc00b824107ae00f40188019008201c44e78929133625e44a7893513a61abc39286c5075209e41098741137a08d447386cd138611640598f8f1f223d9c7c98f5d07e20fb409e84630d4e0d7c7c648e7807e2554473891b1b0a347c48c81b30f21239e30b89551236239c34c848b07221ab24a2c01500da0184098801300d602f40378017048200fc4cb89b5150a27644a2897115160ea41098239137927763108d04937b42b48138f8b07e206b483549a185c60a0c159497f8e9a1f2a4aac617118e2084318829b11d3195c16586de90af42ec81483412159209641f854991e620921c4c041046e00f401f805b07121bfc31087150a9225544748a0d12fe2774508885713421abc3928339066e26f41ca834f05e608e43a4878d068e4b0c48848e98e0e18844fd87cb0f4623a24fdc707079a0f2c0eb925093ef08e453649558a920e243108041046e016c4aa8a2113ed25563948a0d12fe2774357839f10ae1e34485891b10aa300a42bc6a3007601042e884d913f6176450047eb892646022a4c06100de0e2491c862100d600ec01f854912fe28443f589a11a120ecc4de82eb12aa08e47018ced052a37823f5c3890c421524508897f00c201bc91c806d007a00fc18289bd06e208e47038d5b062237822a4c3890e0e1a9402d85490f46338c3e587eb10ae34444ba47eb807600fc1ca83a71a121faa42bc06100de48e450f838b0c42382c684823913611fae15b894a8a930e2402d87a30e0e01b4182806f06e2010411b86210a921f2c1d2838b007a00fc6b38de9062239221c4c041046e00f40308017007e01bc02d87eb07121e3c68087a3141a25fc4ee89a10c2e1b1413e8241137a0f34682874505e6284411c90ed215e18b432288d311ae243c4798857108e482c1a38395069e0cc2680cd01134234461da8d09807a00fc399919a9a031e8c1c4ca0907120184037801704823414020823713ef3424474c06100de005c120803f008227644cb8a8515160f344fb86170d821d2411c90ed215e0e6c13e862d24164abc322438999c61d343e5898d00c21b2c037801704823414020823700d600f401f8a1f13521ccc17c833907660e2417586ad0dbe122c32b8a6d14ce1abc30b86c10e9208e432288d3121e23a434c827912c9287e01e803f143e266a671c03d007e)))) (q (q (ReplayFast.packedGroup 6 0x47f4100863a9b43103c22b4d978ea619c46cb87729b3b22a4476471f8e3e14e42ce8a4a9b2f1b3c3a9847b091219426cac26723f9363e212886700bd362e484850e8c7319ec31c4431886246626c3c91d245a34126c1c2f10f2223dc48e4d7d8f7223b2525c423149535d604680bc9ae704046b7c155026135ae13783709173124c29c88b911a5358e48a878c9abf229445d4d579a6616fa487c85f121d353e04680c49a8b1f0441c82d89a7f196450cc6b11431292e2e98a4b124d34ee11283329a6f247491689269a6748143c64d2f8d6e1e32694c7ab0fad348e3a687969a3b18bc2ab889f1199346607180c299c7124c67191809a23222445e4d098da62792682c5390bae340624785ba99c722f444484ec86bf096c1af4b0d84d208ba542c53714db124c2dd4a4d85c20b7403f4a4b8aae226c45d4a37805604c2515c1010261289e24785be94431f0441c82da943f14ec2e74a19884618ba508c6af0f19262613e8386930f1d344c0c6d30f2d25e607080c292b309e4464450d8d3e14324a7c40f08b50af615e88c8924f123c90f48318d8e20c23dbc6c70f6d2136019884c923709ec4c34909809a25e2483c6192425241601f91ec8c73187c31c49018c32256247fc0d9255123f63a3926891f71dfc92948f580a6476a479c4710a4123c630c894e905f04b441748eb874e2622382c7090e0923960238d7c867f1dfc19f48e184de2602353c7510d4d237e2b891f08c5f185c317410f806a043a10bc037042d086601b8218842b00dc10a44278072109a212c039084910a601c8428813f00cc04f40a18066028204dc03301350276019809c814700cc0514129808e04a2093c047024d04ae023812a824b011c09240b5808a02d205cc045017102de02280b6847b012411e423f809208fa11dc0490475044e01a8112885700e42154111806a0442223c04b088d11260258448888b012c222444d80961132225c04b0895191630c8644903b246c40e48d192362342450c91b1141210648d884084ff23c413f47af91e21eba438c8f110e1205e4788816901b23c440647cf91e21f3a462c8f111c120de4788836912723c4449487d91e221f23d6c9010f5921ee48088de90df24044374815920220523f7c9010fdd1f8e48087e290d3240443d484990d22122413c869104d1fee43487fa91532314454489f918a227a442c8c511091fe646287f8919323cc475483d920a20f244dc905113521d648288c890cf219c43a48c390ce239245ac8671169225e43388969103219c44047c791861f1a471c8c311c5219646188649073230c41c481991862062407c8c3101d23be46189268f5724243d5486d921221b2430c90910c11ea648387a89023241c40846f991fe1be2476c8fd0df1207e47d86f8903b23d437c469991de1a623e4c8ed0d3109fe40e827e8f8f207c13f405f8f92017a3e0c7c700bd1efe3e0805e8f671efc02f40118f6600423d7c7af00211ec63d880108f5b1eb400847ab8f560042500c4230d621cac25f8097056e083c319485f90be21a44928790921f17ac1c086f707061a5c37886910f22247445cc90f1172170a318c6170c6118ce30b8632882b014c20a44f380a613ca410c623104127ee02792c892ff1dfc4bf47cb8efe1f2a4fbc04d24d913a631084e886ff14941bf49f380a64a2a4f8c77f248d27ae3bf925093cb1dfc91e464b84c6192a4f0c26123f9276630f923a938700f48ff49bd80a647ea2d7c04f0b5d26e63c191f2936b014c8eb49a980a6477a4d2c26123d5268604991dc933b099c8e6424580a20912124c0510491116e029845a88bf014c22f445980a6116222bc05308ad1176029845c932f014c8bc479b8efe1e6a3ccc77f0f311e763bf879c8f2f1dfc3cb479f8efe1e7a123c051048d08a601f82288b9f1e042e7420d8c4a083220dc6230835030602680c0818b013406246558c421952099c04f026504d602781348273013c09c4137809e04da061c04d018502f602680bc817f013405f40ad807602b208dc03d023504c602781308c77187c31d46538c42194a328c6210ca1089e01f8226845f00fc117422b807e08aa116c03f045910d60208434886701042194439808210e221bc041086d10ee020843a87271e0c1c9463d8c3e18f231fc61f0c7d0b3e01f82ce9323014491c498d808245fa4c3c3a112f71ba41c147a98f5200424bcc0bd011e25d604886ac92db017c0878a3d0f8125ae22d8623082e1c624b2c6a505120a1c38c853f8a7a14fc0174963829229324aed0d321fe0d0481b495592aa41ec1f3907292ab0fa41f590fe92a306a404380ac929f1af432244f389e6105620a8458928f1bfc3838772928b1cc430f863b0eea09ac1c449418d8a17cc05991ad24020b2249ac7310cea1dca496c6b304260a6a495c7510d9a1884335927492531b04474c7410f21239e172806091af45dc867862d22d118e639891950c7121563a885930e021dda3bec283076e061c15a477b8ef61bec3be48458eda1dac0b2482f8a7e1a9a410c47b0902106a387c15702aa1dda353c5a90b290e263b9877502c60dc21bfc6cd09321442167c067003e08aa120d08b1f06139484642358d9a149437140618d9a14ac37140318d9a19fc29486dc802f0e2401e803f13e6005a00cc6190d821d2449640179352010411b8a670712) (q (ReplayFast.packedGroup 6 0xb5615d82d493bf1d2400c823913bd4e4e16f82730dbd4dde01e9376a72338046bf83111ccd4e3e48e918b07014e3647c854b0c5d4e2e6f1862d1ca14e1e0b1807f04de4e1a9c4c2391c1d4e1e13582b2a70b03a429853838cfe1b724d7c7070dfe121c4d753818bda2b1a9bfc5f319254df6135822aa6f71cb431683149dc736ec6d883111aa93b2e7658dbb07ce36e2765c3e907d638a26d5cecb1dc615a46d5537984c609129bbc0fb010e488a9bac8c124f60e029b9c17502e200ba757c7351d5d4dc62f18c28a4ab11f492a47c58f8a167a9b7c47d0d0549561339254a6db103c21b536b90e222c22c6c4a30a2116162c2858d0e314da640081eea6cf099412249c382a2270a9b2c201044d4d8e17f828707254d8632a8d950ca14d7e31f826d23314d76217863ea67f1d3499f535b81da03bc20350c79e92431c14a910ca6b3039c07784d4a6af14b421684d4a6ab037c6ba53538db21ab29a8c3c513e14d3e8d7807f0d021dea9a6c49d0b9d4d2e014822aa6932774633934704c64cc29a3c6c90cd61b729a2c1d70c1d3b1668285d71d894d0e94786e4a683186447e533f878a1e6299ec2ef0e96207299dc155026d4ce60398130a66f14ec2c74d0d8f86343299ac26905d54cce06982d3013646f4419533181de0baa997c6670d921b72996c6cb13c94cae3ad8556a653232440f53278c8622f2466c62f097a2214466532584da08ba991c48308754c86177881ca63f19a43bc531d84f60e1298dc9d9040247f298cc70b06654c5e1b3877aa62b0584989c0ed03f54c4617e811706693e3e3c18f8e91b3006411c88d910920d32987c10513f54c36340930b802e01fa984cb250baa2cb2082c103020a4c1e3b587650e314c160148023025a46ca981c3110429475e22d845723ce475a980c10502061c623eec8810fb94bfe0e180bca5fb1a7c26a496781b2259c28d52fb85f60dc297cc10f06b21f9e42887e6a5b7118c206811125b6109297bc64104794bd60d580bca5e700cc06a87b2a5e31b5435652ef87c607c2976c32902354bae3b884890c7e1a0a41cc8810fe9144e08583110aa60cdc5dc450d8a1a144a16ac7c110720b52974c42510ce1f4a973c0790b654b96243848500fa01ec1bc83710e661dca970c125001608ea96fc69f09ad4b6e43387e8a5b305842d952d588d21f0a262c4c50d594b4693b881ea597037404280c0a433037490c52c9810e02b2963c637086d4ade07184fb01814ad60798110a567081411546358c6a08aa954c0fb02354a8e087800701354a663278244a52b1dc41bb528b901e1f423e7c7cf02214a1e0838718a4f306ac515527589ee162422b408f811e0302937c7ed24db28f40885269800e0272404c811101149861a081ff047d497e207894f0cd210da923c083248d495e08791db024d494e0398530a4a3081c8fe40b9810602e2923c0b70fae46f404e523d810a037405f523b84d208aa91cc26b045148c617783510629487e07591fa80830104930521b8c6e10ea90cc0850159484e65685d5198d48461d38b0aa403178c66251ff92be300a28fc7ef0249146628c80590a3d47ee0af81fa912b238c44a51f382b60ce28f8c7c111c619928d9c53f0b250b1613e82c4929f11dc4a74b0183fe0852574c2ab045123ae58088eb07360e9457447f784fa46cc3fb8382a3db08e44a051eb887a13ba8efc153026d477606f80c2a3b728f43f651d78da21ab28e6c6c50f2146a61778e9e862f0d4c18b4ed78e4e3b5a8d2c5351da534be3938d2ea32f1ac481347cf8f9e1f928cac48f097d4616091874b06a245fe1778348a2f709e473e517985060edc1c9517784fa0e0a876c3cb0f3136de2cd8db6a1bb1b443ab84550ca14356109872d0c61434e3a88772a1770bbc47c50b58d2e0e1a859c61711f142c61cf8c02a15f0ebc6f850ad8e7623e2855c68b0f19422e06880a2a0d7084c18a50298a6e16f2813c4230c653e4e11283389f230ed44dc4f8f85f225944dc44f189261b1c2784f8da33a16fa7c5c23924d53de625286ac9ecf212437c4f5d8166123416487bb8f761a6269dc7351a753cb63ab87189e4b1cd48cc4f238d2616ea751c7290d6e3a8a78ac65700313c263a6879a9de702ac11282b8920302cc4804ef18d7a3a7c48f91ac9dd31d447604ee18d8646b276cc74d1d813b5e35a878c9da7048c766c59d0add3b1635a8d329d831ccc1b387769d771a846ea4eb782a204c2759d2870b7a1a448bd4eaf844a18ea755c23905853a963a48239003249e41a34ea387521e3274fc6190e9223e24acc6c712b13a6e1658e7c9d2f048c8274e8384f60e849054e7d81661b1c1624e77a4be079a738c2f324d5399603e80790b69396e6ce856e9caf048c92b4e538e66465a727c6ab0569392e091874b24ad390e24980b30d8e13b271dc2f3070138d60ab81369c4b12643054e2384ca091a70fc6fb0e061e643508392830308e4871417f830205fc1c8926e9c37057c1bc4e1785f20cd2708c15302613836112863e9bff01cc2da4df9893a37221ccc39904f60e0a6fac5350aad37c614183929bdb0be438c4deb811e03126f2c2831371377610d82b09bb3057c03f4dd5875a26e26e8c719082610ca6e6c7530d9e1e5a6e4c0ab09ad371639788f89b7b21a44484db78cae1dca6d6c9d91b5936ce10282269b5b) (ReplayFast.packedGroup 6 0xe1247ec6af19560b8c87c8cb10d961b7c3338cad0d6a31cc11a8c910cae1b8c28b86870d0a222493b88fd19421d5499685f7067e177c6538acb1c862dc287cc2e30d6a31cc11a8bed21f232428ddc2f317d93bce1ca839f1de62eda87cd285184a1d1426e82e30d6a31cc3578cab23761a1434587a10f0e1e24657920b13ba19d4398823710b649ec65686e5086226f4901892509962dc43c88239059213ac87c528585c61ad463986af19560a0c1d782b50f4232bc33a8237099a1b928f2d285070946ee35786b70d6a32ac5928c730c3e0b8c98d8cb10efe1b2c36f86e304ce199c8f284c523760aca98dc6af19561e8465786750e624c6ca62529384de4a4aa6ac269044d15fe2bf8134a9a723dc4218346a9a318ec21b54cf88f213dc22e54cd8ac2138422254cb80fa01dc1558ae9004a02b2792c2271e4a08a2a64c07d00ee0baaa63c1ff042d5316398863a92eb0384060808f12e9530e3278458a983038c27f94bf83aa030aa5ec6cd0dc1486e241921aa97718dc11554b984be053c3e154b78ac2168aa5ac0e11ae952ce1f481e6a9630c4408952478976491aa57c7a1199552b60108436a95713fc68c54a987d607c2a53c3e903e1529635082b0a9470b6ca50c8371005527e0b080ed008150d63a88598a35703a4a1a464984e246aa049c095012513e632484f908b1527617d802ea937225c28c5499823606a2049c0930d59525e077853093c308044f0549589fe524e0718530a9231b3424c86aca6d71ad424785d7097946e60a991b8a55b0bcc1a692ad070910969b58424a91f1d543e54ded8f0637b2a46c2fb05fa1292a45d1d5291305cc0b79222a90f0dfca42c0e1121137d62ec8df4a907123425e54818e021c243bb47058b221d44382858ea8ff11e422c547da576279c05b8007024951ee5598607183d51e617c83ad1ca54056335877a836f40540db51718a7617dc2e750158ff2248a486c90d202945b67e6917109ca45b2a3bc7090e021dca50fc5f9143d49be079926ea8eb11ac20684e128554ad609e92b4a8e74974a38c8b10b4551be286894f2896479c3688510977b1d841888bbca86b1334056435d86ba50d4092540788ae501c22d528782124a1aa36c4b9013b020c064809ca8d70a9c356543d89c250f2a34c03908d64972a33c47b00fd519623c84fb08ad518e440805ea8c31d6c2d1545fa4ba200c0f4545d88f605842bb85ac8fcf1f9c1b0545b899610caa2cc1610b69107e0418059237a28f404e841f0221515e41c8448a7e705849f95455891216d29b5d36b0b3d4a560b19294a8a7120c21b545188fa116aa27c163288d49b60b18771091216c22d0c5a124da22b2a26c10f23ee079aa25c40f08ee10caa24c4cd0a61511e24085aca88b035425b809ca8871f4c44b8522a88305140d793dca87f1d54300879ea87b1194222543b95b21e8456b543984e601faa1bc4ff018550d642887f2a78f122424286e4a4df04f493793c6a867020c06480b6a86319d436f542f89ba146aa16c47b08ad4f7607993dca85715ac222542984da4722a13c6d30f39509624285b2a5ab012c96a54238e660be42bc4015802a007403f5421840a0c0aa0fc013003601faa0ec32b063a1c62a02c1d128094a8e8de92a2a83712140768530a833104421a541791ee234c3235415890a13dc2bb8456a827224444787e3237a49a408754118ea21d3c22d4d8f809610346c7540f863a08aaa06c2730d05502e64185d719890cb608d831f065a1c62a04c1af1949501e3688652811703a426693ff004e104405682a725e10226044808b0d5950162bd8e34a80712140ab857b0b59500601a81f10ffe200451e87c3000a04429ffc63708694ff627381b1016d4b1e24192c6a6cb09849b253fb89ca02da9fcc07500fa02b40138432a7ef10343208446a7eb074c6ba409f810612dc04f53f38076039403f479f8da61e7a9f8c397180534263008d08a7df104c21c52e3a5ba4b8a945c1d1026d2c062b48126814302849458b00a7db0a5404f53eb805a00a421b807b02354fa6016822aa7cf04044fd51a380ee468a9f2c24d03fe08629f1c27304d618ea9f0c50701854f7e26c8530a7bb07a48fb8110a7b711dc2838da0a35703bc8d553d98ad236ba716d3d91c5a0f94724435b82960d6a9ecc3db07be38a29ebc08d24454f4635293d0a7ab013c080922302d204c26f1d3b51bc639241898d60a7a7032c69e53d1856e4ee415a53cf9aaa05246e953cd896e035405153cb861e051c08753c9827a4f1e0798124a78b12142da53b3a7623af42358eda915f4ecc4578e00a7870c4c58053c1829a05146bb53bf8fca04429dec0dd2777021405e53b98c3e189491d53b782ba16d25c4c34117114ed69da8d67061a35629dac30f062237a28f9c37323e60de29d9c25904a637829d8c47308de3ab29d7c0d101b2340a951ca3d25454eb6194937c9c8b4eb4722824f1c4d4eb612e82531c054e5623d9394a75735c42b48d52a6fb187c312937ca75318b46e34ca5827e049a1bdc16306f5328e30f8621194a196465153a78e0e1c4c31086230b2a164c27b8458a74b4e943ad875d1cbd4e96733875f1dc94e8e34b85c0a743187c312939f84da08aa68ec6b1084634729cecdc70aa6374a9cdc2e50dc54e6630f8623086d4e5e47187c0a72b1884311857708b5))) (q (ReplayFast.packedGroup 6 0x565620e8e0cab2705840fd53218e7e4c82ac8c6cf0ca1563e240843a864f1eac09e8326ab1b15e42d5555d8a6e5572482c5371209562e24e84d6ab13244c21188830979561e30c86bf09262322856c619215956164de936d0cce3abaac1c7e3112156060b583d2990317642ea8c80aae30bcc3939570a8e711d4a39557fa3761c62aadc7270a6a556a34ac6950dea0e12ab8c5352ae1158e2b188f8aafb17843f5557b8baa40a2a88c5d52a2155e62119482aaef11cc28d55758e9e1942ab9c6c7119155c63a591a6aadf16748ad5271a33e22dc1cd85d524e1205e02880530ca908ee11d88170fe1381639f8e04aadb17a454255558a6e555291bd2370a3555ae05b92bd03d1556e30c955aaad31074245809709b128fe015802d147d27d617989f50e96257a98dc735263542962a990a4aacf186435f88c884c3098419855658a761c628cac6bf246934ee2e99194814f0efc39a8e0d1d5e08947c98d3b27c6120c15c80a723dd558e016842f0c7d556639095589e7710dc26d4f399e7612d479c556190b21704aafc69311f155768939120aab71d1c47c55598c321cec9af54f185f653c2aabc6cf0ea6194aa96c27711914d064d98e7ca24f22ec46088f924f61a541c351218ba654b245cc8b92681104614284109f5744847d59126aaab124c2e055438ba6123caa154f1850253c2aa9c6ab056d104630f8e0d08225532a85d50b0305554601f803b0571553e05480a501793b3639e8eccaa9b383475784830865552e24c84d6aa9300ac0c15125a50e060a7c9c7351f253cf689284b71e7954a62e99528a1771cfc85d463da89618f2aa3c07900e60baaaa2c0e70159550e907952c8d731ae4464554184de0baaa9fcf81203e06cc8435121a24e15442aa9120aa7b3e2481281b321513ffe1ed8f6f9ffe41340d88f6e9fff06bc0d68fb29eff3db47bf4ffd84420cc27d5cffd0a9e3ffa7bfd07f203a06cc7bf4f6d9f5641140d88f6caa773e8488881b320753d6e7e98fed03663d6a783cf211dde06cc7834de587663792a9cc5370bd2124c2e14f6b83623daaa9bc07500e60de28c9c735232554d62aa90108993132435655338c321d2411c94d2aa531cac21195292a5b14dca96553185de35f2a97c64311062802a96c48f0b8154ae40e88c6aa534c9c31943458a6e1cac30b84230ba60d12208c4110d59549e34f84d2aa4b104421c552384de0de21a2c48f20b643dc2e08345068635f2a90c481086d547e3a78652aa3b06a40738950aa373ec484281ad2095464e8cc91930c7554662088432aa2f06a4a8ac15d0235544e90785c09b171a8435286ab1b1528de03d8a36a24f449c80085532245544629b85c0aa1f013c02681e0aa1b10642a2550b804e15129afc53711ed464e10f91928c7f18fc9af8226aa130b8c371550784720d1c1619505a406211a98cc6fb263137761408ddcaa0703e40995501a67604dc0a88334a9ff1b1c166827929d153f624e817ea9f70b2c37254f98d5e1c9431854f7a6e653d62a084a70b9d53ce24e80ab09b101b601f806f007a01b48e28330882f00b420b949ca9e3086c10654ef87a605ac1e654eda9da1c5c2e754ed8b9e1c042a0833304364dcaa75c27d123a462c1c354e989261eec73e54e785060ac2a72c3a3059a09e449654e38e9a1e62a70c659003133f667e89dc836f1b142f980b3036e1e4291dc2b724760ad26abc48f0bae355a8d8c6c504fa232442d88bd23620e1a98ec2f1073a4c72a6fc72d10b62164321883d0c621d7418a4f5d8d8e3d72a0bc619282d50060a29400a61b19fc986417f8f0605fa958c61925611096236842481171214045441f828a107a9eec13f27b916860a485a09b1f118c6c7435d82820d72050c24d01410cb60ad832ca9bb11e42d652f9828e4be245cc5e911713b4e3a58ed292cb1e0c4b2496b80a625aa142c3bf050952e623a94b8a96f119ca5b52478192491a6fac7271be9508e3c19422a6e34dc4617530580da4c12975c27325d523663a488d8a34b11fc2984eb38e964692525c5eb1d65243e2f5890e920b1cac525426184c22412a6dc2f326395276367949ca99b119ca6654b1828e52c28dcc04f23714fb606993eca7f7033c9fd53fd819e4ff29fbc46f27ed2c060a18b00813f033c04f53c3849a4f0aa6cc14502214bde12992f6a607095c981525f8906497a479c0db11e515fe0ab857ea98711f4a6154bb84da52ea27cc47d09f118d61368634a84b0584a12540f84d6503a94ac27325294ffe24193fea533099c94c535789364d5a9f0c1d527c14bb60ad92eca6831afc9a0527588f249d205cc0c901712ba61348ae89dc317cc77048f18e8223c2417c751105d239609e88e4867f1d5419f48df8826237a047c0e1011d4db623b936ca9af12049cc4e0d8e6a38326d0c4771b4113ce23c84f2937b11dc4de49a5807e2692a4ec75326c13eae0d681af1f5546ee17e949ca1f305bc9144945a376314247ed0f911fa31443578cab0f4a1e8c6578cb10e9a19d44a24e438bd2390a9aec74d13d54c6e33b8430850b1cd4112922f26ba0a14140802f05fa045c19c50f991fa314487c86af19563abc33a91baa50b1e9462851bb8f4a32ba47ec8fd21f31adc59248fda1f232c436588fd184a0a0c1d78ef3878a23ea47ec8fd10b61abc65582e30d6a31cc3458ef32376) (q (ReplayFast.packedGroup 6 0x8e442c92c3068d3a7617190269d2f14dc29a8cb89c9b247c3c841ed9222242c47c88b71e4507ae0f5805503d9151e39f823900321d741a342f5a4124abc00c401180221d6417a85470b5630a429a859d0f4230ec36589f12506177c2fd8c37183e1afc221890722a6195ca6786dc8a8f0bd400895b70de1125e13c91ec892b48f4a6084d685eb0bd40084317890e14c217ac49505ea151c3ce83170d92125c1de82e32bf2542420195510dbe07dc0fc8487272601fc4f4c7a114fd125e17b87a11c9a2cda18bc2f70eb216ac3ce8497062e57e40f991df0f42330474b8ad8862f0bdc3d08317166d151e24a82f513d21e743d08a7b14fe151c3648e4d166e0ef417195f908061b7c0fb81f9272619b403f4e4d8d921e741d083170c2e39a466883bb0cce2f2436f835307f239322a3c79d0f42335430c8317166e0ef417195f9080607cc0fc95f315b2030c64e8e23170208e40598f98862f1cfc3ce87210eb209ec1d0838510b249ec41e88f9122e34bc2a3854b0a9a3a741dd831717913a76898912b200627b624093b693d30bdc24ac2f513d21cfc3ac95b70b564a0c3ce86cb13e2177c2ff89ed092a0ef417195f92a12100caa886df03ee07e4243939300fe2954b06893c93db1d642d584970e4209ec1d0838510b249ec47c89171a5e151c2a69131031e40424f4d5b72506125c3908bf917e61cec29a859d11ee228c4f885df0bf615b42218bea91db09f46a048a984723d7224ac7590b562ca4b068a9c85eb0bcc17a95b705ef1e845fe42f58f3a0bcc1788b8d07761d642d58bf30b3a44c41d0878b15fa58648ad401180220bd417b8c2f092a1bc63d08c3a892b14dc3909283186e556485688a3117614dca4789f11852177c769957d28f50bde17a80110e7e1e7439087a105ee332c53d8a7f0a6e17548d38395073e0e845e48b3705c657e420181f303ee07e41b18ad900fe509cae285290d9a1b8a17bc2f70e7e4a0ca478495092f1d642d586191d3a167465e449593e2177c29b872111da1ee4abd42f7a5061cfc3908759198e523c4f886190b5632e42ef85350b3a58344768ad11152181c2b6844319290bd600887210eb22fd45ea85370f422ff4a4787cb13e216ac5f987390bbe1674aff4011ac2e1d64b0d82f705e60bd44f489ed0baa1e8461d9283291e27c461b85ab1852177c2ce915b0bba12b437888a3245a55f48c08c1f092e125429280112936455a378c59d0bbe0bcc37886f71da615b4221947aac37585c176879d0eb22f542ea82f1171a0eec3d08bfd0f9627c43bf948f0df61c1cac68bf30b3a456c89883a115fa58660c595f8a7474e8c1c35617985e0bcc5fa5615a37a028a35cc48d0d7134fe3908d3eac274f9c2cc561184ce091aa13c2f30a6e582c2e186970d26257c1c3479d8f4a1e748aec7a118c51e763d2948f18ae457462c94270f394c86990890a8f3b1e948ae8c59291e315c2ce853517ba1cfcb0788a30ada3b4c55e87cb0ea6317c221879cac1f48b4abd515d8f4a58143d2948f18ae457462c960f284f177c2f09427188d583e3d2915d18b22f74179948f18ae14d43ac85ab0e42583455e87cb0ea6317c74f88bb2afa1e7662386d30c0e1e728aec7a5291e315c3ac85ab22ba177c4f8515d8f4a2f742ce960d157a17fc8ae560d85e6167429a873f0e423b4c74e8d9cac170bcc893560985c608d2465c8cb063153ee32b851729f5581e89085eb0f72248c8e6560582ee302ab01c8f9117616ea813c6b1204e28641078657294a1b7aa6fc2f1073a4c7410994dea657108c9958a18ac03467c463471f96f62d9438f8b72aabf262489388592abe170aaffce9d224e23e42e18859216957f689a908103623eb27e5c6670dbd3506363848d24691eee05986c7059625e473e8d410f7537ae3c085db1dbe37ac7e555dd8742577469755fbaae622f2afac5d50706217493d87b9122e57d2ab9c4932ae557e61de95f785c6101aafac78d0d125442af9c18b231d57c635082b4abdf176c9a646478d7a191aaf6c5e3159d1cf639085350b3a1cf473f88f8abd7176ca7955e98dd245daaf3c3a1165957968cf8384abc706a40438182abc31c845b985350e7a17648d355df8eaa1c62aeed2732519576e53f8a7b005d57662ec8be2abaf0c8438c55d5832e173aae9c5f726593aae13c82cd1d5557468b8869f2b51540e01f803d067140e60a8950288ab11549b04f9fa0ea40e40d68f9eab9f0b348bd52338c321b0411c9232aa5b220c32186170d6254b450055cd88462f0aae5c5f119715726991843b08fe1b72908c39b2421571e2f38a84a70348b479146e18d9a14943704695a3161a529bfd37f0be24e029bfd37f159d570636295c0a33b467453655bdab7a5716ae285f30bd63252ae2cccb0bd23272ae1c1e1011a0302ae0c6c316d556fe1d283a715ed56f656c8ad10bce2b1aaddc47d0b21465630c8493232956e6a438234ab6f1d542fb879aab6b17ec4c055b38bbe3732ad8c6050f3556be016828aab5b1364ad5c52d086d3ebe7408faf1bd737ac8e755a98bee2792ad3cc2f2a72307a34ac69511ed569633386e0ab4705b42ed95a10bf6553c1bf4fcd816617bc7e655a18a4a552a74bc59d1d2d567e292849909a9567629284991b91566e1df8283291648bc10d90f8ab3311fc21d55978d6a320a1a1c34311f1) (ReplayFast.packedGroup 6 0xbcc39f87210eb20d1452f8ad116ea4b8c2ee8c7b0d9609f435a9031215a2cb41ca839f05c654245df86df090e15bc68485ab1d2e32e4857859d0246331483380a70207040c09c456f85c614c49c281f9126606a4194840a868b00441e395d30d2a1d642d582f30e7e1c841a285fb094656d46e6870b0e1257542e2879d2412216c42c92772586151c65e856f15a91e764c78b6515ca2decaf082e3014e1cf61cf8b428b8b0bcc39f87210c2e1714904885b10b249dc47c94e10a6a32f22e2cb6516e62b9429a82e3215d0d163658011078e0bcc39f87210e7a09f43ce834515822b3c5638ad3153a1ad429a86c7091a0b8c9948fcb0c322b521a2c79d0d9600441e3834505c61b7c195c011078e1b2ca848d1905c60ef43ac85ab090e14c49c2807500e607e4499840b24360ddc706832b06520c7465d8c970d06471c0d4859d0b8a3f321a2c7590b562c6c5949157068a2c7c59886b50b3a1a4c3dd8fca8f3b1b2c00883c70efe1d6430b862722ae0ef417195090dbe121c298938500ea01cc0fc82b512661a0c20586a505021d4c1bb936113e6507239ec72116ca2dcc57295e10a6a0ef41719509073e42bc36f848716862dec9c2822512651a5617987210d6e0e8413d8385215a216c42c85d924ee4b0c4528b65158231dc2a38eb32b6632122b7c5350b3a048c4544343802237ac1e389a105e60d0c5688b750d9609f434a885b10b249dc96188a50a8e331c3a98dcd0bbe3acc2b78cb91a12325234aca5f14ba3a0c8588b2d120e2efa2b7c0b30d8e216c42c9203111249dc9618e7d0592151c1658231198e1b8c32a851723d50d0e6f589a10eb212742ed91710b5600441e3877f05e61b2cad182210f3a15bc30f91cf04ee0d0c3c583a122ae2ca42ce8edc86871d642d582f30e7e0044390838510b20d0c29a859d2ab61cf447c83ef07da0eec7e58e5d06a62f121a1c8592586216c93b9203159e2dcc6498e7d0a8e0b2c1a1456f85e61cfc3908cbb15a6325c59885350b3a048c2f783a10d2a228c2b7479d85e61cfc39086171a7e455a110c3bd05c608843ce51578e7e1c8454e8b29163e14d42ce81230bde396a74dc3bd05c6241c3cec79d0dbd34fe3578617074209ec1c290ad10b62164321920311f234fc29a8657159e2dcc6498e9b0dbd37ae6f594aea15f185ca959026a15b3e9c1c2503187423a0c7d3d2730f1937ae0b68dea9d9b1b247e54deb87aa004269fc617271926860088759185e1e8461d86cb078e56a45a88ab30b5630a42ce81231bd6305c35a8d3f186a268417186df1f96195c61b88d9077a3e9a4d0c61f15661b2cad48c2902461d642d58b5116163b342fd8dcd186e18642d789a09d9b2d4413c859d1566307c2468ecd0f7618647e58c369f4f187c00883c715662d4436595a913de1bd417682ef17361cd4a8089a105c6029a4d0d5a91852048c2ce87590b561e040088b0b1d9a307c2fd84a31b9a1ab461b8239134240c2766c2790a6a1b1c2f786b9114e3b3269fc59d084637d444e88990c86228469f8eb32b6630da6f5c7a118760f1c5598b510d961e04ad18c1f016637ac3c58faf07de0fb41dd86e3173634641a98fa69b471794a13490785c61b7ca848487077a02ac29791571266464420548a985e616bc9048da312bd1e7617185db0156492ca798933050252ea216c83d06290d0e7e58cbc8443176c171849d2b3a3724055924b29e611fc49986a105020f54ac282250442527434186de80230d0c008879d085a4a0c5fc93510f96523c39d85df0e162fcc85785350b3a2bf435b88a917ea583c451856d087a110c5f593510c0e4a0c5fc86190d9627344e483b126c623ec0b784a5169609dc85686c12a862f8a454d48f17e64d442ef928317f21cec365817d0bf62ab45f586bf088615b448388a70cae222436e8b4b0a2e02cc277442d85ee0d0e008879d07621e740088343085a1c7e857870b0f9518fe032811a868b2b9454e8b1b16662c7c35a861911510d0e38f801126c61e74216873f0e421d649a886cb291e4a0c70f85df11f616ac0bb816b04921aac3058e970b5e0d1431f894f068642b611a8525296a143a38fd0ad0e3d3b4e13791ee8e3f004417c950313721a940bb842d02d61e749b1873f0f061c843ac9351291e4a0c2ef958d1d2e16bc3058249068a1c7c1a1c5dd25c64d5c2de88bb1d4241441a190f28e3f1a8411a852526360ba48f680531b150d16008879d085a4d44a47860b1d2e177c94186a10f061d6495785dd2b924b8c38f93570b7a22f445d9277114a0d145698ed319750d161a294e119094d5eab78cb88e3f1c7c5ba52af8d4208d429282e705d21b749b78d8aa15b004470f842da15a1e842ea85370b6e00443ce8721076210b45e493570bba4abc59b82e30efa57e29abcbc926422cdc7518911121642ec45b86930b814c86171924ca55f0ea47518e85264110b6008879d07624d8c85687a10baa29fc53d85b70eb237944dc8b81166e09dc35086ab051205bc35b95db085a17746448ea12a861b1c3608c9d19aa114c9b087570b5655bc660442da3da4d5c0ca842ca3db455c201840503ee4a3a216c52d085a134a8abc36506c64a3c03f852f0dc53e663ab8f98a2a7114420d50ada95e05dc0084f998cce1b249b084e913c218f2796c53b1e593d76a25914e9e4709aca529392868f))))) (q (q (q (ReplayFast.packedGroup 6 0x32faaa8c73316fd396e17981230e96396aa0ec1232369228e3998cae865f02ac38086ff0dfa1becaf58df9065e11fca0e83651145550e2ec8a1909c61e32a79c607130151360a2944c88a7114c9b048898e661cd466780110e6a32aa277c88b09dd0cbe2ed83bb015637e4af5847f111206a419781191147293415c4889877607dc0fc88a289e322f444484f0a9db11442cc54e1878e1f2a70fc3c5075a387aa6fd2030589526e398949a99c702cc67154cf85c6528633a86e4851f0a3c25f549b8d961d3431c5397a72e198aa3dc927264e465aa1cc5db231d509e23d845aa81f128c2fd85cea74713f43565393877a0b8c925527f85c60ad231cc675286224d431c86dd24fe1dd2892c09322494e360468182a6df121ca1c535f8bfe4d729abc607130d4d468d18686a6830f1c4bf532b85de1cbc47b525184c64942970c7ef102a4b82994c08301694c6e3d287a319ad4c1624c852509a531a611c8c68885b3a8c1d48213085a24428bcd58122f1178629c85e114d946568ca890aa5a3123c46452af873e0e6c5d44f2385be3c8a8e7c781239d49ce032930492071d0c4814df98bb637e28cbc72b232d191e3a08646a4af1d54ad84a198e56286286ac6b321a9486e102940e8a270d3c28950b586c642d250ec6b321aa084c50e520dab8603840f0434785e60d1c7e651ed82c60de28f5c27d241a3f328e0c40b05c625428cec5d92ae146461e385ff13e1113e333844e9ecf0bcc29a81231ecd113e3ab86c921ba1b7c36e865105d2113c2984687890a14c20f6c5370baa07b43c686870d1223e445d91808d2b14dc34a517f8ea6564274dc2e31d3545ee249827b265145c613e93411f99455e292850a9ecf3d9c1a450b584da0cc2818c6b720611e6e1e5879aa15f1b2ca844e9ba4961a8474d456f877615ba4f9c3bb03ee27ca6ffc0771bfd419e8cf92089ffb1d541e395b09f9b0bcc5114fcb8d9a128c0ba816d02e20e1c911827723c53ebe07992569f330634aa94f79881e10d2702d18b245a3812796c6cd0a1d3b7635e88c88d731b0c35c4eb38d92569272ed4a103cd395e3668f789c0b42d42e14deb85c63b326afc69f09b134fe362827d119134de21688589a6314a4337807e9a3b0f54afc4a7b9a6e1e4252ec90d0bce46724f9c365065527263f98126934349ec492885d0f7214e42f187910d1e170a3eac6cd0fa9243636185e70f21241e13e8ae292071b0c2f6879091a724348af48a98d3e1b7a453c2a10d59228e0c28ffd00fd22868fc840a909303eca8a47638c324b4400c459d8cda1d5c364844f0ca10cae1ea840485ef02cc6984221814a127c26b40a782a204d2008c0a7072a1e941218bdd00221c841108bf50f422ff41e28b4b17aa09f4afa4221848600443d28bdd05ee0f145ea8b4b04fa029c1f783950e420ef41dd8afd171a1adc98e82f110b242b4a6f85d12bb22fdc24e86cb1f9645c45fc955b17e5029e3d2824317ba004439082f7078a2d2c5ea827d014e2fd42ea95f5073e0e845c68afd04422f8c35a848f224222f436582e32a12190c4418517204e12f4aca8bf6844327344e48692814f090c00887a517ba0bdc1e28bd5169609f4390822117c6576435a95dd15fa029c5c6839f05e242b2053c24317c61b2cad48bf30b3a14d43d28bdd00220f1c5568b4b139a1c8417186df0cae34745fb832b014e1c2cada422184860bdc36595a917e6167400887a517ba1d6436595a90b560f1c55683c517aa2d2c3bf82212b462bf45f583a101663eba17bc24305ed1be624e85db29d9151e05984f0867b0d4c8bf4243867a1e9412180110f42318c5ae83c9157a151c62c86f918ae1d8c2f2960f1145207e14182ea8df31b2c68489e50eaa311c2ef95390d8e02cc45e8ce32406222493b851709e21b8c36e843d0596195c16380190462195462f454782ee090e45387a5067a22846058a0b14121cfc3908b5d04fa05b462c85370baa38141cf83a1174a2c542a38c5d050a3abc62186b5091e1b2c333824318bd151e3d2833d0a6e302c4508b5d04fa0bcc39f87210c2e1abc37c935f103e212446995730a8e311c62f86070ea62602453c33d07960042450c33d079a00420bfc5cd02fd1eee13e90ac8f3b188479642438d8208e430c923326520b2c12191c08c7f1b34adc4455a55e56e422a860c867b18fc008833d078a1e842ea8b8107862b6453d89e90a6e16dc3c18721072205cc0b792230f3a322435a9121117a22ec3219277113622943b18cc10f7633444508cd50c321b0400c90bb2a86195c5e482791d5e2cda450c6c90cce3e6435690dd005a12aa3ddc72126551e765c08ad90b6e1e0c9909491166e3274ade860f1a9e1adc13c87eb0166352cafd47638e7e16742f28e5688ab1d5c22a463f867a00441e28177295d0d0e00e863e867b1cfc39083430a6e0cf434ac5d50b891a4e36589068b8b0bccb059561274515be171924b068b1a84483433d8e7e00443d08c3b078e2d44559833d182e0d14614859d0bca34146af8e56867b00441e38ab316a21b2c2ea85370b6e1cfc3908345185216742f28e57114e228c4509203245a240cad385bb0a4a08d434b868f0d261b74165935f0cae0b0c19e8762868b1b2c2db8d0913ca307cad385df0d8e02cc45e8ce32406145ca8486e316160b2c8bd4343934237ac1a18011078e) (ReplayFast.packedGroup 6 0x83c9dc833b24764d8c0b58fb119ae0f145fd837316fe52d463083510d5e0e947cc92311f4a4364245883f057e0af27d8d3210f4631827cdd31b18c13e6636591d49403021c01744119f363f2c64381771992175c3c1828307663e6c7e58a7714e605dc6648f99190e123c2df88bd0c86220c65784111402333a7cccde51f32335c1e48ad71f3605dc66485df13ca2caa7cccf9b14ee0ecc5398fcb02ee332417c828f05061e0c0b5817302de522c56b92230bd63ec464d8e5704363e648cd4fb1990e332414784dd0d8612ac20c87190e7229ec6574f9b8766379436586c90d9a335c6698b7f193605dc0b5934515ae353cade8fb1016631841718ddd17f6092411c8f9a9f9729dc539959a9f631e3c98d4e9d8f02559242fc6f70dde217c4c44dad8be61e42645c28f007e00f419b48c1851e4c4408b92392335194e3338dad0ca51cce80385552271197624c91568c5f4784123428f851e004439944218842197431748898d961b72399ce9d11121abc4608733051e185c38d86fb13d6177c5f6873f184a2dc41798c8b2abe324429c8d0919413a7674e8ca719222dc439986cb1182309414786fb04fa1e9462894e115961e5cad48bed0166177c65082f328393a7639986fb2b6a329a3fdc7fb0b85387e2f48c8b89262bfc42d88bd0b861bdc4c448c1851e322c94247fb91821fec0dc4c8b9c3e1cca278c0b32ada17a42784b6988fa1162593c49d2b0929d6101828a94e3134c0d384d4943f130c36e499f8dba525c36f47338e660a3c451c011196122560de91dc91170a7c069829a8f6b053406c899e8e6b190c50c47338f420a3a37ec7d52b4208d4ace80e724851ae60ca84d2868b12742ed8a1e851f228c399828f19ad0cbe2f49594851f1ccc197828f068a2fec3a286ff0dfa1ae464d949104ee2cd465788890c2e1cd438d870116fe1b148d685df111657bc0b58cc9187214dc1d0895e8d731ccc19786b90d8646b45fd46b98e660a3c38085df0bce57bc66443458e660a3c5b48c6107720b8c5398a770d720d1415a46b981560a3a25ed10b1f620aec873428f851e1ae43998caf190e17645388a7511121c6c25e8cc9091e1ed456b85eb124e4e5c45e86912a591ed63998889195e321c2ec848f0d5e185c0b58c3923622dfa25ec733097a05b456b44bd8e660a3c0bb8c3916d231846438caf065e222438d87b5118e2fec8cf8a7314ee3b841798fcb19350a3e3998caf190e176444486af0e362cd4147878d074230e40b58b7f15ae2fec3a2960708ab05dc664428f8e662cd46578889190e108c2ec86af0c2e244c3218883232e286422a8211051e12f42478cc9248a1ccc44486170d5e244c6578c870bb2108c59a8643232e0a3c50c888308aa084425e848f1992242c8cf8bfb24162c9a35cc73316d20eec63044bd9106232425e84bf0d7a11cc06a8663112a1482147c883091a0a3c35c47b585c60ee481344558d2e0a3a1bac27906e90cbe3998b6918c229cc53b8caf123a1ed48c588890d5e1c6c1dd84550f1a55642ec8cc9190e05dc1978c39251a2cd222ac73316d231845398a77195e247491688a30e6a1bfc37e878b19163324ae38c9b0d9a3a742b79491166a0e8461c816b050e115274eccc9195e24749169121190d322e3998b6918c20eec65789210c86222438d8c8b190e491474e8b34a48b0e845934c8b8e662da463083bb14e629dc0bb832f18720e8459a4be78aa6400a5b4c8a30e664c6a451c7330df6228c5b48be707363324a7d8ad713d656d42ef8c9b16fe02cc36391770fee216c1f594de97cf1ccc6308c8b17ce2da436587330df646444f595a90bbe2fec56b8cbf16fe46d6179812304fa02cc8da4c8b91461ccc6644be791461ccc66487330df656d464d4b6991461ccc6648b2782ee30e2451c733195e55445b48b271146124c39995590d96222435786170e361bec53b8a7318722f9c8c09595117a0e541d38643110655cc59a82772b3628046434be78bbe17a49228ad696d32c9c45187332ab2222435786170e360e6c3c6891315fe2dfa593c733195e318445187330df61f2c4f585df09264604460927b2af92bfe13e95729147228c3998ad715fe1beca794aff8e66326a451c8a30e66342464d48a391462bfc593952495ff14dc3998b2b035655642db88890d5e1c6c37d85bd117a1ee43219277122a1e341ca839b13d6182c57f8c6111121bec4f586cb0e661c6ca84960905c613dc36f8ddd204e195c9b08be716d2006464555258e662cd445181ab0e6655642db86cb11121cd437f8c9b187232fc8ea923f17f616bca9285dd190e048c211905a964f1ccc595955912362c9aaacc5d5195d2c9e3998b2b164e32ba595c5e5197d2c9e3998c390df6564444486af0e3655641d3878d121622dcabd4aff92362c9c5958da315fd56563f585d51a65449e89385c2ab230f143e554fb8bfe27aa6d1c74b1b45350628794850469222e29284990d9a0dfc285954f26da567a276c6b10d8a185c059848d1a8217cc3e48375118e222c4158a1909da53ec73e558da94a1b8a5c8cb91218156162ed84d2a72f123c2e985370d62108c30b947b124e241445e88bb0c86220c464889b143212fc25e86bd0ab6096423980d502924e5a4afc2f312be482aabec3c52adf30e45bf920917f55586ada8cc8aab31ccc63055538246)) (q (ReplayFast.packedGroup 6 0x14d42e881211872347466b89f3178e0bc44d349f38d9a4c6c6308cd712ba06e465787270ba2227c0908c3914ee29cc5fd89f305e640c47788b3519a60b8ca8488e71a621b7a28cd31b18c206e465785d1113e048461c818b0a31347615f8cc9037232bc39385d1113e2b5c0908c390bf655840cb81911b9a1bec385873919a62fec30c8d3692bb0afc0dc8caf0e4e174444f8ad7024230e42ef895d19ae373466986191a3a32fc2f78747193655840cb81910df61c2c5fd8d37aae23d9c1cf834f066a2f1a68ec5df12ba4cb466b495d857e33240dc8caf0ba2227c56b812118721e3c2f885f3263632fc64d8c612be61466aee8d1d166906e65bf889f15ae2fec0908c3904fa0afc66482f70ff2482442d927b2406249428c8cd712ba326c05986c7059208e46698dcd0bbe17dcaa981b88a330afc66486c51dc214648d64b2b8e12172c3cb495da81e1c24ab0489f857e05b466443478e920d1a318d31d231a240a25fc5371b890e0e13e8e7d13660e0a1c6c0a509b10afeaac82bf15ae0e34630931b024230e41cd833f197e2fecab88cae857f0e34630931b05ee1ee415f8f9a871b227c25f8bc716fe0e343188cd6913f2cd40908c3904f60e845fd82f3070a49ec48b95591a5e32ba2e1c6f30b851bd637986e70dda1bd48d344bf897e2cac4ae8c86897f16dc44f84bf190d2cae0908c3907360e841cf8c61166a227c5e344bf895a177425f495d85ee1ee48908cae913f29dc539856e897f0efc657872705ee1ee425686b50bb21e34742890b0f9244eca25913f097e227c64d918f2242332244fc1211872159e4768b7e897f12fc04b86b50e4e17643c6890b1d0a0a3c17b889f197e14d46fa85670ab615842b4881d0216452482582ed03520cd40af928a897f176474286b50e4e0bdc44f8885024230e469d84bf19921a5c2468c9b231e32fc29a8df50ace257c5fd49558c42187c341438d97f62dfc1718729024230e41cf90b110b649ec93b8917124a0e344aa878d0bae321a318c12118720e7c39490b110b649dc93d8bfb071a245c3c68643077a0b8c36595090dbe121c32b801919a61d4c7668ccf0c62083c49980ab190e4e142eb9560871b1ad464382e327261a841c686df1e2a334a4aac745121a08d464d47c9883a108c7068cce8c7b496c0f845198be2326c8c78cbe88ab326c5fd8ad719ae3b8448e918b024230e49048b7e871b1abc35b8ccf1bd62cd21b1c6b10e4a175c3c642f790ba0484ab742c38c2e1ac424687c8857b3f3411c89b30585098617890b1073e1ca469b413384da08a2090c45502660ed45e38729072a0af459a86b70c7a335c130816b15ae0d8c6ab8c87071a29cc53b816f02e6488c0908c610f06524464d8d4f16fe0bdca7f43639f321d545954133857a2cd4130863d19ae048435b8c6106c639a40b58ad702de2dfc16694ff220a326caa394b5287e4a040998fad21020d560d6904685230ccc13291f284c30af459a812118c218f466b8b7f059a2fec1c7838b02d62b5c0b783630522062c0c3818506aa47ec0fd81532a8e257487f826106a22f1a1aac6b7059a031ca9b80eb01da38ac87f910b1e5e3fdc88394ff06a20d542eb94130a310a4659a8c6116fe0b3456b82911de635d4a5a953712a93bce7798d6f0262551c4aa4ef387d21e7ca9b9541206e06b47ce479f9f4a06b481f4291966a31845bf82cd17f62b5c8399547296a04c41484363857a0e9c59a42919f0254fc80f80b30246326c3008cbe82430a4464382bd166a18f466b86b7078a29dc539816b02de05cc1d88ad726c600bc91495590242025c780818b032232bc3938363178e3bcc1d49563085e0cbc37d870109aa326c20d84f70f3d0d8e53b8a73078a0ec49b19229005e0af414782f906720cd41b18229085e464c26a86db080d3c0604b9363057a2cd48998299052e432c8878269045210bc26c412182d62b5c1d8816f078a0af459a8fb1204e0ea45e382f902423d3c0c3818d2a9e424419a8fbb06ca3f2a090c2f914ee29cc0b7817307624d8c017816b15ae0af40ca81911e020cd419c836306ca08a45fd8131085e464c7858f4b28aa04844b18f4ca04f44cc0ca8f409f630f1437d87ca852318f466b83c50b6e0af425685d702d605bc0b98ad705223ec40c38195015a486484880731f763f2e0d6813120a10a4631e8cd7078a175c1d8848f057a2cd47e5913307522f1c1478f9105221a8438487989f9716dc25685dc85230af459a86b707520a4414b8bc705f2471c5bf8bfb2466334a7d8c3c50bba3d3a31ecfb10bd618f27d8cbfb16fe1d148e6891d245a3e6eabd8cae9de7333c9b182bd166a2f1c11683a90426430238fc8b722fa16fc2de868f0dde1e42328c6bf242918f60b58ad688231b2c77942bd97f6194466b82bd19a611542088bc705de05ac56b87290bd63bc429b8cae857b18f415e8deb199d194638f863d876e2fec15e8ccf08222f1c1418c6106e60e941a88f9b0d963ec43a9866709d219444f0922f0c793ec65bf8bfb19a608e431790d8857b0edc15e483f907a48c215ec16b15ae11545fd883f19ae1d1415e8c8716fe581c657483f907e1c7e1e2871e9f33177c2f4879f193520fe630816b15ae10445e382bd190e1ac439683a502ee33246ab82bf8bbe4cb459542bd88222f1c39686270c2e0a0c917924d0156) (q (ReplayFast.packedGroup 6 0x21406380bc96771184942846916733e947544aab8e2a1bfc1548335277125b6079896c9523190475e4a8f8d463c5490c4a8da3360a3404d4a8b92d63aa20b4c1692445196e58b865b1441285e06580d71a49285634d90af1c5a1b7a4edc2671a6d26de32c81209333187c3108071002e1a0a4b9c69b0dc603b4986424384862ff24b8c03d0c4a188c04680fb005d1cee13d90ac86ef33247cc42bda5761ff40f3424384862e02122cd891b5e19046cd42438c4218941248243048a0f3470782392429091612186210c4a09241228a17142a2f7c90483d31c1d091612186210c4a092412283771c0e383c1e9838b037e382c1ed8db4848718843128249048a090c15e873b0762382c2058e030efa061c4b8829719d91cee121837784721884545899929110af61218621057a266411c8a8b29110af63108625049209147038e0f057a0f0c1f783f7296a34841bb8a91151e52221bbcdb51c16091470387070e2a1bfc3bb93e705c636248cd81ad06662aac6f04243848630ea15ec7590eba1d7c71391f31c39090e12182f30c420af41ca8a2310b649dc00c8cd4857b09141be83770dfe0914121827d06fa1c5416582e323360ccc39d86c115f20af239dc61f0c42336c59d89f917990dde205840303e60f52121c6210c4a092412287070d361bfc32b87750dbe0b8c59c82431c1e0fbc1d08e0a84871c1c37f82450cae1dd43108b8504862a32122c9db048a0ddc66e83f31d4d0dde122869b0dbe32dc137873b02c60ddc38a8c070d4a276c1f98393059609141a7869b0c3e1b7417182e9002e1214947929d12e6441c4db4cb784de301c39d816313b6091434d87150c3e188437f83672a061b741748485251e32dc94e4cdd848a3e62603c9db048a44e25c2ccdd180e08e45c2473b8dfe1c1c122877313b60d3c34d86a50e2a188489c86df05960fcc171873aa54301ec03e8378a52f01ec03e83709d7f4a5c75f5291a522372a94bcedb0c823862948cdb50c82377a942c46f08ea3ac2935c6210c4a4d9a6f9c4591d5132d6754862d1be532ce67d8d070aa63392546c61f0c4232d465949db951a3e3c4ed4a8d848a1c1c37f87731b89276e122869b0dbe1c1c36e92e501de4a4c00b8dc49333276c5468239133149969ce8d54a4b73e046ef524587c20f8c6dc520982f205ec91150e78aa6359a797c72b21cd31a67978e3897bf31a45ef515787d6371a50ec155002a35ba122ca1d0c421894139824524112876a7791570cae0d3c352861f06ce0fcc1f693a1056233445fe8bc9166e0bbc39683a9143948563108cd4a41333545c0938917f9455e310861f04e634dc341807b06f2455c1a7869b0d4a1c54a8486e305960fcc39dc39302422cdc66a8c3b17022ff439d82f304f61b04a834ef3904e0a7a4fcd0d52c024c724dbc9b71de627e28f9c489167947861398d36967b09c44aa4b398c3e188459e8b38a3631a6c36e519b8c3e1894785519399f612e475651578d360fe437151398d360fe436f4af995f2441e1d483a1173d43fe67b8e6f096e39ea873c6af2a8525c64b989712911436624489549323098c4c8406f80de01ac17550c59c7a37f414a8d0aa15f188431282e70489409e34d86e2a03f1c1c37f877687730ee420542db84b6035c16d4ff79c0e190472a4fcb899a10d27d8c61f0c4a00fc13492a104513e9631086230afa116a780c0eb1e013e6e6f0862d1c253e6634d86de917f0ea445f4b3d967a196459d4cb7951a19645484cb5996a196465b4f8f937e285a7c0d3a91b613d9e01b82571a190e36351838c95570c345554f4d8c4a188c9b94f2f9aba154c7184f15833e134a716c26713212da6310862316d10f667168dc11b760f646dc42a98c3e18941548f0b84d208a2780c1c503f53bce178872d04f6084c496882506293bc626e80c29d6f1bfc3bc8e0da74a0482702c10127ad37d61878311218937ae45181209b8b4c6c6314d3b8f42048269bc48712a934c635086de9a530a3ca818f8e9a3b034466bc14503cd334e2429296999f00440904cc98cfe1a0403f4cbfa2e63f3c272916e995f14ec9a64c9b8eaa14ec59a465189461942643c06500d24d742da4c618d9a014c026849924c930e63678753102d2fee36684f50db92f1e335957486eb1adc1ba4b7f807e50a259ac04f00a6166256bcd29016d1e76029853b0f021c643ce8623244601c422c4a778f4a0482539d4eb239927ce041956a934f0d0411f49a181f23ada4aec05328cd227e24c84cd081e143a164d26b2a0a0b223dec1cf27cd1a4689d90090aa64512163d3f10f7a5392160c2c70d220b02442c2ef0e5e0d44a6947c98d820af239ac7431341194636985148acf178c29c89a11c0a0e1c48e92908a331cd449044ed88f2116a254d18d2519115617887292159113e3a185f10f210bde09192ac857f1d1c32841b9851e1e0435184a92afd048617b8cbf0242342428c412185ee32fc4ae82bf199206e465785db113e2b5c64d845519ae4c6c6308c870d6a2dfc3618c87091a048461c827d09da333c2278cd30c32460c4944455857e332417b95d3197d0bde15f8cc90372176c6438caf0ba2227c0908c39134e326c22a8567073e0bdc5e345678d6a1c9c0908c390f1a1bd42b3890a85ef1ad417b8885024230e41d0839b166a31843e494830a2e42ba4d3c1b9195e) (ReplayFast.packedGroup 6 0x1bc69a808301360a3403580ef04de466c6f78299106639ba037cbcd143a003c51e804d0cc602346f78a8d1b8e0514951810f051a0a640788e6f24460fe40374bcd81a203246e38d35151b057c1ff81bd25012876182937d1bde0c4c7378a1d01a2299e0c48dc6943b01ac077800f237a299c04d8083143a34d2533c30526fa37bc03586db1d7a096415680350426299c09d81631d624a143ad91f094cf0c149be8def062639bc1fc806b04de1b6c1098ebd04b20ab401a861f24ce1d640c48dc7028a47c45338c0090670fe417544419c621b6c75e42ad809249ac70941a789ba14820cec4b9014501ae035902680db187c312828d052a48e46f7406b801e202c9358e13015e46f40368d35033a33ec041806b1b8e026c146919b088237ba035c06d1a6a067467d8083001e202c9358e13015e012403591bd006a05145468def049a1f0c40081e91d2a06ac6038d731b31067613780e7033a0fe415682ea833b189430f8ae91bde49ac709800f101639bc9e1828d010e1a8c35c954480db003c405926b1c2602bc51e804d0cc637bc0368dc7028a067401d8085244603c40d38e6f0626043a0d3c6a3055a069c2699218833b49ac709800f101602bc3318def00da371c8de8cfb033a39bc1fc8833051a422c5c2d193151f065c75a483381c25502331c04d04de003c30f8625007e4df41148ae9060a0a3467d92a3027a38146cc406d801e202c9358e131bde01b467d8441831239bc0cec299278501b60ce8a8f00da39ba057cead0c3e189406d80cf01aa03647188d3519f6371c0ce8ae9151e39bc6f7806d851a4f0a035c4611065003e93587ed021600d4709804900d6366409e806d15161efc0078ead01aa2e1467d400f801e384c0358d99027a01b401a80490fda2a2c3df80c701e602bc3318cfb01a603440648e311b8e34d4137815f07fe01349859522815f031c3f68879090a11e42438eb11d523af458085690c8206ac057844b1de234d2007ce1300d6366409e806d006a01243f68a8b0f7e031c085844119f62e140078eac970b1c5430f862501b603647188dc704de2ba40ce815f07fe4712007c44119f61fb40358a8b1b32384c40988790cc6121423c84871d623aa475e856925ee190400784488cc7384c0358d99027a01b401a80490fda2a2c3df80f30e0e1c5438686210dfe198c75893a712d63aa45808e95180e38c406b8ac9830e371a331ce1300d6366409e806d006a01243f68a8b0f7e237438387150e1a188437f816315923af45c2855d12d63aa432085b30eb2198a5c2c16311ca06ac74a8c0719ba38c2545cd990c42188c230883315162b2475e84691d52116422d84f709f6157475c8d3503662392564c2730ee234da545c4610e0e1c5438686210dfe2a2c75844419c2601ac6cc813d00da012401a87070e2a1c3431086ff1592110403d816302be3ac46e380d10f7e20cc545c467274e2a2a564c7d700ee031c3df883301c603b469a8dc7035a4ca2419c61f0c423c5475644419c2601ac6cc813d00da03cc0248035170a38c474a8df31a6a034c3df84610fda1c1c38a870d0c421bfc41981270aba336c4b58eb91d52077c2328441087e3ab427f8ac89067034c4198bcd1d7206bc6e381891cde0a5c1f082d29be7034c3eb932903663a545e68eb8970b01ac6cc87d7143a34d40649329180e3a5250ed3f51d2901ae3eb81551d2a3a9c0358e311be6287467d8b851a6a076405e8023026128763eb8e951d4e01ac7188a1d08c201c46f9826f02aa0fcc1b89523009e384c0248813006a187c3128ae91bde07fc126823d19923af43208ea908f611e47588ead0292383c3df4b858fae3a54753806b1c622874230815507e6548c7098049006a032499481ab026e169c75881491f4928766f9826f02aa013c50e807f035607140ec803b1b8e34d467d8b85265137ce310862300ee038407780e71a6a3ab467d80b909ba13946f94cdd81ae33746e3406b9d2a01ac06380d301ae033467d8dc71a6a02140e280bc80d7384c1278e9502aa012401a806b215e1efc0a28dc7038a3372857c46116763af413981cf143901ae709824f1d4e20cc035807500ee0b2c81382d92372455a753ce9502aa384c02480350c3e18847538e31049e0aec69a81d90262008c05e8077018e037c0718dc71d5a05143df8f1588e24ecc758877128193a9e74a83f31e2a3a9c383869b0f2d3c560e783d29d4f09bc0aa8e130092237401a837106f23a9c7568e0f1e2a3ac40a484711f4b01b43df4f158eb24e543b88ea91d7a4ecc32082530cc53a9e0aa826f06f21c1c36d92e501de251c00a857b0269383e38a861f0c4a1bfc06c80d51b8e33ec57491c29c1703640f44d89809e3812036c057049a093c1298def1c623af4154806c979b06ac5e68cdd1a6a06b46e34bcd835633746e380d70f7e530475693e1179933761fa81fa99b7157431086230aca15ac75894271d51301e1f98c071a6a32de07093f4980f06ac0d6921f1b8d01b6085826f115a1ffc737871525de371c0af83ff01d60dc48e2806d2a462dfc60387590ee23aa475894b71d72168c2ae85691b32071e0e38136980f189430f826b04521a6c6008ebd0db64e6c7568b7f1799300694293b108d203bc4ae8ea8936f26dc6004bdf84e203ac9868954979b11947544b858196034469a8cfb03b2)))) (q (q (ReplayFast.packedGroup 6 0x46c232dc24f052e0aec99944ed9db613947674491827a3eba220cde3135510861a092f887bf05a40fd438d99fe13ac687435d83961e620b4c16702d106ee0a98101037604c21acc8190fb50cee76f85691b4d0b4e1d0878c855b2e541d08aee842b1d7c09041a38c3e188c23f8fca822f3b9c763856b1b4d01be6d5806f0ac215946cd406f9d8615ac6d2400b809e040416a4005800a35b40c880051ada002c07c835900de03d401e8eb51e9a0e32005c35900de03d438386a30e261654005833b1d6a4b8c26991d9274d03d63838713009e014c2ca406f86b2085431093950af63aa46cc806f00a2384c07a8dc7055a045c75e864105a6250a08bc06f00a2384c033806906b208542bd8d990c3e188434187711ca20d044e640f5800a06146b6406f86b208542bd8d990676002c75a80051ada15741c680f101ea371c156806f027e2722037c0051ada0d6410a857b1b32002c75a833b01ea371c0ae838d022e0d749ca8ea90d461884428921325c6108426984d91ca212140d185b51cde1d6403740f58d4603d21c6c03d24460e34971435d86b208542bd8d990676002c75a93951d5200146b6815d007a1a8c30f86210c4a188c1ef8e6f24264b8c269838d09b21214017819901d202ac2da80f1022e371c03f822d0eb20d74210d26b252a2a44709435d855a092c6f78e51061a0d721efc005031e35b21acc0051ada0d640ae83de86b300146b682d32072366401e8eb106b23d3402981851d52371c2b482ad159d0f7e0028d6d007a0f7c7a680690b590f7e0058eb50d4616b424284d325c50d660028d6d00163ad435183591b8e03d60cc80f486b300146b682d3207236640058eb11d6a085431082ad15962b4456785d30ad22b0447a8ea8867700146b6803d1e990b4e10a81d71d2901be09f862106820f6c0378e1306c246fc1868dee855f12149db42ad800a35b40d6809b1a6908560028d6d042a063467d42158d461c4c00585cf1d6a025c07ac4d925c502be09f81e8813701344b8406d8c42188c276400f8b3e00442d1400b800a06446b64005800a003c728810b04b6095c7188aab1bdd00160368ead001e39440a380051b3203cc04d8cfb01ea043c3f2800b101a02ba07ac00f1ca2187c312830506220c3c6f78e6f055e08b204dc0051b3203cc023806d1d5a003c7288147021600d430f862501aa002c0878305062237bc55593a1045a38c49d9828d07ce2882005c0f3008e3ab40078e51028e00d431086230fbe1f944f3925d08c24ecc2328ea908b6157409483411c5a384a002c06d1d5a003c7288147006a013c04d80f50fca0ab40028d35008a1efc8de880b05a637bc188810f01e2002c10a82d519f6027414c9193151e39ba16ac6250c4600ec50042d380da3ab415680350136003c7288147000a34d402287bf237a03d43f2804f02161c5431286230dfe00fc1698305066a043c078802f010e33ec5c2809c85a7003c0858aab1c6201147288147006a187c312833b045a384c14682d4800b013c0028def007e3812002c0f50fca0b4c718806d1d5a0ab404d804f001e39440a380350622043c002800b1c0a1efc01d880b19f60a5410a42d3839a52d2156c0c7019e035406c8d3519f6371c0d3c08525fd03d60368ead101a03d4057c0db015e38c44c88e1281eb01b4756809b001e39440a380350e0e1bfc92e804b1d5203d423d847d1d623af43bc80f78ec2048207ac03500da3ab404d800f1ca2051c92e804b1d52224c3108623034e116204dc46108e2119459c8eb080db003c728806d1b8e026c18781891cdd026e0368dc7001e042c35187150c4a188c37f809b19f603dc6f7833701ea39bc9e88299129a252c0c593731d6a136457a8af10ba62bb207bc06d1b8e026c007810b0d4a187c3128aab01ee08b40c482b481ef003c38a810b0dfe0cd407ac06d14cd026e564806d801e39440a3810b00da035c06880cb1c6233ec69a8aab0076064c02694c11c0a378c75c8d9919b606bc7d7406d801e39441f4806c80df097c12d844080db003c728814703e2003c7288147021600d430a861f0c421ffc4008803147a496441b806b1bde2aac718825b00da0c140878361000a1d643ae87c31d7a11848f4406d801e39440858aab1c62096c0a380350c3e18843128623274208b419d822b1d7a0a34709807d25aa0b4c75482bb08b213ec69a406b900249643ff880b147a051c01a8257062252c4087836106b2001400580f701ea1cfc39087c3042a086440e86b3118e1082007c03500d60ab40378e310cc6371c0a280d7001e0f5c03687fd1002279c3f78ebd04e634dc4cc836f24d64f547098a8b049e3432036c3d714a5003e0378e310cc6371c06b814500d6145c00791bd006a1a9430f83eb0cb617440ca819707be33ec15a806d162e028c04d92a30e5a124435888cc8cb718943118eb51416314450493730baa31621efce3104ba035c15686a50c3e18840ca819719f639bc15a806d07be196c58c4a1d89ba11123f7c06f1c6209743318dc701ae051415680350fde1f0c59d8a8a9067035ca54466380de38c4035800f237a1a8c3898189030e062c7378cfb09b23ad414b80d30136020c69a94c10b9e4b8a037c00f147a187c312806f19f600ec0438ae9032637bc7378313030e371c0a2810f01e203cc911804f1b3101be5e6800f237a) (q (ReplayFast.packedGroup 6 0x1b6c4c88245007a070c438cd511a721904690403d93221c5430f803f007a322c438894d1fee26b44e793b506a20ff450648718e2a322c01e803f1c4e4e44733834113351e7636d84850e2a187c31089910f3a21c40e1803f007a2a0464589d313624e44002841d0c5a3e6c9c583411b09070e36d8161090a1c1c37f877503864b62438c0050c3e188468b8d511a42349c1a089d517fe274c3168d6904d2347a3cec6db090a0584310845f1aa229bc002861f0c424a4c7d88a810ef318b468f445f87fe09bc0269293002e386a222c485022e034c064809b018e001420e861f0c42346c6dc804d08561b6c4c88db525221114949803f24b62a02222cddf1b021c1c31086ff1b761dd41a0875d1809108625d854f18dd0e3623c93a6822f026c6748185022e33fc3108623071a343c210806d088a117a210c117084233fa222c5071a06033c6704421813633a4002841d0e0e1a8c38a86ff0316136468592e302e205d48c7879c871b339408b8cff19ce026c674805500b2001438387130c42188c2ef838d0aba164c23d8459130257cc12184210aaa062c685442199ca03cc95a87df13ce049c2f58ca6871b33940798005083a1c1c38a870d0c42188c37f945112d6344c23d8cb31a0e1594438411799ce0014206811719ca03cc210856b071a1de467081b309d611123bcc09b26aa33a21c6c56b0bbe0014206843d013633a40d58445071a06f46704421822e339c04d8ce91a1e1de467081c9119a340c06d8cef132233b42108ce519ce001420e87150dfe057c0b08aab19e232cc675833706222e22210cce501e6026c6748057018e07ec1eb83ff07fa2aac6788de308412336687809b19d21de467081c9018e50da438cca30b411de608b8ce5000a1034673809b19d20164063841d0d46033c0668d0319de1b6c68988710ef2233426c8d0b13ee18b46758aab07fe07ec0b692e293ef00142aa842910ce1fa495a47798db6344c67287070e2a1bfc03d815f02c24e9c5558cf1066e1de46838bbd19d5233604d818b19d121c60678d03013633a42ae85691a0e144e0b081e5890a16b208bc09b030a33a204dc05901a2032c0f28117275e338436d89911a2633b42158cff0c82144c6738005085633fc206809b2982339468781af0ad61d6ea2b88e48a27034408b81e5275e1b6c68980cb19c22644676842b19fe19046c480050c3e188401f8a810c5a33aa08bc0d9022e233406393f51d31045e31281e50c424de406581170a26350c4388d39000a079436d8d510c4a187c5748d1f0c5a1c1c31086ff1a4219043ad877319b11d6e36d875b1aa1144e065811710e234e400281e50db63544312861f15d2347c316803b018e188424285131a2e2644690864115064a4c693834117fd144e2428513000a032c08b88711a7210340f286db1aa2189430f8ae91a3e18b401d8059018e1c1c310804f02ae4a4c03f8d2704c634843208c9f03fe500c4f5887f1a9a090c2f6844883ff07fc02c80571032203c471823f27ca0d4c33045138196045c43881e50c4a187c5748d1f00761a6c351851513ee500c01d81170c4a079430f8ae90196347c43889f7009e137469c80050db635443168059018e1c5437f8d430a52285c690826324d601fc69381510a26345250bc005081a18b49fb8879101621b49f28429060a154c4e18d1493ef13740658d39000a079436d8d510c5a1c1c389861f1a2e27dc2428d430b2a15a465d49f78196345c00281e50db63544316861f0c4227dc6a193a70ad2330c32089911a4127de0658d17000a18b40f28057018e187c31089911a424fdc320887f1506206494992611a4d111602a8059088921c606380cb03ca045c00286db1aa2189430f8ae91a3e18b4036847910fa13dc029800b1a9a00ec38387130c3e345c2c981af2526349c4c88d2106822abc0b382d4822f045c215c4fb10f9045e0f28193032a001402693770e261a8ca6085cf001600ec042922301e2264436d86250c3e2ba406580550e0e18842cc89f709ba285c08b842b1aa635ec6ac8d5b1ae218b4320856b1985045e6d38ee7035e045a215c05500b2001430f855502221f7c3f2887710e22a4465485d708552a46002841d196a4fdc7cd4a179b5e38045488d7f1d1e3b3c0d7856b06263eba4fbc1e5009a00ec042922302ce27da4a6c005083a32d43208f9a8acf1d14179856690fb1884311947e8fe3076405e44458fe2049a11dc40d0889049611d8124822f047402a8059000a137427f84fb022e3b1c093840d0fe31fc443e844483cb035c4a681e5032a38f20f2c0d7142e2534026800503ca15549bb8d5c83cb035c4a68a1701b238dc0638ac915e207945774af1835606bc91e84ff1c812bbe564804d0076021491180f115de390427f80c095df07ac3fe89e7194a15742b5806d1c65079650b894d03ca2b2c026803b010a059c9114ac980163632548cd5129823bb2547c46524b92a36234925c9517187c3128e4515d222ba533c7fd03d128260d58d6e940349ac4a549c9a3ea028a4ccc27300810b6e1f282da92e30f94686494d81ae0344677494b8096012470a433b86763b1a4a1c14b1cbd233606c93d290a332b432c8caa8fdf00445db47bf9dca4f64767472184e647ba331c75d0241070e3838713009a4a3c0fd81c903861662002c005273211fc311861f28a6) (ReplayFast.packedGroup 6 0x43e09e810e9673057c59c4a1d81c6287211dc46304751fc607087f0994714f48a946518bf6194264fc0c92651326e1478e1699170a3c6f64c6f851e4c42199c28f06650ce61478338866b0a3c19a4737851e1cda0dec1bd26a930362fb8c9a8c6b0a3c31a4c0782b605743bd4c0585c60ebca7348318e8220c224ac1d50929300639395f497ff0a3ca804bef8d9a521a0d1c7232175022e0d1808a951f00e46c74929802e12241388d68902f4ff495e8a44821f03cc087475781b22a3a060c04d00a6030428687570c1a128c796475797de03048c78a7f009a014c28685df14be289436685d70eae29bc247898f1f1a24a23abc757102d2fbe63080c1818229fa5f2c55501e604f496d4bdf8df61c042ca4bbd9e3e428425b9098863b014c027853b178d03060608a35177a184418e8a48978f1d442ca431d8a762ef43c08053003e0084027806700d2333c3a88595178e2f7c9cc84370e62562c2bc8675133602ac113831d0ee92f7e24e84d2978f00840348a25086617645e38423179b08dc5344bc780a601348b28fc109ca458a5dec93d0be62ef4059898e977b01340278f7700a63f1403280691492333c5c48a550b5a15a48b64b8980a6013c29d94348183183c53f80c114be28d45c485d514912e26029804d197d249e493932714312e163ea82350a4a126436686230c420014a28841d0a1e567c9ac93ba8e1f005c3ea823504e21494366849906fe142cadc80e108fa472437f87130e0e25542d4870f0b252cee3ea823504e2149436684992b42134c073841d000a48fc175450982024ce46ba45038a12140c3564337851e0cda59cc3ff25012c8e95c800e9633333c5654b1782aa04c409b858b2601253649d89dd0c42016c6339347129a49448f393528cdf19bc6064af1802e4dba577c29527da002410b4ac9828e034403580fe955f10342318428952300cc06a87c0950309ac194934b25d929160d881e8943f00cc06487b2943b13ec05f4a17802e1c243b9948104e63762506c14b2965028614c80a093ef0aec87949d59a7637124e9c0cd01a63be24e7c1cf1ae526de8fb81f09363050c09349ad802e01fc94982710ee9267e00b80ef0c924a4c3ba499b8cea5312309c017009e184a4c0d1591e9e12dc8a7495f8e4e17546999510893f390c68895388443009c24f95ad04412536364852d0cda1b72122c0172a3a101a00bc01704891eee394839f0f75233e13c86c1095d209e10988568f9309f43e446998e5a41aa259c3cb12fd12c650f899e895f0ea435a8617042612cc8c384af1d46244c2a484b1119112be25784bb1de61a62259c3a90d6a231c4678875246a209c488829f09663a8a258c4b1053d24ee3648bc692731c9c2f395948b7b0bbc2de48cd8baa1c9c35a8d33124d138e21185d909c521c629b8a5c89c73a8c27191868f3b08c44ee47798e8a257a3b1c4230426433239dd37b230d16f630b92c088bf14e46ce8e4a888b0a5c85c442b8d6a355a210c4b701390f7e9ba85bc871b42648528fea848b333c52241c98d6e1cea0d0c2f10e5e176435a839f1f4e0e0208bd2712bea242c85540c1818217ac2f98a32818324e42f3893a817717ac52f4099813a139491b405588ee3de201dc7490ec5004e04d80130076061c6c0403d89ee21f201dc013031a004c01d809b00aa01640028187032606546aa8dd701e6155408887df10ee00f46dc80cd01b6346c6e7804d085653040b48dcb1bb648f4206856b143900f604d8dc11aaa004c002841d0e2a187c31286ff15d200f46d883391a360c4c0678bb91b9e1b6c92d403d802600ec063804d02d235d2009c09b00aa001420e86a5022e034c009803d007e01b405d8e331b72363471c85690182066c0d08d5d18d20ad407992db01322c8a060c005083a1a8c26c84211c7902ee01e8013022e032404d80c70176030468d93f51b85070e45a800e81831b6c0af83ff128e548a05dc03d002601c638386db1d6d00fe3838713071a165201ec013022e034c06480d50136031c6e78d3d1c6e00f472c8ed10e0e1bfc3bb8214807b057c1ff81bd03f5004e08b80d30192035404d80c70e2a00f46e78d3d1c6e0584026801300e211ec060826f07fe4a4c8f781fb007e471405d83bf06e1030638386ff00e211ec08b80d5007a034c71b80c91a7a264470c804d0136373c0b08d9f0c3e39641a08bdf1db603043ba875d136d01c600981170192035401e8d3d009a026c6e7816101a638dc34d86a30a16072494083ff00e212245ef4071822e034c06a8e3713223afc0604013807a045c06a80d31c6e032469e8991009a026c6e78161018e004c038848908f63afc06083ff07bd030608b80d501a638dc4c88e191b3e001420e86a309aa187c3108e5906822ffc5f2842317dd004e4c88e19009a05846cf80050c3e1884311845900264a4c03f8e5904d209c41a08df71db63afc3168bfe807b045c06980c9018e12142228161007a349402681c328b20ddc009c0130181070e01e811701a60324692842b088a058424287070e2613fc2cc85ac807b11140b08485022e032406380050c3e1b6c01e80530856345c6a881c31a4e26446908341048a25741348d1f0c5a2fda122c0050c3e00fc3bc89ce8387058406380050c3e09bc949803f1a3e18b44c9403d8f3a00f44c886db090a117c438403d8f3a))) (q (ReplayFast.packedGroup 6 0xaf60a4813d204502de15e80b69f5f04fc0a68fda9f4f06b47eb4fa58c4a1c547928336951b012c5464f9b820204d24dbc1cf0b5d044e4db81129f27162409c4e399c722f227c6c8e523b64ad27bcc77f0f0218327b3c6a309a93d3614783250e313cd615595449e5301240228f7a9b3b3674794825d049e4382794cd9d21a2094c8814d9d84a2097c12d90d6989708048fc4c49a0fe09448384b61861e0c4c85e4b5f87b60c3c1d5483982963d9a225c569160220e4225486590ca0eaa004c2bb001100364b18553000e00346ce4b59a3f607ec0b0877686bb0d743cb41f5825e07d25abc36708092a163a585390bae171231cc7310c711a3e0af80ed15e11a2e30f86ac8d0b17ac2ea87270d1e22f43dc9203122a248c3c688e90d161a1462f878f13aa33f45ae468f8bd614dc2ea87a10e4e2a142dd86970d121a3c3c689131216480c8be88e9089e2d646258c4919fa2d5a5accc5718be1e3c49589d496af2d845ab8b5912562d7a78fc5d52af648146974f15877a2c6a780c28f2bad334e0268cd29de71194a1542a7854e3bc610182269d7f1a8c34d850e9d7b011ca3e80b700021eca75dc0e908fe512275cc6372436371c38c4cc981c601340b18af08c9708043258051090618dc4d288a71992506275bc0d9035e12e405787fd0ffe279c8de9269281116862b480f30b413ad60b085ac9d6327841338dc29d5b00a4011828a84171c6410586ac8cd3185c30c8b310cd22cca754d09509763c6a702c96b1c0a116a5c7c2f105e62e3a753d18d29b539067208b2c9d372dcc2f18b749cbf0bc472f41f583ea059274cc4710b493a56070807e9c6738cc56c8cc10bca332a737c6372649243e3a0890e8417082c14580230605397e1778bd49cb31d0425f4e5780a2099c03f403b85de00ea728cf8d2359392e117932506da1dea722c20504592f661788bd89c87075c3064e418bc62ca271ccbbf0bc62eea71bc72b0e5e2f2a719ce332b962b42719c5eb2bd91116863844505260a6479a4445888a3ca239dc39d0e7518f612f814b0c7a0d82718ccad1922328465388b9159518b614c862d1661386614a8f469c2f1d44add8772995f195c657473b85e227e498e865710b621643bd8643107a0d3c39d4e15a5ae4b4a709d0170c5a4032707c0272b5d3816015802d060537de2f38b1e97af01f403c85ac96a72f5c11c8b529be718b423791f09bdf2f3c1778b9297b32e641778bd2970b2f641778b9e8e1f1c3c5c2863e9bdb430488a83112005376e17d82289bb301d48fe497184b625c20dcc4a70371372e0398370989f47f413282670ee931061dd8e52987f310462785d7187d31062ea85d91881371e2418413086d3716137826b0571370e19982fb23f936de07993ca9b6b13342194dad8066034c92e4dab8286119c2b4800e9b4b036c2914d9f8d1e1a34b014d9da88a12dc9744d9b8c3e1cc438c4125924e36dc4824009849e4b843ec80b5000e00240924d9982ba511a6c7c269066519a63a786690e621dd26c6c47909f6524a2b6c74f127619ac21e87730b3615b2474c6bd11d10c2630b8313061254ac319458f80aa4fbcac7858e9b171754249895f2aaa1a2c8f24d8986fe4ef4ad04d85811202b2112c3b305060be47c98225031a0ada6c0c64d237d35f624c935901c2253c2874d7b878a25fa6b8c3c51d764cfa6b6c1f903ee4c326b4c6750db9357633a8eae9ab703f4a8a47eb8a6e35f43f54caf869e1dea465c8cb230d0dde2ef8cae802f005c1bb4169802e05a2669c01719a5356600b94889aaf005c7a641b9802e06e24aec01712b9353600b949a8c73005c31c4d43802e4d0a69ec017238134e600b8e9a8adf005c2b74693802e1a4a37cc0170df105fe00b817e9a6b005cacd4d33802e53da694c01729f9349e00b91b89a4b005c87c4d21802e5232142c0170509347e00b91ba9a37005c9494d17802e4dca324c0170c91345600b934e9a23005c9ea4d0f802e4e1a683c017236514fe00b853e92cb005c4b24951802e2542526c017149933fe00b922699f7005c6b448e1802e2382678c017251d129600b84a499df005c9154cc9802e48a2643c01723a1295e00b91d293a3005c8e4402f802e00ba03fc01700fd24de00b91ae836b06140df81b5126e03ac0768ced0dc524de0da828f037e062449b89d10e9a47ec3ba49d1837e06d40c483cf23f6326a49bc017051e24dc664836b02c20cd449fc70b0eed24de0df81b5126301940fd47f981661fea0dac017051e06fc0f183f107ee0fd40c28e5319360cc4176870b05f60bf41078ec10eea058432b826d0cfe19d409981f9283e33240c189ef030e0ad41ea8c8704ee30342ef8931070e216c42e86430ff206d4a7c8a5702462742498c937127e53e4463906712610afe11c82be99db1b2c1e94095812a12aa675c0172912322a508c7251421339e3bf95de8e23005c388830105fe0a0c72b42bf857e48944814ce5848e388c133877a99c3005c242927c99bb01f426693f9044610ea3dac4710f69194e36486528eaf012c3ab4aef84aa2bba3ddc2f10f7502be06880ae99b70be46944455873e1152358c6b12af133660a594a6865f1c9c19748c180522302216c7290859330e39395948d2b1c9c34a46a98d52362a169c6b705a532d61fb8f0090bf1b1442f4cb38d8636b2654c6b12a51) (q (ReplayFast.packedGroup 6 0x46221a2c3b1077a0eec2d487510b4e1d641ca805b046a14bc63392710a760d1493085db093a030c2ef857b0aee064c0c7818902e23dcc26c8ef5083a4a1436f86bb189e10dc010802d126e01fc11687751faa092c13a8efd04624a3c38d864711e22ccc5728af70cd21d0442f8d8291e34a3442d927b0c8624944748bc5230e3332323cc3711d22484321927711e2191c23491f11736461c585528f99622e0461d8bc9166e33448bb82f10426467c48c4c4f9336313c6cd52858cea52b4986527198ce08d41d883bd07760e5493892850dbe1aec6fb8c2f16ea297c6538b2d198e2efc858893700fe1c9c35b86190e820bc43dd885b10b2487c32188f9198a152c8c34df7a51e4a4c58f8b33164a2bdc6fb86190e821c9c17887eaa5271adc13d9293195a32443a085e72b0e24843c852938baa24e45b587bb175d4a3e6128c1f16161adc49c52858cea4c345348a351492297c4b486b3127149c61d883bd077649c293ec6b7065d49c66588ccb170230ec5e48b370baa41b635b87ba892340947f5906d092241f279dcf3b09ad36ce0268db2a4d305849404f3b89363cea933c53b2ba9498629d849d2ba9496e3a885a9133d48a6a9e922920d206b47e7523994e217723adc4650eb548de090801118e548d620684630891313e780942084130824627522b90ee11228ebc7ff1a393f6e0f48f6f8ffa1ffc4f391bd24d2049a522cd5725c51c4638a8710902f032c522422181b2205a052c0a504410266232809893e705144f94e239ede54fa0cec0d503390bee71182fa971f034c7ed4b85971e2e125ecc30517b1151e2f48546943f011450f50cd849a4982460c3b511813ebe86691d69b6b05147d74cb588fe36d2651c24d298d1976366865c8a130734284467d82a632d2111c67d044512862508ca2933f12144cf505d8d8e53a204cc0d5013127ce06889f29a730ef469c46f9877e1be282dc80119b110261c584088477416c11d905ca45306bc0d88f74a44f2b442ea8aca9a4332242ec8cb0949f1434527851100a63482912d1c12447318c62385e718b112461888490a43f1cc433e8774a43729242ea8a5ea42b04843d08deaa4031d44380898d0b31447e88f8b70949f143452791d78d461a6c28851738c0614328b3d1d7040e501a88fc5d516e91d9624487650b614116355820d09493c16782809d1ec939067208b369e333c648b98f55096e45a27a9ccbb240233427a8cc8918f6178c63b4ea9829604fc8224bbd9d522ef279ccf39097212ec88f4f199e323d4425a8f529e3312e425d91669d533c647545213829604fc821520982d605dc30642fb93c2092417d8332a3e70e3c1e7500184d247ca7f8d00920020c347f85205828a4002111c223298924be01a892ea3ef175c61751f39bb608ba8b5c0e31ae93f267e4916aa3d30d9c20543df8a6e0f7a81ecafd15ca1f245994ef389c23bca80dc1630b59074e0e98d4e9f8b132c0d44f6b9ed6406a77acfc51de93e8e247895e9ed73e8c7b5903c9f9313ac7e451e7890a136a78cc4b9096a3c62786c32504da4aca778cef10d593bde78681ad1ded42ae3c990aaa3cb0f8c3cf51db832610128e9c5cb2a15105e20b8544a3a3320c4fc8c16a3932b2c2ec8ac086370c6c1e051c587ea1dd28e1cbeb01662d2a712c49d1c492a5654a83a1154501ae03581f0a383311c62c8cc318a107b639381ec9f8b035c7e250eb84a243aa8dfc77501fa0cb28ddcb1507522e928dcc7950d5946ce07389aca35f01a403285b2a3372ae44668abaa21f096c73b43898e321dd418d83889b6703844d649f793ee443a190c3211b65132625184990bb90a9e31d9199054e1322004c1410011464ea6b9158a2db067c97e51658b8e1772839d10d20e606bc81b51598d46134a8abc6a309b1376e19a8ddb0661029e07c80a6a0c745cc0d79062a2a7310c2ec8c50a20f01a403285ac80130d040044f73808e3dca881c2fb066d43e6a7a90aea1c3055c7cd50d7827a050480050d180fa4b9a4e4c2711d2903fe4e480fe93ef27dc7dd50cda72a3afa863c6a5056d3f7e15286ac9fab3f547ef50bd88f61172048c091018942ee00a941f030542e61cf8a96a03b051473b4f03806a00e40198f029ee7012c7b94fdfa03a3f4c0a08fde9b3b18142fb8182848f092c1238d9c9edb07c47b681e89dfb00d401b80331df942be0139548a1570e3c38c50a59776048c5c650a19582175c5684a3f8c4628fa84cc25128d13da60238f68a117144483cc50d0942116a7eac1451fa902be0d780aea0e303fc95e9432a0d7024c0174e459c8a08b431287188173287c95d80b89ed301240228f689fff0144131807e9edb3ffc7b645c58a721712620cc410e163b02833c08327f940760a38145027a40727c2c46b08513a560268e949efb507c0564f179a42143a77acef51efa032478b4eefa0ce3e1406a80cf1ddd3e1678d80c91f09419e06880d901963bda77fc3411dfd3e8e0d681af1f453f560a5813f1fa9044e0a281129f4f3e9c7af501b9efa406c0d990789deb03440658ef49fcf12b404e479b8f36182c7ecc6d326ae43b27b0cfe71fb206b47b0502387422c52806c40b02c207e403f42bd828a0af27fbc4cd27fd3f76029847700fd3f6e14a80a29f970a545984f73808a3dca7e2c0cd01a63bba011c02301593f060d881ad1fb9) (ReplayFast.packedGroup 6 0x1d4416f87cb07de0f2a16fc3230ae615dc49d81890b52169c1ca82df0922329c65887a3121d12462b983230c1e177c1ca849114be31844668a248923169c2d481890ae60c8c16f860f0aee15c411783c1051e1b342d487510b4e016c92d8db31e2e1c62191c5730c0a180c0c485a90b4e0e541918cb1149223f467887a324490c8e2b986050c0606241ca832314fe297c51a89390f461adc50582e312d10c8e2d485a7031233c411783c1051e0e542b986050c062a9c0d5857b0ae21d442ae805b135a065c38c8f0101d62ae4191831b09220f341f4911c8ae71d444f581890b52169c48d82df149e15cc7484a4f803600740c145738b4e16a40c4891b05be15cc2e88ab88ae7246c2d385a903120b7c52783950ea227ac2d385a9031208bc16f857292371d444f581890b52169c48d8a931d212c7602680530a192a4e2d385a90312246c3a889eb032e2ae45498b11149f1b3402d85a90ea2169c11783c1051e36cc92d8a4e957316a43a885a724364b8c11783c1051e496c8d98ab895271d444f58a93162329fc584c7a314152a4e3a889eb031216a42d38395045e15ce1e08aa7051e26b403a85730f462a4a55cd2df0d621b722b9c28f00b61d4449d866b0ae60e22549cc3b199629fc66a8c9d045e2cdc13d86b7232a34ba48dc3fd07de543c67848858e9208e444248ed94460e1413d8a9285cb1ac43ba42df85d20b9c85d422f85be0b9403f41898ea20624117849587161f2a117c189067e08bc24a47f78a5e4c3224ac75107961f2a181c2f107bd06260c4822f1d21062655c87a3123612540c4866915720c0c1ca8ad9193a322439386bb0d6a1e3448992030dea0edc59b46f5ab9e2e0224acab90f46246c0c48669072a32746448c3b0e4e1aec35a86f50f1a242c4768b80831306243d18ab88313246c0bb8235193a0c0c48d849d157208bc1ca92610bbe15ec2ed8495031230ec56c83d117023e7c1f587f69573246c181822f072a318c55e87271572454c62186690d6a311c3c6890b22fa3b845ee4ab9845e0c0c55e8c6312360e5411a8c470be6581455c927b124a319c55fc8e918bd2ae68bb8b5c92370c0c117891b1c7e08bc181891b15be0e541178303157e246e65883951996166c29b8ad90e4e17542f48c9d046a246a2f4c5d50e4e14dc2f48a6d198622ec357889b19a2155c20e8236921f2ae46048c530d7a243a570cac315bf1e8c62c4ac3872a2afe3d1868515792ade8cd8ab6822f1c9c2ea811695631ca45db4aa7a44a1adc58a43458a925392181c16b06060d1454fc7a319610d160b6834480c301849864345868a1e8c18146b18cea4c3429780a91e750d162d485a70d62327411a83950d9a01841a286de8d6316a43a885a7072a166c61d8ccb0e4e175429b86b11237322435a878d1222226c2ab841d084608dc66846b194fe319c66a861912361b94297807f17022a6c66887310d612a6e50886af15fe244a48dc67519a228443578913120f2bfc5c048cf86d201fa181c303045e05b46288c5918161c9c2ea88cf077e2c548188bdc919f14dc2ea872718160e545d282f118ce317c3a091a68607318c117c751045e34247fe83030d9627acac894312b52177c2bb893b25c60e541dd83bd120e233c48d8c71176a2a6c5b7491b923657a457048cf98262e5c5828c27186e233c5a64a9b8d6a1eea483c72715362a7c5538ab1110607244834ab185e60bc45c54aa7982a2c2461884e317312a7e4668a9f1236300413e8ade953f2c0c93e8c1095372afc5588aa7153641b454f4abf919a2afc56186af19850c0e117877f0b521d442d386cb13d6564436f85710dc61a04983852f261a005400f83bb060523c68c691cc9107072432390ac8d634f8c90f46478d5e2cc21a2c6750d02195c986929d1e5e28b2190c5f9171108be1d883bd07761d442d3822f0dca528432b876b06420d145db8b25184a27e4655434587620ef41dd83950c8e1ac41a28f148d631adc13d88f10bb23cbc22a8bc2868b3cbc5984321a942016c37283b107761b8c34f8a711b8e28fc21b422f87620ef41dd83950a2e0d1411783210d9a24ac334943125c61ac45db8b2518e630946558cad04f61af425746b18c8e1ac457b8b3116662cb4178861714221d0425f89108d631adc13d8d2f1226244444186b116223314666848f0c323b72588c4e308464dac5df46b19756320c63d8c8505e2185c72c432180b6145c1d883bd07761d442d3853100ea0c843588bb7164a31cc6488c25195609ec36184ae8d630ec41de83bb072a191c5888b1f1e2a2cc42ec86b124422842588c8f10bb234bc489890b1106467c5888baf0d622f0a588c4e321622dea478cbab19060bc41098919233e1d8e8588b648c8f305c5cd8b0b09c630d2117c34500b6145c1de87510b4e08bc334853100ea0c8465886bb0c8e2cda35dc5d91911191e1dd8cb1072a34bc48988830c8e2eb45d886b11795191e1de83bb076232c41ca8d2f1216467c3238c1d173e2c442718c3c8cd3065c8c7422f8a2e0ec41de839525c630ec11786870d9a50c46588669163a2cbc59886b5091e56245084669877632c4971839504f634bc489890b1106467c8c48bad17822f2c211936a845f0eec1de92e30bba016c03a83212b1e32c41178c8917922cdc3b18cd08643266c398823706423742323c27b072a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10e403e93e8811305b430885cd0f02482404382a50d9a542428f80a90111147e3669509031a147c9de850f12a201dc59d8c4124292cee90a86e5081619ac3b3876d1c092cd6559839f15510a6615282990c121bd429281210f42398a597d53522992b8682c81ad1f7d24e6612839f176d0a660b6861105321e0490482a50a4a2b8449c4a5394a6035ca514aed914e400228fc0e71fbe4b22001d47d1d7a1ecc3ec80030a3d0a4e14990c31c324422570c2e3153d29d60e8860c926710140aa8f9a880306ac81c922883cf04fc0f3405580aa3acc4a742818502100247fd0a91eaa03fe06880fe89fb03440658ef8850306a407d88fe84570b8c49982b51b8a0a04115429989fa1842149c2931e620a6485b4293852e0a4c793493987aa101a47fc1a925da0ae244fc7270e4a1ca45dc4735857e30da37ccec10e16394a354c47f08f2106a044d4910d9a134c9de808905161aa444f88f523b24db433391670df65342323c6b70c8d0226356808914e91bd6294852b126e1dec35dc6db081515b61cf83a115d90a96152856c879f1fdc971439998ba31442118c42854b355c1524355835a3f1a152c56d02ee2b841aa86f906aa0a941e888fe86ab2b841528aa7054a254c1aa8735054a15b43d18b370732216c90183cf0dea32721e7c781196218fc35d4355854a254c15283cf0e6a1e8c59b83d11702420416691052a8e52d494583551f591cd61e7856d127234cc01282810e6a0f4406295fd15b24dfc89a4939854a1844ace87a31a410f3e2b6816d054a48444d6856d127234cc10d8281245e0f3a49cc6112b3a0f3e1cd8c250bb2305a152c56d054a0f3c0b686f987a244ca1e7c16d18ae24e45ee83cf024616bc82842a58ada1be4152816d18c6315c55e85f107a244d2152c56d0df2177c1528b151816318c13d8b2f24162f72597cc570e8649ec49291cd16b90a96570856d0f021844152915295c305b42b646f9981626b41d08b1518a2454c667816d2b3a37e457086110df1233e1b588ce95c30dac1b48ab895874c343b94abf8d020da43bd4ab98a5e14b403f4ab780f6494a549c25d23e129c612c8df291ff0f8c84842a58a4a5244ad086a1054a1b8a39ac781249d15b647f87350ada48248a488a582d638ca2b6ca9311fe1cd45388ab713aa15b41f19209215115b655b8c5718b2318c6218b151a0a14e43a183a911761ee45d288a512460a3c2b68abe956f4b3c1d38e4094e323fc39a8ab71c2a182453890a8956f1c44ac08df0953f03a46c24a9391fe1cd459d8e150c1242a48a48a7187c6311c62b8c5918c61d0c29c8a5c91ff23fc73187a3187d23fe3c5873515261e1c59d88ff0baa29c48e048ff8e6a2a4c3c58b3b0c12451c84389d50eb212b447f91430a5a2a7c62b8c47156e4d2462f845d0886450255bc52d249a02ac11786db180e06a2549cb3b1c291e160eb8de48e6b1e1439a83cd22651cd63c28a930e691ac633f86b08e6b315c6318c0b18b22f7439a8e3a954f1e8c61d4a938f4629c42ea8cb08f0b27543c5878507c60f348484785935a315c62c8c0b18c64b3c5ee85390e861e141d082f31b3e2c543c88d5d123e42cc94d4a718f46332a527d371187526b64d68c0b142b0e7c5d249ad87360e945cd4939957a0e6c559491b81c61a1a487c6cd0a4a3502442c4c50dc50b6e16d80d71cb920e600284bb096a340a3fbc005083a02ac8ab470da3ee305a302c6cb0dc517e696290af020241aa2f4c46908de458a2b9d01321224f74828449586364a221e0caa915662a7435b827b08a90c6e82881ad1f750b7e3668514848712048f34189800a11bc2318ece80c3292453484231449005e2d381892732001435187130c3e1d441ca801714922cd453485df0d5e108c5128a710a4a28d46618a5f05be0b942ed8494802f17a40c481971aae169c9cc85a90ea20e542b992e3002e01846ab85a70ea216a49cc857325c6001437f857b0aee0f047638db324b646cc6a38ed51a1612dc04c40618ea227ac1214017800a1c4c386861f0c42188c37f83d706360ef41dd8cf1142a1dd47308e45002e38844b980611bfa031c0248dd708b220e42318ec68bd305a40c445738d461bfc2b99359135915ce34d86df0fee1b8a24acd570326018c06091570a6112466d98cd30dc50f062ef869b0dbe1b8c3b889730d62525476592e31a8e2adc6d381ad1bad090e0c4824315c238fa18dc77122710bb62e38b8885bf17e4933418985be0b940bb818885cb17dc9ae41898b4e16a40c4849105da0b9474842ed89222c4411742e58b4e16a40c4849105be1d441ca83c1051e3a74176831b092a26fc1ca85a70ea216a40c4849107820a3c16f8e9d05da0c6c24a87a30e4e30ec59b81c90ba20b9435d44958e4e282c6058b1503921744172915289230b2c1ca82e919e23ffc4f789cd131e2774191c7c914dd0b7e16f8189059616a42d38323076212446538a4911fa2b2c628822f164a1e8c6588d4d1a1232ac5b88c910c2e09e482e449185be0ec4248805114be282c4ee853714de18644df935d284627344c78885135512460c485a70b520b7c3a8822f092a0b7c19183b10b36124456f859b0646124416f83b1158512461ca8ad9199617a459b85370baa1c9c64e8d2f1222226c2ab841d046e33442118c890a4a126491c9304864705ac16fc3230312) (ReplayFast.packedGroup 6 0x2fec796463f8106196a31ecdb5057a3fa22f7c2e30dbd1696002841d1ecd042608491d28b1b018c498456f95320ea455245118dc2197492f959e89fb2e448608fcb1e81100633c867700fd080e1018f0a870b11fca8c435b8e121c0436d877284c30d6c13094bc86b71b3428894bd0cd641e2043c08715290d5e6ba850c85b757c4a18822a854b120c72b4245a21a3ecc15d90e8803f006c00f80ab051613120f5c1b113e5032e3b687670e31031679a82ab004a5352043c3a9217101567e08f64800f01540038d5902d238cc3068e8b1dce0f3c5da83a1261101566ab8007810e001c0bb88a4800f021c152800707ae03148a490a922ea05340658055095a07ac0c68f5501a207c43ff91bd013a028c7e78297222232dc8af41eba29205ac0d480ab05b64ef40f540cba2ea42a40a6816b07ae0c1417c8385031a40e47aa9069242a03443ac836703e20ccc894880113c2496487d834106b501568ba90a9029a05cc0b583d70196063481c8f5520d203440f887ff100246f495f8dab22de40e47aa90a922920a6416d8401296a4adc888805520c60a5c9e69168819745d4854814d019507ae91489b722bd032e0d490a9229205ac1eb93bd1f9e032c0f88803106e07ac16d824505af26dc91441eb87ae0a3460282e313c2444487d82bb05ad031615281eb0189044e5d78bbb057e2f12062c08702ee05ac913808702d605cc152800702ee044c0c6903906ae13f4ad080c50a871e2c71144fd87ae42845cc84fd0752451c8438f491c46053406881f1226a200c9fa81d3196e224c07184dd221a23cc8a144fd965a175c58d43c19f7a414c0d6909286af044c0c68087054a0a66141927e8227021c0b582a502ee001c1eb81a907820a648a3908720161544089914301d2489c6508357136e24ca1abd04d1c4615a406184fb2281044e0a680d908e2044c0f894010ffe200451e92bf256a3a648268357267644621e0c087054a0e1617c8e5324290a66043817705324c241d48bbf0baa2eda16dca9d07522aa214cc1a9010e05dc05592e285030e8454e426188fa1432043c087054a07ae90a836718821dec20581190cfe33c2043c299000e09840438e15260a19744a7894d2429021e130808716760a6400382a507ae45247449147210e0b6c0d581eb100a23bc5da8385242a1d644a687a7223e57046fb8281177d0e1626e85250f6a450a16dc087000e2cec1e04261810e2cec14c800704c2293c71c8e4105e209ec1c2927b122e3a8c0438299054a001c1308e411ea2398c74d8e150d9a293c13d8e390d8a12bc3d08f53024219d437a86dc84c32cec1304281967609f4858885f0e521de442d878717ea55cc5f54261a5c64522043c08704c215bc152408784c2021c14c8007054a4b8c1408c091c290a0618281ab07ae42a48ba814d03d64854400875906ce4964894836104a2095c87d89e1219d0986043816703560a3414c8007054a0f5c13084ad015606a408d813b0502567470a428191fe1e2c84380ff1e91098604381ab0532001c15283d725c60984008828109fa4514842814d03d6200495f94b7227e512c2b9913b138611b48258565001d0a0666792e322ea42a40a6828d07ae0b8c8888c6714a6339412790fa84c3021c14c8007054a0a0416d8e15149e38e42a1914507ae06ac84281eb100620dc0a6828d05c6098488545439cc61e8460842db835645248a390870e1a2e640a683d703d6200c41b828d05c64434130c0d705b6294c16b825504c10a0614084fd949e0e7c71c428183560a04854917507ae07ac40092bf029a0a34171911114a601742d287a116dd0a06386839f1731021e14c8007054a42bc9628281010e02ac14281a9014a03ec0174087860a42bc71983d725c6553485492150eb20d9c63791290306578c9c680870b1a13f45688ac115962b4c31e892685030a647198007054a150c05581a920720a041ea878b2269150e971914922ea2cd449c85430b1a578c80c81010aa641a48b48569289645ba2c6c0fb271a100214cc16d053115ce39986908a8730a41cf8bba85330a945ab82a5000e02dc59d829901120f061ea913485330a9400380b70946173c2a186cd0f02485437a858d0c7e300490c81a8816f0f54afb4089a6fe330456c85ef1939001e00380890c12137430681ab05320a941eb92091c8629d40ea913322b642448288fbb167605340f580cb060a1ffc05b8a3d0106043c7a7818d2025001e152808905320f5c30484dd0c1a06ac7218a7503aa456c84890511f7605340f580cb016e1ff4003808313ce3d3c580818d015645542b990130aa63d7218dc7a117010a061ea909122662cd418d93bd296a0a02195c77b0eee1cc4991408982da18440b88c15054a05dc14c85af242a2d5c1e086f51676546c0449133196e06a4195840a982b0a940b686111813302490a4c138d5e565a608c12118131b3437a950898031c24a408ec106570dbc08d429985320cac30495a125c52ed661785d518490cae90482a502da2d5c1954bb181a218f25abc3d516ad0cae0b682990352482415280fb0236056c1954bad8456102a5b7cc3b073e2f225abcb5724290a6614c8b6f0c1a18240ea92e309321b34982850f26da4cbc4a74b99977e175c5d54b6f8532022259dcb3b075236a259dcb9b07422bda399c7330a9e1544802451f8876)) (q (ReplayFast.packedGroup 6 0x258a154c18f06be065c00680170e0e1bfc15491930db61dd4242901a85530d7c00680170e0e1a6c37f910705521dd40b1901b133e4e0a154c197001a005c883835f05521dc46ab92e31bae18b430a479b828a04fc6a9462d87d239821afc19706be001420e819322ad0d7e0068017220e29140cb8e3d001a005c6eb869b0c5a1b7c00286210c46509c76384630096026c3ac80390ee239840a5835f04b639dc71681ab1c4238d41a08da68c5b375c1f58e3c8c2b18546eb8e611af237f4521809b00d515be0d58e76877f05140a58d6085ab00343b891b0801b003480f40a19322252a037c251049e38a2006c0a1001a056c954806f1a2200fc002841d0d46063426c8367031e1c1c389861f00c2355c67581690f36001a149cb3b06ce09368118c0a814300349d6815b000a107430f86210c4a188c0c780fb25520c149b3806f22b206340308d57005e4b8c0408ed51bfa342c7438e21096e0282037c191001901b686380050c3e18b2006c24d001a0a4c126800d0352187c38386ff0ee61b6c312800b05aa00fc43e823500da01bc159c7f7026501be00586a50e2a0ce41588b3b02ee35641c9883900de2952149c7070dfe1dcc36d8005083a1a8c30f819309b201846ab92e31dbe35e42a983bf0d4a0acc8628b24849b093400687070dfe1dcc36d8db90c3e26bc32b819519d231a43528625032e370415a856f248a0a5c099852f0526258449b487d9ace250c0798d928adf1a8c31286230bba459468b82df00d2018c29842938e2a0ce43108d4102ee05ac6ac85dd140e15bc07a8c61140a27fc45c8a12849b003438386ff0ee6189430f81950db61a940cb82b5026626bc1398657013634840028039083a340c2ed852f046a184c43e803f1402301414983d724d63434629824c85271c5419c86a5056a31bc74082932b7e2c52637c0050c4231bc6ac81691a82439c7184d03800a187c312862300c2258e68b85dc9073182c1e48608801b001420e8d33001a456416a8d03107231cc2a785551aed0b56002861f00c2355c3ac82d501e24b8c4b18ede801b341c1b38005083a1a8c30f8197032a135400693d100c2356459d4d07800a1074351861f032e065426a8d07001a0f8c1cc4d2d83ba0f52602cc05000933de002841d21fe39ec67b8d2d013239d2126c759000a00e40f88d0d10024afc6a48dfb049a3872006cd330eb200147408e7b19ee00346b3496392c635e26a0c71506721a9415888ea92871d640028e8112c6359a0a7c14f1286374a683cd330eb200146e98dcf1a0e35521dfc61f0c4a4e841df81329a670014235846d1da134869e093ce9a0f00346744d038eb2001476f8ed51af200346854caf88d60032634c005083a4992629cc5318d131c66eb878b1b8118b66d88dc119d218b46ef4c6f800a29246378a54829f053c0a68dba98df154c9d54c5384aa093c6f04c4f85564cd2428c121002221422d9d3c70b6519660908a690cb229ba620c69b18821b7a626c06900ce2552620d1e10dc530f64f0910323f9162e2c58583191529c63ae8a7098631b5c3564c159ef23052200c2e90d4233c420086dd08fe466254cc471153119be103866e910b1b2c44245038f060e448dc40918d5a140c0484c158c1a493c3084c118d9a1ab427a86e28a4311942238dbd0a41302653b8abc88ab1ad422a479f8f3e41ea602c46308da3b0a601c4a3156d3006ad5869e949f54845274a178c16523c307463dab3e12644a7890e8b271b2c366860e8a1f57c4727850e8b231d442c8863d0b26014c70b8a1682f705ec0174a958f4233524acc471254e2562120c24115290c6e18d812097f7225c6d24bb5802e1dda5ccc1d707252dbe266944a96c34454823834121c52d5e38289d10ef52cd677f8efa96031d44a4085948cdf19bc8fe49e993d20482337c66f04912ac612f90ea9487290c0a59204948741f40a38fea941b438c88282bb1f59050e6da81428e0300bc29f94ec8df716440298d068c7b1bec380859289c304840088a43148e283215ecfc909c2139c7e14143857a18f40a18fd2954b0a5410b4a9b9536427c2369094953711c423590969533119c2369160952b11c428d92a512b129d62d485a700fd10be21792fc94a7294c7f081492105294e0a68145200d0c365b08fef061a3fea527d36d0b29089e13682268fdf1fbc0904a0d88e21f124acc4710b4524e603a8dca8ac709b4778455f8abe158a14fc2130d660a7a33cc6090cf119ee678840288631cc433d843085bf013402982de926714e429b8c4c91ff490c36e48f78c321b04968434d84721af430c82ef0e8623fc47b9417108615ac1a645bd8e9616f2377c279092624cc37786f323062432499c49314da297445e86ed12b124c63608eaa85370b3413c829a91ff1b141778e9f1c9923ce35b895890bf185c42f48f18ffa28320f0cf9b03c1229614788cf0eed217e178872f23fd11768ec845c906f185c54d47b5999e31423b6c3c713e11d9e368951e8bc3124c90785e08e67247c48e9381097d1c366579532868f0d1c1f387c88e131c9c55846f58e9e1cc498f44d38d22134a370c74b05e623e21c4c8f118050da63ba836907111a7e24e84d8819b0a1c17f820c8173011405c4009819a0022348c69f0db919e670a91488cef0a3c19a870b0ee9197638087090ee913f627e91048cb7) (q (ReplayFast.packedGroup 6 0x4c00a8d570006001420e82d525c5004e00982a90006058400687070d361b7436f848519e227541ae93128027000c00a8005083a0b5400a800d0c3e18840368003030a005476f8d79029200fc685800d000a005476f846d002648da01fc1870005004e25b8ed50db6478469b89db1c7a3984125826d01a60f9c038400b896e0354a21944480070034310800b00a2014c6268003252229ba001c00b001a187c3108659001a002c62680530312013c009806300a2010c0268069002a001401c841d0d463bac6d78d51007e04fc0d6800309ba4f7c545945e80070034626804f1b5e01346a881ad027e014471380151dd6014c0c4801300ca010c03380050072491c6898a8b1cee000c1eb834106f2399a030d22b0f65002e00a800d000a107430f8625001601bc0509159090a1fdc9db809b1cca16d46aa80611e4a058c2aa8ddf1f4a3e047718bb8813700540508005083a002c8ac8485095a01bc006861f0c42214404d800d000a39942da806102ae35fc6d7855528822f9477693951d9d0286050800d0c3e188442840a180de002c00a800d0b5637fc732806101423b6c343918f25c502860068005096a48da038c0151c42012471e8005007228846a2828d218a4864099406f802a002c006861f0c423994030806d90a23baa030c00d21b1002e00686210c3e21440058015000a00e430f86211dd6377c772809b08da153c0a68cab148e355c65392e3079e175c984806128be1f1454785e50aba3b3c47a8eec80c3187c312824b042208a4700400b802a0034002841d0c42188c00584ad22b214b498286db23c2276c22c814f05da04840088cad192201842068a8f0886026c2128dd280c33b0c3af8e548017003400591e10242291400a8edf0ebe3982005ca45001a005491b86210c3e188c6eb8edf1daa026c0a6800b28a211f492a855d167a5034710806f09c1002e00a8005001a048400884b71a161c1c38980611942002c2ca4061802a001425b8d0b00160cea01fc04d00a63afc00a8005083a45640068c4d1db6354425a84ed1435005600a800d00ca01a42da8015007b00346268053009e187c31080f514aa19643df4015802a1a6c3838797088100560c5815f0732003401f8015055e01c200ac03f02be2aac0b483d707321b6c01e818901421884312819726f200540ca806d077e01820b4c03f02be0e6436d800d02d20abc7064169807e057c5558715066e0e6401e80a10db6001401c81971ab20654863806d11d6026c1df8de91d1e29c4724403f8e0e057c1af869b07e61e641cc83d90b8e05a4306803f02aa34421afcd59000a10740ca835f0b8e05a4acf83cb142d1106006921487b303bc2428d1a85db01bc701825b1c0d057e0c8815e855300342448e6512a9057e34d86df032e003434d87150dc6310469b833504da378c00687ee80c3001401c809b1a190036351815f000a1074154800d09b20182006c187001907261d081c885ab061c8ab42a9831600320afc00d05521c1c37f82d502c2267c0af800d05aa058438386ff12e61dd20afc00d055203b434d815f15e20bb424288e10dbd0bb6006815f055203b4578894685530aa40069027125246c216ac947001a0aa438386ff0d1e1dda154c7070dfe1ddc813800d0dfe03ac383815f158504ce71e8e210576351a00ac01504be094c70340159cce0944713400d802a04cc15487070e2a187c31286ff0eea1b6c176800d06662ba42d282d4801b0bb4006801d2a2a04cc9dc801505da0aa422042ed82661c1c37f80150eea09c436d800d09120aa434d856f27720f64176815d092208bc67891b31f5e2da46ac88eb19ed0bb6002841d22b20bb22b7c715066a0ccc0ae8fb087b304cc38386ff002a1dd436d8399800a1074351835f032a1352176cde30c590b5600280618c3e018200ac00d02c60b5400a813304de03bc3b893ad090a0aa434d82ed07ae0fcc2f787150d4a0e4c002841d0c3e264c1498b9085db4eb4137818d218e0baa159c93d14160cfc4df4015855204cc38a861f0c4a005419c8ae9035204cc30f862505521c5400a833915d218849b383670dfe0034137877102c6001420e87070d460bb49ac84d5133e001420e86a309aa1214309816312ba406c50587070e2616642ef85d10bb6187c31089931492297c537872b0d5e55ec94887b907c6358a00ac2a9001a04cc137877102c6001401c841d0d464ee400a82b326b245644ae848524d628040c48613115e31c4009879b0fee55041eb8d0c856704cc37f800d02c60014383861f05aa01844cf401582664ee4137800d0ee2058c15480050072107435186a50e2a0acc176935912ba28040c4839905aa1214267926b002a184ca0f806d115e004caa083f30726176c3cd856f03050e6609982ed27720aa405590c685db003416a848505da406a159c13304de00343b8869b07ae0acc99886dc856704cc15493b9032a431a099c2a90e0e1c5437f8399026622e41ec83330eea187c31282b287b30aa445c887c82670aa445c83d90d4a0e6481384cf056a1c1c38a861f0c4a1bfc3ba840b02660ccc30a48b9801a1dc47cc487d87b21c1c35286ff0eea102c9d082b10c290bb62ee82ed06bd18b6002861f176e57345d543998d360e6436f46158c3e2e9462e88bf16290e66006861f05521dc4765840b073200121afc6250c46) (ReplayFast.packedGroup 6 0x1bbc0908c91093214943ea870f0cb64d1c32b860d0b0e15dc2c48581256232b219dc03f184a05dc65385eb0f1e0cec5db828f05f20cf4490891d245a0d2463992e3144d0d2601f8c2502ee329c0d58b710f0623f49908b2504f20d246c48c911a9e02cc6a595728693183430783cf09321494ad093bd1e590cf65b886c506910cee01f8c2502ee329c2f58b7103561b143c7833b25c64c845929215067a0d268d68bec867b2dc413c803f184a1e0c47e8921123a480c67e8cad0c32561c1ba8c9109161b3429293050cb635a49b6433b8bd62dc4362803f184a1c7c4858ea3164a4c845f6833b18e50b0e292849d268e1c3c32d8b270bea253a151c93b195900fe19e8cb10d961dfc01f8bb7051e0df41a482a30eaa56a42bc42a397da32841618c5106922b2c1cd82a3007e2edc1be812302060f2c8234349858631441cd833d196223f4524890f17da25146538d4d26ae32ac6488b710c2e124c36391ea85870cf4658836917da0bcc16183c71ffa1db48c894e10c0e4a0c6508ca70e723244656853908862dc411c86c1282d0b0e19e8cb117da0bcc1b486cb11fa2b2c1618d0913ca56a45b88c910bbe329c70f84930de61bb489342c3867a32c45f68acb05e60a8c1b486cb007e2edc5248ca10206048c1a483a1164a0e1c1718ddd0dc61a4c656851718e61d4c6e68ecd150a177c6558ca716e25274ada827d087a324405986c709de0b0a1a4cbed1942048c3a582f305462dc413e8fcd05ee4ab442c8cad04624b0c4ee8349024216ac3af9048854700fc5db83bb05460e544a2866b195a2fb4628834716e10da6524871d0e4a04846a68caa85470a8c4a2803f07762eda151c33d19621b2c3bf803f176e0a3c524874d1a9a1dcc3ba8cab17da005c1b386170e4a328480d8c5106d24b949e385330d2227d41518b24867b38fc69d803f176e29241b383bb067a47a40fc8d6d115e1dec5eb8746867b34ec5f682cb05c62dc459286c507423a0c4d9833c807f00fc90a8b71007e32c45f68745073e0c1438488fd0d8a09f43dd90b10712174442d88590bbe480c19e82cb18ce32b430c91a9119214cc2dc848b0b9e329a19ec7c9242e1e74656403f807e23f4365833d195a18642e18ffd1a1256a45b88acb072e32422e1cca10bfe170c56545ff994200fc5f6833d195a1d2430c82f111fa0f1c3b6919103e64d043038ca72bf204846488539164a1c8c35f917a8b870cf4656803f17da0bc40918387164a0e7417b8b70870f2fb436585ef0cae23645b8433d807e2fb4365875329c22dc45658387194e56a4650833d1086462c8584387807e1d4c5b8827d29c22b2c6e685df17da0bc447e838710b6216442e92c30f720cf46508d0919222bfc24985c2867b048c738833d0462277409043979c3e329a01fcc510f4632c452489451a9a32ac30b897f26ba0df447e839710b62dc401f83cb04fa32442ff9573194d0e5e628839705e2288c5b845858ea2161237ec8fd0f1a174437e92dc921f17fc487935d0241243e2ff87a50eda3142484c10320950c86190893c85db367c17644e98cce13a49b2863a8e8f4f1c80642f784fa1d1c11c82f68cf7169c00b85a90cf522fe4f08dc286b30d6464f48b985e62cfa457c28f0ea20d9c76087750b524c32453c405196e102a005cfb31e92450c89e80830015221636186ee90fb551c7859523066521464288ba3074e2bd2428c3a9074a2c4a40fc3a91d891fde34186dc8fdf0bbc1d281ec8fd71d143628a7a8f8b4abc60783a5173d1efe35a86af18f91e6e1d38cc28f2f361c474473f832a0282399c3b519351c361de95f080770bbc386803a867b1cfc19e46978e4e0bc41cf878d12be242c34b95e48e331d4429f84908e2b1a5ca9747139d4e23a2383c39b2ae10ee617183b88dff207c225458b87e60fe41c944098812102a001c0030b15140e00185028d5b000c61846a58006221231ec0030c791a8e0018c148417000c10540918006024234dc0031821158e001856286d3000c1b4401f8006007a065c00301951a160018f4c8cdf000c9d1465b8006243a32cc0031fbd192e0018a9e8c5b000c920462580062bb22fcc0030bf10a9e00182a68547000c1514623800646fa310c00328d5187e001864a8c2b000c75c45e58006356a2d2c003162d168600188a68b33000c673458580063a722bcc003224915be001923e8127000c049452d80065212293c003239d13b6001897489c3000ca4844c580062fba248c0031915117e001942288bb000c943432d80060cb2225c00326a511060018584820b000c082442b80064c3a212c00325e110760019306881b000c26243e78006242207ec00301f90f3e00191ca877f000c2bc4399800647521c2c00323c50d7e00186ac86bb000c38c433b891e394219bc75111490c263d1868485db1ccc8d642d58d421b72154c8c528e10a86091823920590a661d68c9a8423000c3bf90aa82f74d8c0bd42038e4a10aa0c4c7290e4a2e9a02ac0551eb505a6381893e82bf2844566400b88d6002a0a7c4730a45052632d850c8267265c22e410382062ffa07ad2510cdd02861d78298813713041c240718542080a037c74b08bd01b6396830880870534591403f8e9a3f6201ec5271af9005639387ea802703640f8400d88ce112a002c4670b41000e006800300d201942da803d0007)))) (q (q (ReplayFast.packedGroup 6 0x56d416282a107e61dfc01f80970f7a546c08482ad02e21964a8b4109a3462f5c3a6877f051e1dd424485ad02ba0cc42d082c8812f0b842ef95d10e9a56d476c85af2a360e7c5a18baf236a2eea01fc2a10f16025c01f85d907663b6416e83ef07ee05c4084807301ce5262084c3b30e9a0fcc3bd86db0cae1ddc3988ed9054257441e385af06460f141fb82cb05c64054986903d054605948e8818d2b15025e15082c505e60fdc1e283c707de0fcc1d982dd196e0c8c3c5874d2b6a5744170838110b6152408487870f2a2f5c8d180970e9a1dfc17182c911121dac10540978efe0b2c34386db08963384171894d04ee301c0d48097053a40f2170d5d10b5e104216ec3b305420b1417982cb07060b7413e898910b6217490187b91cfa00fc34a957b0e92177c6e6898719310b76150838306460b141d982f3007e447c3938da303922dcc5728d0905c20b745b58a751b163b6439e438396ea0f1c19182a1058a0ecc1c183870b360e8c305935c8747261c01f8cb90bbe1c9c74b8e5b1a9a185c662438786460a8416283b307e60e0c3a68ed90eee1cc401f8cb9177e331474b874b073e217a1c1c2cb1a120e0c76c8c95177e0e7c8b843838596169c2d48c95149a579c8b842e59676388a156c39f07420b9415691b515e50d4e3a585c485cb0e7c1d08ada858b0b9416282a1078e0b2c1718bf502422ab45a58afd0e3a09f41d086b7251a0e0c42d927b17d6152448b829d05a6025c2e885d72b422f8a172c2c505420c8c1f983ef05c60ba41738d4d0592191c0bf8b8d17ea2d2c2ea87ba858b0b149ae82a1199e00fa162c2e3078e17ec15082cb155a2d2c57e8beb23861b1c162882b23164a32150c3c505422f52164cd4d0e9a0b22160c5d12ba10a86160874d06460fcc1f782e305d20b9c6a682a105930a3c76c8ddb0eea057498642a185c60c8c1608d4d161a0f141fb83c707de0fcc1648c37236e0b9c174877f07461dec33f82e513420d4c1508d091602105421e845885cb0ba4160832307e61dec986874d0eee0fdc42282c107e61dec32b83c507ee0f1c1f78323059230dc171811d0b5e0b2c68482e5070e105c551438785de23641c38b4e882f2d044808b94874729d471a835305432e6c15083a905de1d2430c8add160e2c147c585352656210a150c8570746084c56e82a1160d0e8e5a98c2b024640b21a9ca97156a2a8c043882685934d7417382e90d9619aca8f893b202a228423d8a75005a115c2fd92c485830fcc1f783c7078a0fdc3bf86cb05c60ba417382c1186e37343a983a309ce0b24aab86550cce19b44e8841713521ab427783531d5a04e21a9c353024113be08c8dda882f0b9c17487530d961954aab89d11b9a0e8c17182cb1a12574c2c4857702ca04641a984168593373411888a124a20d2c01280291b3a0b2220bcb55161e308420b8b9d01660ea469542c9805237342ef87530d960e8c171877f02720b242fd84e106a62c3c6168b9d1866306c394881e85930b241a9cb9b16760d4c3cf42c996aa2c3c6168c21173a09e436380b305de0b22273c3c5078e2aca21ece0f0d590b0630c82e307e60fbc1e383c507ee0b2c55982c11a12574c21e441796aa2c3c6108417186510f65a88b0b183e30bc20bc2790d6e4172160c74902422d4458582c1185110462a192288697098c45f42c184f208e43608123058220b496188d506961d7432243b382420ebe008817e874725e407080bd0a0e00949b04397a0de3e540d6902a86470f144f783f307de0f141fb8323139a0e7c1d0839712ee0ee44a4439787420bcc13e839704721b04160882b231626221cbcc3913160ee44b7432398720b2c4e68323131d0e1e9ae85df168a2b741778749075207b45a643699ada471216bc0fd25da18ea166c0f30aaa04420f5c4e703d50b0667c840a85472f145c687c9168506061d194e5104a1a620bfc03f184a06045928283067a32c40bf83af082105fe19e8cb102fe25fc4a2417f867a32c40bf82cb0d961b7c01f8c25067a32c41e28c511492060459283c9159605fc1658b7105462edc5f6865713be32b4335894485471e0c365828306be0f2414782f90766377415a8cef19fe1a949de81870b32084497185dd05ad05fe01f8c25067a32c40c08b2505061e0c52482cd0e9a1b2c9ae835f05462edc147849108ba024c0bf950d083234d468484aa85470cf4658803f184a0f146288369059a2fb40c08b25050623f41d282a31076242c918878d041e0edc917817725c50a8e19e8cb126ba00fc61283c915962fb41e28c5116e220a44208887230a32842fb8d09194e32440598547058210f411c82a2859b0cf4658803f184a0f144a24181830231441d3833d19622dc401f8c2514920da41c3874d12fe4d746a683c917da32ac56582cd176e5394109883f10450b36655861717da31441d38b71059a09e4146833d196200fc61288fd092223042e58ca720ba324468486fd082e244c656920312610e1e4a28181870e06045db4387807e309419e8cb1078a05ac7c88acb067a32c45b89283291e03d46568bed194216bc2cb4181807e309419e8cb1078a0ec49b18b7107524a0c656824903022fb219ec33b159600fc0b58c24867738fc01f8c250676174419e834982ee177219ec03f184a2dc40d586c50f1e1e0c47e932102ee2c9465385eb0f42) (q (ReplayFast.packedGroup 6 0x5dc568817f0baa1e8c55e87270a6e0f6c56083ab1176042c55483a9153a0b8c5568c6723522b52085c17f075622ec44d83b315b205dc56885d50f462af4393853728f20d9c556810b030a04642048aa10fd6156417482e70bbe38cc2cd8b5687b705dc5689321153a0ea45549479155a06440c687452b42297456343c582ee40a45684015876605fc1e294e31ae23c2494186d31552177c56a8177158e2ab417786190e92005456843c782ee489a1d5c17722422b4217ec6371b8e1a120fec2fd066903e607c81350afe07f21d1c46528bd0e1e0e5858c870b1b349c243839bfe005c8d1437386524d92196c30f0fce36da13fc01717ad08760a6847528bd07f62ba832c823b121c72b41118972146cac18110821b1f3ca3640b1811a4ada051c4f71b41002e1c1802505060edc0b5816f070e0e14245856f26c649349178201043a0b2c0bb80a3023a35bc00585df0c1e38943c994050b0616241e282110caa1cdc3bd865702fe136c058810d03fa2dd45be8b5d0e921fba0fec20503f904365fa91c30219081617788d883fb326421e8cc6821b14dc3fd40b196862ebc5e289011719002e1c1802505060edc0b5816f070e0e1405581770ade105c9b1924d014619f40d484c70986122ca5a922f040208740fe820506e6002c99084da8017493433e80ab1dde0edc0d485d1023a05ac25695bd02fe0e8c29b87fb001632743d180a1188d002e1db80b1016604341f1800a821b2e042df87b912460edc146837d121a1b0c376853700161e24a89827f0f8e200c43187d125de0eac0868f04874702ac1db8bbf00160e949908c58840b493433e80ab1dde05ac0b78d6f0ade05dc256828d1e5208141d195bd078a348c60443a3a146426c624907f1fda3c84235814710990816055924d0cfa05ac2b78783264208141b9c9e50b5d08164ea86dd0eb210acae290a3214e426c7f68caf1e41028e1db817707060e1c2b78025050605ac0b78385082e49349b1922f043a02ac1e3842f0746139c0c580a3078a183c1ed40a3876e49341c1936302d600943c194b5070e15bc21780ab050648bc10e816f070a105c1d184e7031613c409d807b098e0f1c10284ad051a12c41ed8e250aba14640b2837301961d642c08eef0a3a028c78d89591e39147654d87cd0fa64afc44b800f213e3e1c84e84e50a3914662d48737077d0f6e05583b702d64934a5a8eef095a0a341be8f071c463d6c1ed80a31efe1f4418783dd10c913c6926822f076e0e0c141936302d600941c3816f070a105c1d19383076513bea7c8ba68747493405583b709861b6c0d48b3907ee4c541d1442f876e0e0c1c38025050605ac0b78385082e4d8c92680ab085e130c36d81a916720fdc98a877b181110be1db8383050605ac20b9363245e087492680ab085e139e0d48f3b07ee01ec940442f878e0edc1c1816b004a4934a5a8283245e08047b48177070e15bc0b78385082e4d8c10e80ab095a0a340c584c71dde10bc7ea84e7078a183cade90a31e42426c624846b1099139e24584da885f0edc1c1816b004a4934141816f070e0e140bb848b245e0874102858b09b50f1e1db817707060e1c012828302d605bc1c2841709164934917821d040a02ac0f181a90986131c1e3858b085e136e0bf8abd15522b4456986af074a257a217d24d05060edc9178383040a162c012816b02de0e1c1c2856f296a00b413480ab095a0a341ed8e250aba4a5c1b8893906e6343c09d93470eb21164217849f95322b842358354885f078c777842f06aa148c4478897237a201c05192ef1e8d0d561aa9060885f078c777800f12b222b4b0a8ef687b7493414183b7245e0e0c102858b22f24d741b943c7876e05dc1c183870ade0094141816b02de0e1420b81e31faa02ac0d484c71e064934a5a84c31dde174491782011ed24d8c256828d06fa0ecc217860f1c4a0f142ae817f093e0f1c3ff84db237a21841ed8b5f01462cd45ee44db8ffe200c8de80a31e863cac84c8f44893f078c24f903f0f3e3f6c79b449f83c60f8c9778bdd18b2311c55e8b5d10060e5c119849f0eae13c221ec5370ff110be0f18eef1a46078c7ea95bd1eda1ffc8de8a3d01463c147898f3f1b6e3d2220bc3b7249a0a0c917821d015605bc0c8811b02b64faca8a84db0db60e8a1e3c1f103d233648f24387876e0e0c9268283245e0874102802d01560e1c97e92c72a421b2c14191790b160e8e3bd83b2870f1b64926438381560edc141923b1a4a4874926816f02e600bc36c842e87031adc3cd43318bb23b5a170c6b505bb227c3c642c994c2298c520851911d10b165168a5114ca249c54342c1941e281c501892713f90ab636b8658854727fc4e28a3313c628bc51885d50e0d0a860738c4e853b3ddc789905f01324192140c6ad0ee5082e02280d10066517a01fc2e3007d057e1609226807f00fc1e38b19041600fc16282a106460fcc1f783c7078a0bcc16582e905ce3534164808711da49ec48b815f23922534084415f82be28441408b30841700fc15082c505e60f1c10585f7244e05fc54e82818e4e0722105c03f058a0a841e382cb1b9a0426140810882e31b1c563410995421f2456a403f87660b7401f85c726b9025e1718b3a807f0fdc16e8cb707de0f1c17085cd07ee0f1c1f783b305ba32dc17087950bbe57441e283230e9a) (ReplayFast.packedGroup 6 0x1d040bf872714be05ac00e89ef139a179c51a82f318c25574512401d803e05ac4f789cd00370bb44c740158036166c032801503e6078c00f878f13d204240298a6f06761d0400e85f5146a06dc4c7401d8bbe0084034860f14be31845128433120a2f3200dc065002a07cc2ef801f0f1e27a408487511d820c7452f921b067626ac0b889cc802b177c032801f0f1e27a4029801502ee05b418e801713de02dc5378969095223a200ac01f0f1e27a400a80530036149490d8a6f0e820a8c52f401b802a019c03180690a6213d400d8603003a17d40c1839900ca0ec43c1801f0f1e45944a88343051e0be41df8ee913d10a8e51a801f0183297429b833c80a7014c49d406780c601a4366853080cb282c3d1801e809b0e6c1a3401f876600540318053009a01a406082a3003e14c453f8651130e177c11b8053127629bc52f8a2514d2146c0bf401f8546030453f80150efe30e4365935d046e14942ef8065081a02ac00f8277146a019c52f8c0d220e05fc5058969074e064c0c6857280cf124c53786472b0e22f48c0817e80cb0054292935d12fe145c34f806500ce20e452f8a3526ba177c61c82b314de05fc4c786bf19c5019e00e801b19e5019634f806500c6019c03493411af642ea00fc77f002a4cfc00f42a3802a00840348437013629fc3bf806300ce1b2c4bf899b286200fc2d082ea81830054010806928b629fc2e880150efe30e406085b70bba130c15886cb12fe08dc1af832304ee0b0419f934107920a8c53786bf14aa29a435785e08583030400a85b70bba130c4bf935d0a061462158c5b718c21772060c053009a03043288a5e8183005403180690a62176c52f40158182005415882c5058228d46308a24858b014c026865114690b0652f897f291e30e424782c905821c74544899513ae08e416242c98d6a30e436586e30596014c02682770d563cb451c89c524662612160c97f291e0b14160898e858b014c028804f205e43bc8d78ec921e10b062eb86b513e2177ca4786cb18720b047628d05072a22f43dc88fb122a150c169827d073623dc4b7950914250b064e3823914b10ac606082b113d201340298a3b1e5a128c6308b1d0bbe052432b86cd1ad20b12158c0c1002a28d4010806918c21b3458e85df0a8e35a421a87a300a624ec1ba804d1e5a128c0a4865700ca018c03386e305820b2417185d71efa13244c040c1802a0ac41e2838716221374031804f13d20424060832103e605acae1896902fe297c4f785df0d6e0e846614387878a0e1c7c78b09070f0f1426e8063009e04240b681f30c12570a158c015078a2c444f483c500a624ec0608a6f131e02cc029804d14fe25a42f988e90d6e09e47da8fb71242137cab3401585620054302803f0ae90dc62eb86ea8647185c30c8a82802b0ac49ae8c390a1a0194028804d009e019c191838714de282c4c783b913de0f2400a89cd016608e47bd83e907c60e5c7cb83b506e10ee61cd834713990c8e36583230dc50b3e30b91ea8563143402989e9127629fc3d18a0b14de1d044c780c112d21adc13c82b113de273411c87b71d050ac60b58015092e2732060d5090d42533c17183bd24fe0ac41678367077207cc0cf80c08a1b143451a451b8846014c02885d5124e458c32090f686eb01340298f2d091631843668a2913fa186435e88e92a1224744c1837512b514362868559009a014c79684a30af2318449d851b22e629bc53f8a5f144a1e5c52a4579809a014c79684a30292195c6308b1d0c02014c49d8a6f14be289452a8d05117a49dc4c780191399156651a85590aeb04843d28a0a8ab31b34371832313d1151e3c789e88a1b014c02685df0a1a28d22a1cc37137608e44be45338bb205fa28dc5dd0181146600e801b14b513c60ee85a489cf128c0c585ce857b0af465f44db909206a2263c6672aad12c6258860726ba29da258c60726ba1db43da444f8e4e14dc8d3443d85e222e2217c28f1a3e0d72215d0d123d9105e362844e8813468cac943c787422b9a176c2f30e8a29ca161c0d712e1060607281fa82e31cbc29b874505de0bb20afc05b0c1a0b0c3084109802a04240af84b30765057e0b88ad502122a841d98015156624f40af8aa903021abc6a68ad282bf00545598109078e2ab4179803f07661d340bf8727127a0a3c1dd8ed906ce47a43ba8489201a3ad485a826d02be06640e482b915390f1e08483c592fe0eca0c0c17f05e242c43dd885902be556c56741719542005455981711582472435a87bb03022aa20b8c3b3002a2acc550827d03022aa4858885b240633f49a3852502e1060608483b3002a24f41e283bb03010f16367874d21d906061478d970d9e1d343cc83671db200fc3ba86732019042600a8ab3154205fc1d98ad902122aa41cf90b110b249ec48b892506622b040c08ad52162216c90186c504fa33f20c0c01515660bc40bf87270c321d0447488f9097e177c29995ef15a104261d980151566254c55e83bb06ce2ab41ea840305960b8c1a589dd021104961dd91e882170d440c0401582fe042c49e83b31a9a2b4c357935d0bbe1b2c00a8abd0e4e0f1c3a68177078a2b443dc89150f1a0e941d38aa9153a0a3c69a81251581042e0bb8ad115b205fc3c187a3157a042c1d58ac126422a7478f83db8bbe1c3cade43ab8d6a3e8a085c3b315b2))) (q (ReplayFast.packedGroup 6 0x34ac04180eb1b7e055473c831f03d6359218fccdf0c3618644d080a7035615744e1828f063e110473984490fba4fea0f5ccdf03d63a2473484f107e60a3c6b5455988fe03bc3094547901646f430b8b6f289633d42568aee8a8711b428e453f8c3a185c18882188a47186430b876104be11d4330451d8c36185c2a984288a37155428cc18b1d091326131806484a715f4739804b01f2052c23494628297186c30c855d0afa39cc2348448828b093c1298e2b05a63a3209fc1851b7d03e62648dbf027e36440a28d650296391c0a68e7f0276337c07c44c98376132228bc6190c2e197a254c61d0c2e0c1419484a8899313246c844df833233d2264c13d098f06146b244a98432379a245cfa71fc510d65f3912a85c31d441478367086a1dda0d1d1f51c1505ee2a892b482f305e40bd406d8c4e01b40d1848b05c212643c1865b0a4a4db493181952b3d122e0b582e08617149436688ff04690b8665885d5179230ec35787bb1701068e0368cb10baa068c17086271c6e1abc3c6839506162cdc00580ab0f8a07cc183430b9d462f22183c2e317590b865e486170d5e0b841838b210016308c35787bb16d90c1e4898b370016241c61d42e19226185c64e849311e62e020d1ccb10baa32c40368bc90b6e56f481487b9122a189c71b86af0f1a3a8c1cf8c3b00162cda036ccb100da2f2429b85d32242108c3968627117a22ec3dc8643113624548cb855b06260b82036c4a90992131c5e48c1d0baa01b431485d50a6e1cb430b830711761ee448a878d074a31145f482ef03463a7c6478c8d05c6319a183c5d505061e0c1838c45074a05ac562956d12be31b4245862c860f175414187830cae05ac562956d18da0b8c454862c80db12a460e85370992131c32b8bc90e5a185c036889d1132226c32188b712220c2c319878d060e137c40e430b8d121702036c5370cae1cb430b855b0d5e0c2c31988c710ea22dc488878d00da137e0b58be9158a4cf43a4956d18f2323486e8c6c86171abc29b872d0ab6155c14187830c2e0c4c185878d122212fc39c84df0916124c3168c6c89bf1abc3c6890b116e24441db85370c4e185c2db85bb0bbe157c63c858f0bba44ea254c4c717921cb42db84df0c5612a4485851718ea32041cf878c8a2f12a44858bc90c4e145a254ccb109523222286c7af277d137e26f8bc9118e14348cb8cb08a2f175c1cf82e08a1b31d4281c2f1073e246226fcbc909be22dc8908cb089bf16dc63a86af19021a5a264cc8902fe2cdc5e482131951131e6588c891432231c254c8b7224105c62f58170894b17ac084401582ea0052159c435002e169c2d48771003e4d6c15944538da2114a251d02902fd127e0a99280893717bc243950881fb03f408d422b85c6100c203819f045512464e083c51a6111f63658398825704fc4ab812a88bb0ba4160443782ae0bb2217c3e5221d005600a842e801700540054369802a0da221ac0150cf5103600a88ae8803005438c417b802a05ea1ecc01507b10cde00a8336879f005420043c5802a1a3a1dcc01514e90e5e00a8700870f00547694375802a2b0a1adc015119d001e00a800686ab005455c4347802a17e21a1c0150d6108be00a822e867b0054822433b802a18e2191c01520190c8600a8d6c863b00544cc42fb802a1c42176c01519c10b7e00a93f285a7005449442c9802a2bc2162c0150e410b0600a930c837300540dc42b3802a350a158c0151a990a8e00a8d38850b005469a421f802a527a0f1c015050906de00a8d1a8307005468b4143802a192205dc0151a2902a600a8cda808300540204093802a14fa03fc01512c901a600a8a4c80cf005467f4065802a33ea031c01511c1014e00a8cf080a30054252404f802a47ba017c015005d008600a807e803f005449b4003876a005417c828f060a12b4365877f0042007c2ae833f265a523c3aa80030b320f3c29683bf007e34d4aa39281009e1d646a68ac30ee60d6c6e380c701521ac40c88143021205fc028805306aa127c2918897100e018c0f883e3200d018e44887e32826043c78740539f0e3c7428e809c80a32a644ac85a31ec222b42a98a3d021e415a027c01505f2008400f948f007e1b2c3aa828f0efe34d4aa3932d079e013ca9186551d6245fa010c6cb046a1b7c37184870a5e0ecc00a82f9051e1dfc3a6935d12fe124445283bf0b9620e200fc2f9051e00841e480510e9a4d744a684911c4a0bec2e5801e80a3005401082f9051e1b2c3bf83911a520d7c24d804f0ea6471c22e8544809f00543bf86cb07220d7c24d8093007e0be469a80152a8e548c19a833301f609a401782eb1572087c03b87f6804325fc4f8816b02ee1dfc3058e250cb60ed43bf84e1050e03d43ea847d0d9615bc11a80210ea618f40ca88f480430be4147877f2b2225ac263887c803f1dfc3a6935d13ba182c018896b0cb500760d78f8280372a34401401580360ecc0298015003e1e3c028804f14aa29bc52f85e3139a00744f7816b0212183409190350472263a00ec9cd002a295400f801b0ace297a00dc9cd003e005452a816d021217c40bb801b13dd005600a801f0f1e00745c489e8803b005400f817f14be486c29b801d021202ec010891d245a4604536848b05be28d2010c01f0f1e27a40298a6f0d7a46b44e6401d803e1e3c4f4805314de) (q (ReplayFast.packedGroup 6 0x96c12e8e4724da3a32082c0011b22011c07c81ad1a5639a465b8e2b01ae017c127825d04aa38247468de70402365203ac0451b7e219c3f480011b2201d46b280f30aa65362072c0d1013f063467a4075808a36fc43688ad0ffe03e403a818d19ea03440f887a51a9101d62a781911d09011602280751cfe154c263407590e6206403c886f0f9a219c43580390002364402380f90c3a186c03a8e79020a031c07580df01ca017c7158d2b19ea051412d8255013e020c7048e471bce0a343d4837301e63592082c0751cf20584439881900f221ac43b80390002364430d8619020239cca3a84471d12137427281c123ba34aa080c86710e600046c8804701f2186430b847b12ba092c02f80cf01b634ac71589c91ffe06dc1348e8d1c12391c0ff8de680eb0584439881900f221ac43b88e30002364430c861701da121401085b51d6a092c3ac855d0cc248d47468e73078a395c03a40798002364430c846d08d611bc2318e7f1cf23a34739816101da04741e2807596fe012e7048e47219a379a022c8670fd200046c88185256a3592020c19b1d090006022800127ce39fa000c9a11aca000473680f908da154c28e886d115a167c2ae85ae800301144d08d65006a010471580011cf2036c07c81bb1ae64f9c2d78dbf1c8e39fc2ae825b08e2003c45988b1101e238c3ab925d0a7e148c73980491bce3a347048201253101160e78e688003082c0008e7f27ce06ac0228e73008238ac06b80011cfe055c07c81e90ffa21dc40894031d123e6c0ab861b0c3215740a58449089a3a3402e84eb00f234ac704826719a501160008e7f02ae11fc2be85ac80030104715847f037601d4082800114560554723825b1b7e035c07c80451a560404739804b00c21584a558e8882030114695847f00ea0414000808d143901160208e2b08fe06ec03a8105000228ac0aa8e4704b636fc06b80f9008a040409c855d00c239cc20792751d1206c408440618c3618642338060820b00d40198d6519ea054407bc0e9004100060008e8d08ea0104715825d035601d40dd8dbf01ae11fc0968e73081e03dc097802101c634ac022821c81ef03e4a328d2b008a517a000c1bb1b7e01047158cdf01ee000470480b51ce60414096825b04aa391c6f382010c6a360430a410599be186401a803714d604146b28de70c9a00b417e94ba825b012c06b80f90c3618643d988770892158474481dd1cd1041601b80331bce3fdc67a40b5881e13e405a4001849e000207bc1ab008238ac0dd8dbf01ae03e466f805d08ce39cc20784f9016a382403c881114cd02d694c864f040e13cc1af40798c3a186405a4075808238ac0dd8dbf01ae03e430e861900ea01e412580f7035604147468273023a391c70483e503de1ff440880b5847a0aec05a41058356092c06b80f908ea000470482651c8e0f94291887b26d100060d580d701f2000405acd2b03b239a2000c0490c3a186415d823d102220543d987d9000202d207bc07914550106020847f025a391c07b8dbf02a6349c0a1824b04d23a346f381051cfe148c46e880b0a7e359473481c5134104160d38eb481ef041407b90e11cfd03de020812d0b36391c36d8e8d0ef603da082c041025a391c23f81a7020a39fa0d3c0ef02ae10dc0a18fff049609a47468e09038e379a096c26f0ab10416020847f020a15740d3800f08ea3a340a1812f025a0732007c0f9001d07361a78d65008203e466f805d08ce39cc7c9840f09f23a240e68de70a7e202c3ff88170a5a34aa0e6c40f09f218dc9ff84c10c49069e02088b311c6148c09ac6db1d1904162ae80ef01f205441c3814300423ffc7238e8d049609a47048de7038e39fc042c76108ea0aa4291404183b6391c0d38041010a15746df8e791cfe11c406c8e7f1b7e03e400792bf20b5021608080851a5601140538d65006a069c6df8e79008239fc23880d903b6391c07c813903564a7c07c8cdf29721f0c746825704a2379c30f8e08810b041467a80850fe239a2082c1a71cf2041469581cd0b5d04166df80a71aca040409c81ab13e613742728da11ce501060d38dbf03b6391c73c8cdf02ae12040f58e8d04e227240208d2b01ce33d410c8135020a16c210cc61b0aba15ec2be8e891ce6419c3ee943c83d7055c06c80f90c3a186c12f847303d6379c13480211d2a039c6958cf5008a00cc979808304a61ea4078813483d7097c01b825321c1069e0ed8e47034e39fc24082d300ca13247468ab104d238246f381c71c6a071473441c7806e186430b814b04a607fc43f41a781d6054c0ed8e471cf203e423881c71ffe0084704824b04e209a40248e8d1bce148c01b88c311c6017c54880cf19ea069c69541c788e2054c30d8619090611dc7468e730a46236c43b8449299a15740e38e8883b7055413781eb063a184c7ee8e8d090239cc0ed820b837636fa0edc26f0c26118430e861b0c32185c0ed8d65014e15744e18449060a0ca443c8de71016096410c41db9cf20364137861308c2186c30c820b19ea076c69584e50a41076e9de8e7f1cf203640d581db1d121584021420b9cf205541058d2b039a35ca105c4e524f227ca0f5ce7901f2187430d80c701d603840738dbf1a5633d402280830066088473f847103d61ecc3d480f11412082a110c08301f20884a028e8883d701740738cf501c2) (ReplayFast.packedGroup 6 0x157418280c51ce6035c2d540c588ca031206bcda1129e512c9b6898d24be51bc282876713b20a9a06ac0111b7e00046c881ad1cf203e40c6819119ea3a140d1946c808739e40088dbf01f2382c3fe88770c3618642328043088d026626e844d1ce5010e26e92ca802300e4736800f1cfe1204008855d1d6900460008d91007239b40c28d6501e600d473c80470c3a186c00888e50fda1eac0c580431ce6512c0c38cf52a96020c03cc8951a55010e30d86190eb500460c58e85002200046c88e89036606f46954011807239b40078e7f090239e430d86191d6a061c2bb8cf51ce6035425c8465013211246958877112a2234a17400f800236440088dbf001e03cc263400f802236fc06b8e7908e200046c880470c3a186c02180ff1a56003c45580790f5103fe73c80111b7e06146b280f9030e225467a84dd0a32035423885510221035e01a803309be3592021c0111b7e39e40218d2b03163a1407c81851aca1544086805e808700046c8856500863a22067c0cf007239b40008d91008e03e430e861b0f5601143f684dd09ca049c739855d1b4101e6041805f830e33d2022c61d0c362b5a008ce7908e200046c880d90022359402f8e890aca06bc022405f806a00e473680011b22017c67a8079008a15a473980d70aa2512c2688e8481af00049ee8d90808b00046c888e5008a1fd203cc0011b2206ac0d681051a56220491e80410a0e39ca02fc0011b2200d402f8079035a34ac021804480f300046c880f3006a011c07c861d0c3607a43fe89e70f52239404180431a55017e07c8807020a07a2022c0f90385004673c84710002364400881ad1a5639a40c88cb71d0a38ac0c68cf5006612e45fd8104808700e473680011b2215742b493db1ce500460088e788083186c30c85690891004606c847102fe004409080430b3600e473680011b22337c2ae85691ce611dc207894f26da263492f941105ae1bd201cc0391cfe185c30d804508da10a42a78e850a8606446b24039808a186c30b80411aca00e46df805f0a3610a202fc05f1cf2121401c8dbf02c203b4010824b00823594237846300f23a347398813078a2dfc40580759c8e14fc6f3403980be39e401c80578002015c6c8403980be39e424280390002364402380f90c2e01d4723816307b216d471587590ee2035c746846f152501d60208d65008a00046c8861b0c2e01d4742855508522abc9378f8d08de39cc1a0855d1d1a2674704407580be39e4022861b0c2e065467a8075095a109c2378e8d01fe0f9436d8e2a81ff186c30b8045032a33d403a84ad084e11bc746805f1cf2130c06880411aca00046c880f301f2337ca2680ff060a0c441468de70daa158a03ac0d100be39e40008d9100823594079803900ea11bc2318e8d1ce61b6c6c68e2b1a560f9420f91d680eb00046c8804701f210bc03a8e2b04be04d203ac0011b22011c1f4901c80bf186c30b804508d6109c25b8cf5008235947c28555032a3a12020c0450072186c30b80751d1a11bc21380411b7e0404723812d0002364402380f90c32185c1ec8e2b04ba035c02f88c30cbd04060208dbf0c36185c02280751d1a11bc213815d007200046c8861904be052c71581011cf2121407782ed1ffe09a47048de70eba433433088c3103503862d687510b69010630b861b008a01d4746846f084e066467a84bb008101d60ae8039091201d409c8e79028638ac0a28e47029636fc07680e0829700046c8804701f20b0a0a2c1391cf21dc415741398c2e186c02280750202109a096ce79020312dc25a8cf5034a3a12070c2c10b6901d60ae861d0c2e017402c846b08c639e473981431c5600246df807901da204c5bf880b1bce085c14a84de801300046c8800900af06b40d78d2b29823a22004c489001234ac66480e31c8e039440888f0801305740a18e2b091200046c88057058a395c72380091c11015e30e861901d233d402b8e0905760d6411e40578a560402022c03900023644439886b10da219c40c92bb0ffe1fa40228dbf00ae118402e805908da11ac23784631cfe39e47468e7300ea38ac0708d6501ca038c0748d2b19ea06b464f9433057613747048101a98600b494c40e193ce00046c880470c3a186c07980e10f5206ac0d68081143a34aa072c0011b22187430c815d058a395c72389a71c1103860008d912792043c66b830506a24a54723407580ae11bc746846b0db639e202bc0451b7e015c6b280e500ae359401c8867008a36fc08280751cfe21b43ff80011b22011c07c805f04960384715825b04ba09547238e8d1bce1dc4194837b07ae079a070c0011b22011c07c88670072017c12580751cfe015c6b2815d10d621dc30d861905da39e40808d2b01c225747399475088e3a2426e94be820301d473f80571aca057443787cd10d621dc01c80c51ce60404073842119e9031630d86190271015e01c8867008a36fc08280751cfe21ac4f388770002364402380f90c3a186c30c80f30f5223942ae805700be04b408e8d2b1c56020c67a80e7018a391c1ec81b71cf211ec739813989ca111a062c25704a2379c6258e0880af01146df88670fd221cc40780011b2203e402b80d701a203647158cf51cf20f6408782cd1c8e0c14742853f099e03146f3412d8002364408288e50aba011c07c805f023a38ac65b8e68823b))))) (q (q (q (ReplayFast.packedGroup 6 0x46c880091aca03cc008800f007239b4023861d0c36186406480830f621eac40c887900b21374022844d0066111c02b81231d1a01746df823f02c203b41528e0880b3186c30e80011b2200246b280f30022011c0158cf501061eac3f687d70f52012c739800f01f2016403088e52792327c2ae843f143e08cc70489e11bce047412b8e2b07b2391a030c00f0002364400880091aca03cc0158cf5008e186c30e80830f5a1f3402b8dbf1fce506a02cc61b0c3a00046c880091aca03cc0088047005633d404187ab10f203240258e73001e00e47368619008a113401980570aba3a346df821f0d025092025c02b19ea00046c880091aca03cc008800f007239b4023861d0c36103ca0a8e89008250b42ae804b1a56020c0d983268097016401c8e6d081e00ac67a800f282a3a24020942d0aba038c8d284ad009606ac68c4059805633d400780391cda103ca0a8e890082337c06380d3019246947158d2b0982023c225404b8002364407c8f6f015e22546df4041800236440048d6501e60044007804709ba13ec69580c9010606cc02240338c3618642348446805700e4736800f099a00246b2847f0002364465a843b004e46ac01988810fea00ac47280571b7e058416f82230b6900ae00780391cda32d4013802b099a11fc21d91ab0136337c2ae83850b561884a624033807239b40078b6f1ce632d4013802b1d1a11a430d8619088e137475d402b801e00e473691ab051a03a40048d650002364466f808b1bce00ac40687e5021e0c447238163059100ae0048d650c3a185c65193031c12295c7234009807239b4007847f0c3a185c020815d00c2002467a84cd01d200cc65a843b0042379c01593f92a2a0a34757821710120392004c0391cda01040ae800f08fe00046c880f90c2e01d40048e2b07b203bc0a182ed1ffe09a40258e471d1a38246f38813103211a41a0880b0fe639cc9f294dd060a157408d80f10251002603a80391cda010400780011b22002474684691ce6103ca259415095a3a2402c91bd030a1ffc0578dbe80b3003c04e80b11a550026030804102ba00e4736800f08fe187430b80590fb6002401080e504da204c6f3880b1549016603a805900c200e473680410022003c23f80011b22011c30e861b1032203c07280ed01c636fc6958057010602143fe80090fb21eb407895150952391c1f281e68013010403a805900c2003c0768dbf001239cc02b80e31a5600e4736815d08fe337ca198c9f09d60aec7448e091b3227b40708571083a1dac1044085801e00e4736847f00c2010440c80e501c634ac04180ed1b7e015c407801100023644023861d0c364aec3d48c9f01e20aeca8a8e0909523ac203ac0610082004401c8e6d001e11fc0008d91008e03e430d861900ea21dc408804b1c56034c3e088e3010a3a3407280ed1b7e002473980cf089102160308516809701040ae80391cda003c23f80011b2218641ec80ef05da3ffc134804a80eb01840208011007239b40008d91008e03e430c861711b61ecc06880d31b7e38ac16989ed1d1a1d643304061807239b4020815d001e092c1768e2b04b6097412a8e471d1a379c31b8a80808339fc0c68cf500c2379c03a80611bce023401c8e6d0002364466f861d0c32391c0428e8d258e18dc0168413081e3c3431a8e7306ba119c0208d8110fe382440c89a6810b010c07c8084811b00e47368cdf00ea391c12f825b04a23a347158e09258e00ac30f407581f64bb2030c0391cda003c23f806104aa095c7158e4701de0e1a030c04301f201847468475010a391c03a88b128c101d600880391cda003c23f80011b22011c07c925d1b5a031c1c38e2a80c301d4723813f0086004400780391cda00046c8804701f2337c02b80d100c204ac7398341016a382203ac043002200e4736800f08fe00046c8804701f2056c1e282c5028636fc0638e2b00ae01840f48e730a8e1ffa021c55d001e00e473680011b2215942b48e89014639ca019c0e908fe057466e8020801f003c008c0350066027c6b2400f9cf200446df80d9001e39fc01c8e6d0002364407c861b011a031474480431aca03cc0f487fd0ffe200c43b89e71016224c7798ca51ce6157403a40439cf200446df80c51d12010c67a80391cda003c73f80011b2206447428eb7019f15746cc40c5818a0754084808d818a00446df800f007200046c886ed0d1a1b9c37981af1cd232dc715808d07d60ecc0bf80cf0eb2155c402889911de45f43c887a6819f00446df80f91065023606280111b7e00046c88e69196e38ac0078e7f007239b40d78e8911be010c67a8e7901f212e40468d6501f65454419828f001e39fc0ae8e79002236fc06c8cdf0ffe200c8de8893171e053c6f38e8d064a1a141df8764811b00446df8cf51cf212e406c80391cda00046c880f907d6004c3ff8803237a28f4449819d171e043c0a7828d1bce0c147378e8c8087031404680dd25ea39e40088dbf007239b4062800f1cfe06346b280011b2203cc06c80f91c161ff43ff880313ce202c4498ca50aba010c7398075881e3684a2584dd095a259cabb805d1d1a4b1c9368074818b00446df8e790002364469581ad01aa359407980cf010633d40008d9101e600446df8d2b035a39e401c8e6d001e39fc24080f919be382c3fe87ff10ee279c51e8ca5021e) (ReplayFast.packedGroup 6 0x4b8c8548ea91f9e3d54025c2bd20e101166ed86750ced00ae015801300120fbc8ed403985ce014c01484812a4e4e0a012d1f9236e00944a680ac8057006c015818f0026002401390e107760fbc17482e307ae00e4025810900b256840228237161a447484890cb1d423d3c5649012809706ac6ba84948073006c013800921c20fbc17480392b42016402b8d7500950166906816d0c11015e0098027244e057caf7958b0db61972025c1ab02be012604483c08073006c015818f0026009c87083bb07de0ba417192e302da05d405e91c90072011603d84332b1e00b4a6a899a807300242458fd505c61d641eb8237161a00e436d817f0aaa432484489a322363d2c5d8915080733bbc0bf85551d264324844806b223500ae013801b21c20fbc17482e70026014c22e802912ba1204121865d0d2224ec8db802b25c605b40ba85cf017a0122015c02b13022f8a00dc00905d2004c3bd86db202a19fc16086d7004e001c1f7818f02ca05fc2d781d10a1205b4469908b1c29004e174801f0cfe011416a869106de0fcc1fc801326c60e4c381870b0e2e041c1ba882102e600ba009c04505d2007c1b383f307f2009c17180090036004c01c92c88093052430840398cfe1a4401c84810d7100e60038b3b09a205fc21a913080370dbc1b392a880270fe400481a905d2007c33f80450d220dbc1b383f307f2009c17382e300120f5c01c843109aa2c342408fdd1dfa2cec8979081218244dc8968a530026036412c801a8073177402181751f3605b405e8038808b0ba400f836f06ce0fcc1fc802700b60b9c171800905da14a436c8355000e13b43258349006e010c0f08a2b008a2be4043937f078101167118108806f0644003402780b60b9c17182e9001210343a883b9004e0fe400f836f0cfe0dd4a3b80370db20d5423c864b23422f7c4e18043a2ca06a201bc75105d20b9c1dc802706de0dd4381801f0b3a46dc33f83f307f224d4171840d1c96157400483d705aa0e4c3ac8293225e420489890c121c644dc0a680d9006e09640249472804f0b9c17483b90ea224d402d80090ef6405436b82c10db619fc01384050086063c0fa4043880a0f9c1d891db1dde101409d87510aba1d641eb818f032e059479d834702fe0cac8c780430b1201140f88801257e012c597915a80972a642d140459dde423c8468bbd0481010e38290f908b1009e17482e707721dec16090152c2219fc0b48751126a0b8c2068e4b00b6009c42a870524e604bc1ea83910d5a08340288414804f0b9c17483b9202a1decb0882c102d252043a8893505c61034725805b004e1a9c4178d2d072205dc356820d00a24d12013c2e705d20ee43bd805b0582405433f8751126a0b8c004858902ca010c22c8415004e00b435683910515010e9b686030a0212841ea86ad050e0a2408a802e80730b94084400987fe0b9c1d9805707ee0b8c021800907fa07dc190805300521dec16a8481072608dc01c8b0d17222fda021c3b3030a017201cc03907520e7c57d404195fa0ea45c64039878e2e1a004c185001100a60a182ed0ef500260f983fd07ee00249b191f907ee0ff40dd83ff16c2062c3c5802a80130ff41ff83f70072445400482e30f961c2c19a8b3a80130ffc1fb803907fa44540148041236e436c11c82e30012017459d404187fe0fdc01c80eb05ce0104a1d804323be410409081230f423302021c2e701d616740fb80208083405449d816112b900e601483fd07fe0fdc1658039008a010c1798a2310b6480c02580590462278490b80410d8a2f22025d283236e0162021c0eb1736010413489e116c2438c0a991df047200842ce8c368073025c02183fd07fe0fdc1eb834b00720174025866320aa0b4c10a904e80970c3c0a380f30682012c02f90f504be0d844258a3d2795017e169821521e1012e3ae875f21ea0b4c878402980860184014805f061e2d0a014c3fd07fe0fdc0228b43008227845b08e110052012a030cb5107fe0fdc1fe91150e7a017e1fe83ff07ee0cd4385805d0f960c6a02ec3fd07fe19dc16986f880b306ec5b0404587fa0ffc1fb8039008a2d8202bc1690e061c2c169877480970b8ca6a404383760ffc1fb804304c60ff407583ff07ee0f5c7fd8fd7028227840208fef04ae012c1b08121109e214c46288b500ae40443bd8dab03ee2744807405780ca0b4c2408461202e384c332404b8eba1d7c80b82d3202101161fe83ff0695010e7fd8ff306823f5a020c30d1bd900e64d081fd1c2100ce3a592ac805743cc8288341223900463a88bb4801f005c774400d8912395a004ca9502410006007800d00ae36fc02f802b1cfe00246b280391d0a1544007800d00ae36fc0768033008600046c880f30022011c07c861d0c3618640bd850d0fbe020404188771a56287404c80be8073003c0068057031636fa019c1ab001b00046c880091aca03cc0158e7f008626c43f680391cda003c30c803309ba003473984f71d1201045b78cf48067186c30e80011b2200246b280f30022011c3d58a3d005639fc01c8e6d001e11fc75d8cf502f6020c7428d2b0996524a015c009001e012c02280331a5600ac01c8e6d1f8a246a025c045006601e2022c00f006634ac0258e73000236440048d650c36186426e84ff1d1215ac22688810fea23940d5916a8067012c739802b19ea)) (q (ReplayFast.packedGroup 6 0x22c55f808b05f20a3c3c180370ea201fc2c2835d0a7a0d543c1817321a61094160852b095500de047935d06aa022c01b836702d64c4c0354037811e4d740458c9b013203b401b409981160b043bd408f85f20a3c3c1808f004214a404b85cb06ba1d340be8610811f0be414787830a5603bc04b85cb06ba023c3a683330c222e643c286a1050e50c411440978c1220e44bf408f85f20a3c3c1835d01961d346988b990c21022e17c828f0f0612140b5808b066a0ce40b183d904d60084295808f1ca61da43b8835d1a6226e467683d31a462cac1df8838811f0be4045833502c64f12045c15d278a05ac045815d030a00440f2845f011b4d741e9408b82ba12144dc9363051210042d6404784de363a01ac047006a25b2043c2c10dc9021611786e2810737d485f8313222d02067fc8ff505763d8a03cd06921f60d048944065830e019203ad14920320c3c894406f832205cc200800680d70d24003406585060ad202ac1bb134206a2022cf5b1f823d640d78054807f120424484d28067004c1d94005a0124514825913f0ae60012014c22f0dbd009e23c867f0dc9009655d8bdb02463152011d3232b321b9200dc6170e520bc429a881d0a05006606186cd07cd004600983ad23d1003e0078321007d003e008802516ca004401280190026003c1ca91e90816008c2b6400f80360064008800f2ba6009463b803317c60bdc64240259af6004c1eb8029004e009401fc6cb00261b7a01dc541083500ce00795d30e9a27ac2fd80110d96004c335957513ba1b9423c84570a6200b46ec40278032003cae9801b0562004c0138c6717ee32ec5bd82f71999009e00c82b100260e54205802307422cc200ccd7b056230d40138d7b00260f5c00c8029872a102c0118292804f35ec0088c1680330064012c6571e5e05fa00cd341001e574c3a689eb0bf6006c008897f00261b94a558ab7026e4d443bd83ed02fe17642e3951a801f00940078d7b185d003e0138d7b004a1d344f585df001e080c019400f802600a42058d7b004a004400783bb1bdd003e0088d7b004a004c014840b077a2c0c1588c190e4a185c5e78b5100361d344f585df001e2e4c00c877b0b36005c01d40198cae19ac86a8c37118e234400c400f9db2003c2cd803b80de31da014c0271af60094008897f069e0d9c1f68023185e305c3a689eb0bbe175c01983630052242c37b88b71a0100ce3a689eb0bbe23341588c2680531d344f585df119a175c5cb842d160900960128027872a004c20580231af60f5c149402386de1b2c0098022804b004497180110e9a27ac2ef8025004e1ba48bb8e3b168d00960bf801105621efc393878d1216467c5ba801105621efc01280130f763f345c58bf1001e47a2012c01b00221d344f585df0562004c01286b5004e05fcab88b490f7604945c540278d6a123c1b84025804a2d1caf48be0804b00945b38b630e4a0d4a012c12304fa0bdc4bd80330f3a31fa011c6050dbe009407482c88023004c36586e30a5e1b7c33f801f08161d3434083550cae319c11a89eb0bbe35ec15883bb077a008c2fb85a900221c6c1ca802716862e6c5c682f51789009e0bf80290a6e17540134029965a30bc5df873b1989009e0138029060630dc01d864719862f42014cbd9005230dc01d8bd2805309f4441402796a210f41ef8b770e762b8a011c0130d961b7c371852f0cfe007c20583bd05621d3402d89eb268208d46bd8e250c160d7c2ed80a5051600b40c9802880374d040844013802600fc4bf40138026006c013802307aa01d2011c0450036065c0114027808a009c1d88022804f009c035894d095a011400d800905d2004c02d815f0e1e030c03c808107de0194084808901061dec22e85af02c9020e71a90bd1efe388c02a8195061e429414e408180260ec401c407980b601ac009801b0986112c1c8807480d7006c00985dd02da01ac03ac197007101ae0bb83d480cb064400d404580360644173801305c60eec022402586ce0092030c4990cdd017e016845280bb002424f4059801249a202bc0092501014e142800a8073100c004840480570ae427e40299802562a012c2e305b5008e0098009080a0f0c00d802705c6008c0ef80250bfa177402d894d0a4a138424c80311e5a383c22d40258046006c01386090bb6002400980270046177c20283c3003617441718b3b02fe00943848029121645f40158039170a072461d4039ab8246b2015cb0b2ae22ca2014ced71a5e2c6a012cbf317fa2bf45f58bd50c622e32011c013001210141e182e31676009c00480130356006c1eb88a7032206540b680231c2a0dfc2ee40239e92402c8438fb31a3a1ffc8de8fe70bb9006e00482e90026009c171801b0056101401484db004a27740118d3d0072229c4db813b1ed2014c0d583c302da075c1bf81331c2a015c266817f167619e480585552279015e59d8e152286402c843911921d2450406c803504a20e8a029c027002600240158405003600a417484db004626dc4538d3d02be1044084404b82ce05bc1ea402385d20b8c0ae95150072008a014c013001200ac20282e905ce006c013805b05c60f5c1478045014e05746cc805308ba00a44ae8039046e197431186912632532c4538f2d00ae0f5430881771c664b8c7e78f55215248a4909804a80af06ac0b681d71c2a) (q (ReplayFast.packedGroup 6 0xcbc0bf413785622fdc9ae86010bbe0f5c01e812b00061c945f18bf31d8a2fd2012cbf5026e2d6c5d18c5b004a081209bccc7177e0bbc1a88ea516e904d6155816f067900f69ae86070c021dfc4a687d5046a126401e82ad0c7904ce4bf837d079504c60018a14825704bc1d98177025504be00783b2803b00741e0412d8a4e300c1af412ba6be12ca094c28f0ca502262c885df290238cc2738088803b00747b881b12041049e0848e330c1a0f02092c3b91c6900663c18018809306ac3088048823b57c415c868b273d046e5fc810517b9046634d860e81b30b8406c8ee8822f14548b5850a822b14ecb09933682230f0c6a740bd970601b45bc40bb8df61654228860e80730ec40b98033080e00e40fc81f7064200ac24880bb010e22a4a3b83930d5202f2087c7a3170102f617f80bc821b06ac886903720e606cc0fd80df1f3900fe242803e820f0024204408b876a022a082c03318cd00ee253803a8203003c25940fd877a08aa07dc03307a103b61dd80ec81df00cc20540cf8ea21cc43bb921f0066033a076c03323d103ae29a933c81d3000c08b40cb8776032a068c49d1b920ef4af5847f26b6034200dc2130035033e2d38322818f0a641ea40a7814e2f02022ce231efe0c3c02240c582ba2572009c1f30786004c20340bf876230ea05ac3570111018e25e8081061e3ea486f82bb2201000600091ea801300240fc8161019d00ae0318513016a02fc062925700c60f1400b855d090a03b41ad816100420db43b4876f04d60f6402d899b018e03f40dd802b0a7a05ac51f402b835653440bc802a817f03140318485017e4b62062c06301da05842428c8707b202d498983fb003e4b64a47831b018a45ac50640c586361e2c6ba818b13ed018e062816100c6015c3724063818a03a407585a700c61b92075c0e9017f07cc05f40e981de03a44ea80e925b200249e340e983e6031437280eb036e120407480ef0062034c0b68e150c1217740c38f1881d3031437280eb036e4e0c24080e881df02d44bf90d103e6386a062c273018a1dc493680b5291e07e44ea40e9a2da549a05ac3f502c203a40fd816b079a0fd407480b502c207ec19f935d085503a607580ed07ea54dc3b886e4805723ac1e69047200644ac0158f8d0aaa067c89940dd81ba03a41f1910481d30fac06ed07507c24202033c03700ce00244e08dd5030a0fd439940d987760a3c00993c723d20584070836881231dec20586730ce207dc0fc8020811f34fc49091cc80cb09fc7324059a34603ea027c059009e000c1eb80e902fe0ecc4f582b10bbe191c4668cc316362c7c3009349007901663d18b36809f2cb4027817701dd013e0b68b2c8007000c53b400b8bba136a001c0590016023c1d3839507ae1e8c0018b3701b2013a02cc00b074a1e8c5e4404f80ca2ce402c816922f1002e082808f009e0e540c580032b7e002c2ee404f811e25fc1e483e107ba1e2c1eb804f0122016498a86e50ee24402048c3e107c61e2c047839507ae000c080907712724a5c0db404f811e25fc1e48109056203a44f586cb072a0f741f1878b0f060e941eb80dd2b7e002c5c68b4305060e64048810702023e2449c92971e46273c02780b3283240945d7838d024634245d94107850602c40bf95c90efa2ce47d5410582ee023e3d1808f073630ea080c78b07c60f7483e408f811e03be1eb84b314ed023e3d2812112fe075c9ae407d82de1dfc077853100fa1bfc07486cb0f320f244f58ab708f21a1c09881770c16023c20c859481ff03a4ac840fb97ae0baa052c617014901ee30b87250dc101ce03d80730b520cda07cc6b70f16221207bcbaf19862efa079d5bf237503c61da800281d31d341d940e5802650c2071c3b501bb06d400140d9837e379206bd35d1c290216365808481ab385478c40d398861e8c64440d1803e00e2067c513010e16ca065c3670071031ea5282b92b1a3c8c36f848701ed00760d9801c818b12240b18020817f0cfc4ea40bd860200ba05ac1cb23f502c60ac819900ae0ad2041c0831fe102be2d385a903f6007c160865c807b1b3411a803d061502b6109872d1195029e0368bca814b14d439586e08147183cade915e80bf1d3c02f409f93f2084c359872d04f60e74178885b10b2190c2a4883d230e24b44458699063211bc12d892e813b3ce479e912280e301c41c690970aa23f9204dc1d31ed501c61c6854f0aaa3fa2037cfa9225206cc82140359c2235bc205400380060eca008c13d0069000e01b800300221b8a023c3e318ba310ca3d8c58802300dc0018011138226e40b58cec8007011c03383b305f20a3c0b581190322000c04d86750cd60d0c99183d313724d8c038833325d601ba04dc00302d6019c01b82d507a626e2001c04700ce0ecc001817701f60a3c3c186cb1a4625fc10883910a8a10641af400385f20a3c3c187510b0a0d7403f853d0136000c9968d09012a0efc140409b8ea25604054406780220eca023c2f9051e0cd419c80470b160d941e78070808f0be419a8047006e0a3c04d86cb013a0de49509547044a019c36e91c70d05027604d86cb05f2348c00183390542010a04dc2f9067200dcac089b90d4201c46b489d481331e0c0718018811f13d404a4037806e0eca033c2f9051e0e64033821b052253c201bc03701170dac08c8c9a806f) (ReplayFast.packedGroup 6 0xb401d80e301e603dc177803f065e331462c8b2d02162dd201fc2ef163e311c64b810b16d500ee1d9800f004e0cfc259402fa6ba1804013402b814a2162010c0210b5500562e48014804349b40b1802103ca1b9401991a30d22513c80d802b0bba016c137895d00761dbc3b4802f06ba4bec0c1402fa4da058c01081e50dca1a44a27901b005617242ee402b8066135405594c88043058c01785ab07b249b4348802109ae007c16a8033289e009c015901b00ee11ec0b6803f016a3c6201fc16d0d4500aea27805b07b249b4348802105aa00cc01383d909ae007c316860901a9008693683d904de00cc0b180e70042120401f85ab00b6009c11b94cb008600ac9718e150c12235c94d40438d220b54316402ba4da16ac1ec869100560b5402d8033004e010c073816d0c5a042471a80c301f60122021c03302ee0062013c97f26ba075c013403d895a32546628bf516ea12343638c13059d009e01383cb025606d40034027a6ba04ac305803d003e00b42ef82b10266009c0218c5718ba2e940c4874b0a72341430b953080874d74095860b007a007c2ef8003119a05fa013c02d021204ac65c8c59177e33146179185000a211c5ba83451659007604b935d03160f4c0514007804e001c2d7801c800f009c00c935d000e00946a740079c66177497180070716457a013c17f1d2e00142ef860b0c1a0ac401e802d01e2007c0798331119a24446628cb90b7a2efa012c78306fe13149de8510803b4d7403c8108803305ac00e801912fe1e0c3068e330e1e0d24971915e803b05ac0468019000a183401e801d23464b2200ec0190c1a00f408380f10bba05bc1c59516803305ac00e897f2346041c71a8018803b05ac5eb91a3024a05ac0848097020e468c061838b1c4603c40b7951501ae4d74002805901364f1c1f0901b16ba01145d48aeb10a203e45d040198186049a002c3b30eb20a0c1db8e2f0f0600749ae816b08fa1b2c15885df00a6007c0138061268e4e0c36e80852832195c0458019016201748fd81870316564c04082b7013a4b8c4da820f000a00941ee806b126622f445d8643010e13ba00cc3b3003a4d74365805308fa0a0c1db8e2f0f06009c0309383010a022c158941902d605bc00c8d6f13f6268497185dd00860aac0bf80830ae601c41f18ba4803301f41d9801d26ba1b2c029847d05060edc7178783004e01849c18085056250644bf93470c5e007c0b580190212177c0b78081107204d419e820f0bba4b8ca8d8bbd008e05fa043d4f90e522fdc8d48c648103180420a809508321a9a03ec3b3003a0e3c4bf401d82d60a0c1db8e2f076604248bc87030e160bec307807d23e6030c0b48b591ae6007203ec283076e38bc0b789fb2b26042414183b71c5e006403cc3d3003901be0748c3a80d74b8c251401f803e0f5c069812b003e000c0bf92e30bba1c9c63d83b326ba0ac42ef8c131906330c3c6861718d6244448584b11a124b0c084813718ee4614035812312122eaa035c17f0e4e04ac971801f000655c40758c17076a2eaa00fc06b003e3222035c12f1885018627a807c804f181436f869b062d007e3c780d300de0424030878f001a0ec4019807907660a0c0b78e2f01de00d400f867f278e009ca3b8bc700d501e6037810900c201e40bb8be316362eac63d874507520bbc2f581ed02fd01e603080678762019a037c16b00c3305c030806f17562f8c6358079123a462c3b140798e8a24347708c7b00eb05b4084406f8f4204840308c170d9a1e3c5d58be301a60e7c0728c8300c62c6ca6d8213233e140c0bf406380661b3437188e709360ef42f7801f06421aea030c06100be34ea030c78f01a5017e01983bb23d203641908009262d01461de830680971e04096402fa78e16b2016c13717b90046001824c801b0ecc0dd813b071e0fd401981ab01fe1e0c0bb818b03f207dc0c3800d0c1e0c84043877b0cba22a424293df00120384900835c801b04ec1f883f5035603fc0c280c7001a012c0b9802f030e07dc0de81bb07220e3c019878300be0924008877b0cba00242d380e10646366c2508451072e09d428f80610a1e08b2008c00d027603fc0258173005e017c124805107e20fd40d58185018e061c0bb81bb07220e3c0198783023a004430687510126107405d4011801a04ec1f883f5035603fc0c280c7044e061c0fc818b02ee06ec1c780330f0600440448009015e1072008c44515fa4c2403c400d830a0044066813b07e20fd40d580ff018e00b40dd803302ee062c0fc81f7030e018c2cd80090b4e038400680cf00de02bc527406f80de020c45484d9014e05fc5df8bc3175617ac482406fa5c6357c36f406381223392008c02d0402061c0fb81f9031605dc09d83f107ea06ac07f80c7037a06ec3ac803307ae0c844ee80a1010e1dec454865d048e1214004855d0ea2033c52784d927be4b8c26e813f002251740378063010254ea031c063017a01d42f58b7481032d0c25e8081028e0cb4788829715ed00467b485e9017212f403180810192274c0088f111eea18fc81940c99e663e8481d80c9002102e60a08f331f4240ec7fc813d0171050678189d305b2351441a886921ae08ea09fd11321fa3f448a5863f1ead04ee01c83b28177024c05d41398aa23ee209bca7705622fdc09b812b0212000c3578beb17ea)))) (q (q (ReplayFast.packedGroup 6 0xecc29d8015002e002c1be800f02fe000400f84230766189c001853300be004200ec3b30006007402f8b8c803b005c0bf800b00060e7c00e927b122e0cc4151801e803b002c00cd0b11695005e00583af0002000c1eb80170032272c5c68afd013e4c7200cc00b02fe005c00c800f00022f2459b8213000a4c7200cc00b05e60df400b8b3b000205fc39581090c2e006413d8e8320621de493d85d10a9a152c492918f015a3b845d740198e8a002c179837d167605fc0848af70032176c0d0801e8033002c8c78b1f271e32ca00bc3b301b2000a005c00f001604840bb86f0801705dc0054015ab1e10e421d936d146e2f1a005c00f00162f5461d8003006608d41518105183e2c2c61b8075092e2d42005c00b02da003c0018033003e0c14000862702fe14cc01184e308462c2c008c3d501fa453a005c00300be2e6a004c00f295d000600083b2800f462c71d4001800e00040078003006603944cd8675046e319c36689e1041e1b944de8ebb0e1a002c00b800917922cdc5c08cd5193a33041d486b704f208e43a484430f6e439485880be8013000c0198c670022005435b8745000600cc63387290752002465e8b73192609e411c87b7106242c42498c2902ee32e2004c0030066319c0048b6b19320d3429a817e80130bbc3188903123e20f418a834f0ef6002407783b10e6a2d4200bc00f00061b340198b4b17fa2bf40208beb17e62e3431885ed17aa0ec40bb80130132164c122401582262d0a008cb33163e2b9415f8b28801708dc07286cd006619d43728ebb18ce26f434e87310ea224d43ba82b30bca16a400b836d07ea06a41aa800b02da171c08a4001801e001c001889f178633445fb87450002004466280151662018c0608c96802b003c0088cc519a2000c8188ea3186a242c1d8801322fa2dec25292488023005459890310021005600182a318262dec3dd801182ee30d2000c00f0006001c5fb8cd11786004461a839f0f0e005400c8b31077a018c1518c97003e1b0c246800116f500660038bc317ee0064299801e8033003c0088cd1186a00541cf85d1000600cc11a8c67192e3334318871306ee32ea00accc50baa05fa008c00f000600cc66883b102ee2dec009940b02124c8411a8c671662325c24b8ccc800f017c0014005a33e140a001c00f13aa000c5ee800316ba0044007801d00062d746318109000e315c20b891f258600147389604800f003c00e810900062d7463180050f0214ec0038177181645745ee827d02421d440dc80191282311c366918f0bea005422881168033003c001915d02422f745ae8011846208e44ee8c5e800f003c0018c6316ba00740848005174a001c605827d216249ec49287a1024200446239439231e007c2e88454802317cc77088e90235000e002816d001e006400187a319a9000e00780050f46000c45180110241000e3d18021000604a40134021801e1d3c6f54003801e000c3a789d48007003c00280250f4605dc61d804f19a20b1c5e4828f07a2000c1d9893b13ba19ac3b9936d134a2e4400b838300ca00840628c3c804f13a439883b2804b003c0874019801e043c002816d000a05dc012800f07a200140018109004e353c00c80b31f5a003c08480050006009c1e88d4f003202cc014802d031e0ecc0bf801702723d7a00cc00f003100b60078fbb01660062014c1970b8e062cafe4027801e04240bb95f30bea19a41e895fd296a0372012c00502da00140bb800f0212000c3d18cc118760bdc5fe401d82da001200cc7a319390046364893b13ba4d1c63380f508f2012c117400782ee001600789d5000e001400c8b5d17ba003c631874518b2004462f892b188e05fc96688708023003c1798c630e8a316430c801102fe4b342274011801e318c62c837d026200443c48073003a488c6238493011d007636688e700620b040144019800a001c00787a3199605fc00780190d92007464e8b8100061d442ea88370676334200cc00f00322e0200ec00f170224ac00cccd5009a2ff2002c00f00322a9c3ac816b000900663ac801d0009001e3ac800500321d6400280070f460df462b8c5916ba1d0c29c85e30d8a1e4448f891d245a462c68290b1003e2e94012801103c6317403d8bdc804b462c7e68bdc8033006400ec16b181500663d18007801e001c007817f18c6332c2ea8cc10e0e2ff2003c16b187500160078121004e38cc306802d000a0064003801d14fa332c53c8c631982013c001802f17921ca4762801f02fe003c1c08025193900be001810902420ed404580370206450c826914700ae043406d8471023e0b443f083812555007656f8121004e00b40028109003a03cc184817e803b003c01680070c1a0ed4045803703f6060402b80df04c21e8c00e85d1187e4b7c371402d82fe003c0168ccb00de318a016cadf0f46315c605856717b9009e090817f004e0424016803b000a03cc017403b821226b4017c30915bd00b6084802d15be14dc2ea87a31816292c5ee402d8ea20ed407180a8804f003c0bf87510212332c63180e9000630ec3c18005009e1adc1978c9d004e0a3c17c807f09c20eac00f4027801e05fc00185d51a5e244c2a486b700da33444cd820f05362e02007c12b0766003c013833f005a0014080402d87660ac4323800f004e0cfc084802f26ba177c4bf817f0256) (q (ReplayFast.packedGroup 4 0x331c64a9187053e55a4ab34011801e0014005800719961d14001810900222cb4741927b006608d44928cb3192900460078005000e0df400580090242332c00183bd16ea0f54008805f177d00460078745073e0e2473583da801705fc003800b001e000c00881f30002333c076806c8023003c667800706fa000400183d50016032c036400b8e8a1a52003c00302fe333c02f80010d5e05fc0028bf50baa189c5c6839f05ba242c8cf8018800b003c000800b0022005c003800517fa2fcc3a1801b02fd00160008017000e084c005817f000a3a0a003c00f002a002c1be8017060a2cec0088003166e2bf45948033000e240c58f8235003e46740bf4007802a002c1be8afd002e0c1459d80071239005e1d9800300be05fc00a8011001600045c68bbb15ee00ac7414015802a000c02f83b2802b002c00a82f1073e0004357872500060ef4005817f0546007c2998331215a244c13b8714802b003c008800317922eec1d98105171a018c5e28baf057e2d0a008c16d02fe004442d86430002000c005837d0766005c00a801f232e083c00e8033000500760078003077a002c1be82b9030e02da00ac00f0bb60f540684011803a000c00b83bd076614ec00580010c4e00442ed95eb1bf202ac9b6847f00aa481c353806904ee492a008c0010c4e) (ReplayFast.packedGroup 3 0x2c2a004c00f001200146658003000e30bc5ba8bf5076200cc9908b2d0f4204840098105046a04246638497192900260078003000a001c61783b10f0600241d9816b050605bc084800d0066005c08c873f006a4ef42084009801e007c0028ccb000e30bc5ba86c500022cb413c84af177e019c0014007800a0004003800b0e4a00440048b2d25c640c2004c011003e0014005800902420004313800300be2efc031839f00790046002800b00120484001801103e6005459680ab002f0004313800300be014200ac005000e002c004812100021abc392800304f60e848188e830ba2216c019805f020a08d43218549177e))) (q (ReplayFast.packedGroup 2 0x360078003000e0ec41d98013021205fc00485d50002017c036874502e221c45d7400b801e000c00383b10766004c084817f00121754000805f00da00cc03182350082007c3a281712c0e2d0a003c00f02fe00242ea800100060ecc02f806d000e185c5cd8bd51cbe1d1425f88bb1222571c7518c1f00c6) (q (ReplayFast.packedGroup 1 0x1419788cd003e08d40068bea800b003c003800307620ecc00981090002002402f806d094a00e40bf85d5000a002c307800d0082470c39f81111f9d) (ReplayFast.packedGroup 0 0x780010012000c1d9805f00da05fc01986af000e0ec40098109094a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37198 : (runProg 6 (evenMask 217) (s37198,get4 s37198 0) p37198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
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
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3927 := (m.poolC true [37] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5988 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h31 h48 h62 h64 h77 h78 h87 h91 h106 h112 h118 h120
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37198 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3471,Z7124,(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R Z4430 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1653,(R Z5496 u91 91),Z1653,Z1653⟩,⟨Z2444,Z6394,Z2444,Z2444⟩⟩,⟨⟨Z175,Z3651,(R Z7444 u31 31),Z175⟩,⟨(R u117 Z1056 117),Z4674,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1859 68),Z5686,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2710 120),Z6550,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z3854,Z7639,(R u77 (R u65 Z424 65) 77)⟩,⟨(R u121 Z1280 121),Z5102,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2014,Z6004,Z2014,Z2014⟩,⟨(R u121 Z2933 121),(R Z6739 u31 31),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u77 Z645 77),(R Z4204 u87 87),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R (R (R Z1470 u13 13) u31 31) u61 61),(R (R (R Z5297 u48 48) u87 87) u112 112),(R (R (R Z1470 u13 13) u31 31) u61 61),(R (R (R Z1470 u13 13) u31 31) u61 61)⟩,⟨Z2226,Z6174,Z2226,Z2226⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6936,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3527,(R Z7193 u31 31),(R u65 Z27 65)⟩,⟨Z901,Z4482,Z901,Z901⟩,⟨Z1726,Z5539,Z1726,Z1726⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6434,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z253 u14 14),Z3716,Z7475,(R Z253 u14 14)⟩,⟨Z1103,(R (R (R Z4930 u48 48) u87 87) u112 112),Z1103,Z1103⟩,⟨(R u117 Z1909 117),(R (R (R Z5754 u48 48) u106 106) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2745 117),(R Z6585 u31 31),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z505,Z3884,Z7707,Z505⟩,⟨Z1319,Z5147,Z1319,Z1319⟩,⟨(R (R Z2055 u48 48) u56 56),Z6050,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z2949 57),Z6790,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z694 78),Z4262,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u62 Z1509 62),Z5341,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2266,Z6212,Z2266,Z2266⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6978,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3572,(R Z7239 u31 31),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z4560 u106 106),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1773,Z5590,Z1773,Z1773⟩,⟨Z2623,Z6482,Z2623,Z2623⟩⟩,⟨⟨(R Z330 u87 87),Z3741,(R Z7522 u31 31),(R Z330 u87 87)⟩,⟨(R Z1150 u31 31),(R (R Z4995 u48 48) u112 112),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z1951,(R (R Z5801 u48 48) u112 112),Z1951,Z1951⟩,⟨(R u53 Z2819 53),Z6632,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4102,Z7751,(R u4 Z554 4)⟩,⟨Z1349,(R Z5194 u87 87),Z1349,Z1349⟩,⟨(R u121 Z2126 121),Z6081,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3010 57),(R Z6839 u31 31),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u77 Z735 77),(R Z4322 u91 91),(R u77 Z735 77),(R u77 Z735 77)⟩,⟨(R Z1548 u126 126),Z5396,(R Z1548 u126 126),(R Z1548 u126 126)⟩,⟨(R (R Z2320 u13 13) u61 61),Z6310,(R (R Z2320 u13 13) u61 61),(R (R Z2320 u13 13) u61 61)⟩,⟨Z3352,Z7012,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3599,Z7278,(R u68 Z159 68)⟩,⟨(R u68 Z999 68),Z4628,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1818,(R (R Z5635 u48 48) u112 112),Z1818,Z1818⟩,⟨Z2690,Z6518,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z366 68),Z3797,Z7586,(R u68 Z366 68)⟩,⟨Z1222,(R (R Z5063 u87 87) u106 106),Z1222,Z1222⟩,⟨Z1982,Z5954,Z1982,Z1982⟩,⟨(R u120 (R Z2908 u118 118) 120),Z6676,(R u120 (R Z2908 u118 118) 120),(R u120 (R Z2908 u118 118) 120)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4152 u106 106),Z7797,(R u68 Z590 68)⟩,⟨Z1420,(R Z5244 u87 87),Z1420,Z1420⟩,⟨Z2194,Z6126,Z2194,Z2194⟩,⟨Z3072,Z6895,Z3072,Z3072⟩⟩,⟨⟨Z756,Z4374,Z756,Z756⟩,⟨(R u64 Z1621 64),(R Z5446 u91 91),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2412,Z6350,Z2412,Z2412⟩,⟨Z3413,Z7072,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3488,Z7133,(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R (R Z4442 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1657 u128 128),(R Z5511 u106 106),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2448 u112 112),Z6409,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3684,(R Z7453 u31 31),(R u65 Z207 65)⟩,⟨(R u117 Z1069 117),Z4700,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1864 68),(R (R Z5692 u48 48) u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2724 53),Z6557,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z3868,Z7647,(R u77 (R u65 Z431 65) 77)⟩,⟨Z1294,Z5107,Z1294,Z1294⟩,⟨Z2023,Z6012,Z2023,Z2023⟩,⟨(R u121 Z2937 121),Z6751,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 (R u77 Z681 77) 78),(R (R Z4216 u87 87) u106 106),(R u78 (R u77 Z681 77) 78),(R u78 (R u77 Z681 77) 78)⟩,⟨Z1475,(R (R Z5317 u91 91) u106 106),Z1475,Z1475⟩,⟨Z2233,Z6182,Z2233,Z2233⟩,⟨(R u64 (R u62 Z3173 62) 64),Z6942,(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3536,Z7205,(R u65 Z31 65)⟩,⟨Z913,Z4496,Z913,Z913⟩,⟨Z1736,(R (R Z5552 u48 48) u112 112),Z1736,Z1736⟩,⟨Z2572,Z6450,Z2572,Z2572⟩⟩,⟨⟨(R u78 Z269 78),Z3722,Z7483,(R u78 Z269 78)⟩,⟨Z1113,(R (R Z4945 u48 48) u112 112),Z1113,Z1113⟩,⟨(R u117 Z1917 117),(R Z5762 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2750 117),Z6602,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z517,(R Z3915 u91 91),Z7727,Z517⟩,⟨Z1328,(R (R Z5158 u48 48) u112 112),Z1328,Z1328⟩,⟨(R u120 Z2062 120),Z6060,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u62 (R u57 Z2953 57) 62),Z6803,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4286 u48 48) u112 112),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u62 Z1518 62),Z5351,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2278,Z6220,Z2278,Z2278⟩,⟨Z3317,Z6988,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3579,Z7252,(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R (R Z4564 u48 48) u106 106) u112 112),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1789,Z5603,Z1789,Z1789⟩,⟨Z2645,Z6494,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z335 4),Z3778,(R Z7531 u31 31),(R u4 Z335 4)⟩,⟨(R Z1155 u31 31),Z5007,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z1957,(R (R Z5820 u48 48) u112 112),Z1957,Z1957⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6640,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4124 u87 87),Z7763,(R u4 Z561 4)⟩,⟨(R Z1364 u31 31),(R (R Z5214 u87 87) u91 91),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2138,Z6088,Z2138,Z2138⟩,⟨(R u57 Z3014 57),Z6845,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z740,(R (R (R Z4342 u48 48) u91 91) u112 112),Z740,Z740⟩,⟨Z1595,(R (R Z5402 u48 48) u112 112),Z1595,Z1595⟩,⟨(R u77 Z2328 77),Z6320,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3359,Z7023,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3620,Z7287,(R u68 Z163 68)⟩,⟨(R u68 Z1008 68),(R (R Z4652 u48 48) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1828 4),Z5646,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2694,(R Z6533 u31 31),Z2694,Z2694⟩⟩,⟨⟨(R u68 Z373 68),Z3803,Z7594,(R u68 Z373 68)⟩,⟨(R u120 Z1228 120),Z5074,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1990,Z5970,Z1990,Z1990⟩,⟨(R u57 Z2917 57),Z6692,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 (R u77 Z627 77) 78),(R (R Z4164 u48 48) u112 112),Z7812,(R u78 (R u77 Z627 77) 78)⟩,⟨Z1435,(R Z5255 u87 87),Z1435,Z1435⟩,⟨Z2198,Z6132,Z2198,Z2198⟩,⟨Z3088,Z6904,Z3088,Z3088⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z4393 u48 48) u112 112),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u64 Z1625 64),(R Z5453 u91 91),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2416,Z6362,Z2416,Z2416⟩,⟨Z3420,Z7077,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R Z7140 u31 31),(R u1 Z18 1)⟩,⟨Z877,Z4450,Z877,Z877⟩,⟨(R u65 Z1692 65),Z5521,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2452 u112 112),(R Z6416 u31 31),(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u65 Z214 65),Z3691,(R Z7457 u31 31),(R u65 Z214 65)⟩,⟨Z1084,Z4728,Z1084,Z1084⟩,⟨(R u53 Z1881 53),(R (R (R Z5710 u48 48) u106 106) u112 112),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2729 53),Z6564,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3876,Z7682,(R Z462 u14 14)⟩,⟨Z1302,Z5114,Z1302,Z1302⟩,⟨Z2027,Z6020,Z2027,Z2027⟩,⟨(R u121 Z2941 121),Z6760,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 (R u77 Z685 77) 78),(R Z4230 u87 87),(R u78 (R u77 Z685 77) 78),(R u78 (R u77 Z685 77) 78)⟩,⟨(R u77 Z1487 77),Z5327,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2237,Z6193,Z2237,Z2237⟩,⟨(R (R Z3237 u31 31) u61 61),Z6951,(R (R Z3237 u31 31) u61 61),(R (R Z3237 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨Z35,Z3543,Z7222,Z35⟩,⟨Z917,Z4520,Z917,Z917⟩,⟨Z1750,Z5560,Z1750,Z1750⟩,⟨Z2582,Z6462,Z2582,Z2582⟩⟩,⟨⟨Z296,Z3729,Z7494,Z296⟩,⟨(R Z1124 u118 118),Z4971,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1931,(R (R (R Z5773 u48 48) u106 106) u112 112),Z1931,Z1931⟩,⟨(R u53 Z2759 53),Z6610,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4056 u87 87),(R Z7736 u31 31),(R Z540 u91 91)⟩,⟨Z1335,(R (R Z5172 u48 48) u112 112),Z1335,Z1335⟩,⟨(R Z2078 u112 112),(R Z6065 u31 31),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2974 121),Z6824,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z714,Z4294,Z714,Z714⟩,⟨(R u78 Z1529 78),Z5372,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R Z2292 u106 106),Z6294,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3325,Z6997,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3586,(R Z7261 u31 31),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z978 4),(R Z4588 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1802,(R (R (R Z5610 u48 48) u106 106) u112 112),Z1802,Z1802⟩,⟨Z2660,Z6502,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z345 4),Z3784,Z7567,(R u4 Z345 4)⟩,⟨Z1193,(R (R Z5029 u48 48) u112 112),Z1193,Z1193⟩,⟨Z1968,(R (R Z5842 u48 48) u112 112),Z1968,Z1968⟩,⟨(R u117 Z2844 117),Z6654,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4134,(R Z7774 u31 31),(R u68 Z574 68)⟩,⟨Z1395,(R (R (R Z5228 u48 48) u87 87) u112 112),Z1395,Z1395⟩,⟨Z2149,Z6094,Z2149,Z2149⟩,⟨(R u121 Z3028 121),Z6860,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u77 Z744 77),(R Z4348 u91 91),(R u77 Z744 77),(R u77 Z744 77)⟩,⟨(R Z1603 u87 87),(R Z5420 u91 91),(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨Z2348,Z6328,Z2348,Z2348⟩,⟨Z3378,Z7032,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3637,Z7420,(R u68 Z167 68)⟩,⟨(R u68 Z1015 68),(R (R Z4661 u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1836 4),(R Z5664 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2700,Z6540,Z2700,Z2700⟩⟩,⟨⟨Z387,Z3823,(R Z7600 u31 31),Z387⟩,⟨(R u57 Z1242 57),(R Z5078 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2003,Z5986,Z2003,Z2003⟩,⟨(R u57 Z2922 57),Z6717,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 (R u77 Z632 77) 78),Z4186,Z7834,(R u78 (R u77 Z632 77) 78)⟩,⟨(R Z1441 u91 91),(R (R (R (R Z5270 u48 48) u87 87) u106 106) u112 112),(R Z1441 u91 91),(R Z1441 u91 91)⟩,⟨Z2216,Z6142,Z2216,Z2216⟩,⟨Z3098,(R Z6908 u31 31),Z3098,Z3098⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),Z4398,(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1635,(R Z5473 u91 91),Z1635,Z1635⟩,⟨Z2420,Z6372,Z2420,Z2420⟩,⟨Z3427,Z7091,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,Z7167,(R u65 Z23 65)⟩,⟨Z888,Z4470,Z888,Z888⟩,⟨(R u65 Z1703 65),Z5526,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6426,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z244,Z3707,Z7464,Z244⟩,⟨Z1093,Z4908,Z1093,Z1093⟩,⟨(R u117 Z1900 117),(R (R Z5733 u48 48) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6578 u31 31),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u78 Z478 78),Z3880,Z7694,(R u78 Z478 78)⟩,⟨Z1313,Z5122,Z1313,Z1313⟩,⟨(R (R Z2051 u48 48) u56 56),Z6036,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u121 Z2945 121),Z6785,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4252 u87 87),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1502,Z5332,Z1502,Z1502⟩,⟨Z2241,Z6202,Z2241,Z2241⟩,⟨(R Z3259 u128 128),(R Z6962 u31 31),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3550,(R Z7229 u31 31),(R u4 (R u1 Z39 1) 4)⟩,⟨Z935,Z4536,Z935,Z935⟩,⟨(R Z1763 u106 106),(R (R Z5569 u48 48) u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2607 u118 118),Z6474,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨Z304,Z3735,Z7509,Z304⟩,⟨(R Z1128 u118 118),(R Z4981 u106 106),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1939,(R (R Z5789 u48 48) u112 112),Z1939,Z1939⟩,⟨(R u53 Z2763 53),Z6618,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z545 u91 91),Z4080,Z7743,(R Z545 u91 91)⟩,⟨Z1339,Z5182,Z1339,Z1339⟩,⟨(R u57 Z2095 57),Z6074,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2999,Z6831,Z2999,Z2999⟩⟩,⟨⟨(R (R Z731 u13 13) u31 31),(R Z4314 u91 91),(R (R Z731 u13 13) u31 31),(R (R Z731 u13 13) u31 31)⟩,⟨Z1537,(R Z5376 u106 106),Z1537,Z1537⟩,⟨Z2296,Z6302,Z2296,Z2296⟩,⟨Z3337,(R Z7004 u31 31),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3593,Z7267,(R u4 Z154 4)⟩,⟨(R u4 Z986 4),Z4604,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1814,(R (R Z5625 u48 48) u112 112),Z1814,Z1814⟩,⟨Z2668,Z6510,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z352 4),Z3792,Z7578,(R u4 Z352 4)⟩,⟨(R Z1207 u56 56),(R (R Z5041 u48 48) u112 112),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z1975 u118 118),Z5854,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 Z2895 120),Z6664,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u68 Z583 68),Z4142,(R Z7783 u31 31),(R u68 Z583 68)⟩,⟨Z1415,(R Z5238 u87 87),Z1415,Z1415⟩,⟨Z2159,Z6114,Z2159,Z2159⟩,⟨Z3052,Z6884,Z3052,Z3052⟩⟩,⟨⟨Z748,(R Z4366 u91 91),Z748,Z748⟩,⟨Z1617,(R Z5430 u91 91),Z1617,Z1617⟩,⟨(R u62 Z2365 62),Z6336,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3385,Z7047,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3644,Z7431,(R u68 Z171 68)⟩,⟨(R u53 Z1027 53),(R (R Z4669 u48 48) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1851 68),Z5679,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 Z2705 120),Z6545,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u65 Z415 65),Z3837,Z7614,(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),Z5087,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2009,(R Z5996 u31 31),Z2009,Z2009⟩,⟨(R (R u57 Z2929 57) u61 61),Z6727,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u77 Z637 77),(R (R Z4194 u87 87) u91 91),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R Z1445 u91 91),(R Z5291 u87 87),(R Z1445 u91 91),(R Z1445 u91 91)⟩,⟨Z2221,Z6154,Z2221,Z2221⟩,⟨Z3102,Z6932,Z3102,Z3102⟩⟩,⟨⟨(R u78 Z798 78),Z4420,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1643,(R (R (R Z5489 u48 48) u91 91) u112 112),Z1643,Z1643⟩,⟨Z2440,Z6380,Z2440,Z2440⟩,⟨Z3465,Z7114,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3472,(R Z7128 u31 31),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R Z4432 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1654 u128 128),(R Z5498 u91 91),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2445,Z6402,Z2445,Z2445⟩⟩,⟨⟨(R u1 Z176 1),Z3675,Z7448,(R u1 Z176 1)⟩,⟨(R u117 Z1058 117),Z4676,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1860 68),(R (R Z5687 u48 48) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2716,Z6552,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z427 65),Z3858,Z7641,(R u65 Z427 65)⟩,⟨(R Z1282 u91 91),Z5103,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2018,Z6006,Z2018,Z2018⟩,⟨(R u121 Z2934 121),Z6740,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u77 Z651 77),(R Z4208 u87 87),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R (R (R Z1471 u13 13) u31 31) u61 61),(R Z5302 u87 87),(R (R (R Z1471 u13 13) u31 31) u61 61),(R (R (R Z1471 u13 13) u31 31) u61 61)⟩,⟨Z2228,Z6176,Z2228,Z2228⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6937 u31 31),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3530,Z7197,(R u65 Z28 65)⟩,⟨Z903,(R (R Z4486 u48 48) u112 112),Z903,Z903⟩,⟨Z1729,Z5541,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6436,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z254 u14 14),Z3718,Z7476,(R Z254 u14 14)⟩,⟨Z1104,Z4938,Z1104,Z1104⟩,⟨(R u117 Z1911 117),(R Z5755 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2747 117),(R Z6588 u31 31),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z512,Z3885,Z7708,Z512⟩,⟨Z1320,(R Z5148 u106 106),Z1320,Z1320⟩,⟨(R (R Z2056 u48 48) u56 56),Z6052,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u57 Z2950 57),Z6793,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4264,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1511,Z5344,Z1511,Z1511⟩,⟨(R Z2267 u48 48),Z6213,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6979,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3574,Z7244,Z88⟩,⟨(R Z966 u87 87),(R (R (R Z4561 u48 48) u106 106) u112 112),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1782,(R (R Z5591 u48 48) u112 112),Z1782,Z1782⟩,⟨Z2634,Z6484,Z2634,Z2634⟩⟩,⟨⟨(R Z332 u87 87),Z3756,Z7526,(R Z332 u87 87)⟩,⟨(R Z1151 u31 31),Z4996,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z1952,Z5802,Z1952,Z1952⟩,⟨(R u53 Z2820 53),Z6634,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4104,Z7756,(R u4 Z555 4)⟩,⟨Z1355,(R (R (R Z5201 u48 48) u87 87) u112 112),Z1355,Z1355⟩,⟨(R u121 Z2128 121),Z6082,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3011 57),Z6840,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z736,(R Z4326 u91 91),Z736,Z736⟩,⟨Z1582,(R (R Z5397 u48 48) u112 112),Z1582,Z1582⟩,⟨(R (R Z2321 u13 13) u61 61),(R Z6314 u31 31),(R (R Z2321 u13 13) u61 61),(R (R Z2321 u13 13) u61 61)⟩,⟨Z3353,Z7018,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3602,Z7279,(R u68 Z160 68)⟩,⟨(R u68 Z1002 68),Z4632,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1822 4),(R (R Z5637 u48 48) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2691 u56 56),Z6520,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u68 Z367 68),Z3799,(R Z7588 u31 31),(R u68 Z367 68)⟩,⟨(R u120 Z1223 120),(R Z5065 u87 87),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1983,Z5956,Z1983,Z1983⟩,⟨(R (R u120 (R Z2909 u118 118) 120) u128 128),Z6678,(R (R u120 (R Z2909 u118 118) 120) u128 128),(R (R u120 (R Z2909 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4154,Z7799,(R u68 Z592 68)⟩,⟨Z1431,(R Z5250 u87 87),Z1431,Z1431⟩,⟨Z2195,Z6128,Z2195,Z2195⟩,⟨Z3076,Z6897,Z3076,Z3076⟩⟩,⟨⟨Z758,Z4380,Z758,Z758⟩,⟨(R u64 Z1622 64),(R (R (R Z5447 u48 48) u91 91) u112 112),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2413,Z6358,Z2413,Z2413⟩,⟨Z3415,(R Z7073 u31 31),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3489,Z7134,(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R (R Z4444 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1658 u128 128),(R (R Z5514 u48 48) u112 112),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2449 u112 112),Z6410,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u65 Z208 65),Z3686,(R Z7454 u31 31),(R u65 Z208 65)⟩,⟨(R Z1070 u87 87),Z4706,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1871,Z5699,Z1871,Z1871⟩,⟨(R u53 Z2725 53),Z6558,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z440,Z3873,Z7648,Z440⟩,⟨Z1296,(R (R Z5108 u48 48) u112 112),Z1296,Z1296⟩,⟨Z2024,Z6014,Z2024,Z2024⟩,⟨(R u121 Z2938 121),(R Z6755 u31 31),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 (R u77 Z682 77) 78),(R Z4220 u87 87),(R u78 (R u77 Z682 77) 78),(R u78 (R u77 Z682 77) 78)⟩,⟨(R u77 Z1476 77),(R Z5319 u91 91),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2234,Z6184,Z2234,Z2234⟩,⟨(R u64 (R u62 Z3174 62) 64),Z6946,(R u64 (R u62 Z3174 62) 64),(R u64 (R u62 Z3174 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3538,Z7216,(R u65 Z32 65)⟩,⟨Z914,Z4510,Z914,Z914⟩,⟨Z1738,Z5553,Z1738,Z1738⟩,⟨Z2573,Z6453,Z2573,Z2573⟩⟩,⟨⟨(R u78 Z274 78),Z3725,Z7490,(R u78 Z274 78)⟩,⟨Z1114,Z4951,Z1114,Z1114⟩,⟨Z1919,(R (R (R Z5768 u48 48) u106 106) u112 112),Z1919,Z1919⟩,⟨(R u117 Z2751 117),Z6604,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z518,Z3927,(R Z7733 u31 31),Z518⟩,⟨Z1329,Z5162,Z1329,Z1329⟩,⟨(R u120 Z2066 120),Z6061,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2954 57),Z6808,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z705,(R (R Z4288 u48 48) u112 112),Z705,Z705⟩,⟨(R Z1521 u14 14),(R (R Z5356 u48 48) u112 112),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R (R Z2289 u106 106) u112 112),Z6222,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3319,Z6989,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3582,Z7253,(R u4 (R u1 Z92 1) 4)⟩,⟨Z970,(R Z4570 u106 106),Z970,Z970⟩,⟨Z1790,Z5605,Z1790,Z1790⟩,⟨Z2646,Z6496,Z2646,Z2646⟩⟩,⟨⟨(R u4 Z339 4),Z3780,(R Z7535 u31 31),(R u4 Z339 4)⟩,⟨Z1182,(R (R (R Z5014 u48 48) u106 106) u112 112),Z1182,Z1182⟩,⟨Z1961,(R (R Z5822 u48 48) u112 112),Z1961,Z1961⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6642,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u4 Z563 4),Z4126,Z7764,(R u4 Z563 4)⟩,⟨(R Z1366 u31 31),(R (R (R (R Z5215 u48 48) u87 87) u91 91) u112 112),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2141,Z6089,Z2141,Z2141⟩,⟨(R u57 Z3015 57),(R Z6848 u31 31),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z741,(R (R (R Z4343 u48 48) u91 91) u112 112),Z741,Z741⟩,⟨(R (R Z1600 u87 87) u91 91),Z5407,(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨(R u77 Z2334 77),Z6322,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3373,Z7027,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3632,Z7398,(R u68 Z164 68)⟩,⟨(R u68 Z1010 68),(R (R Z4653 u48 48) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1831 4),(R (R Z5656 u48 48) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2697 120),(R Z6536 u31 31),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u68 Z377 68),Z3806,Z7595,(R u68 Z377 68)⟩,⟨(R Z1229 u87 87),Z5075,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z1995,Z5974,Z1995,Z1995⟩,⟨(R u57 Z2918 57),Z6694,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 (R u77 Z628 77) 78),Z4166,Z7819,(R u78 (R u77 Z628 77) 78)⟩,⟨Z1436,(R (R (R Z5261 u48 48) u87 87) u112 112),Z1436,Z1436⟩,⟨Z2207,(R Z6136 u31 31),Z2207,Z2207⟩,⟨Z3092,Z6905,Z3092,Z3092⟩⟩,⟨⟨(R (R Z781 u14 14) u48 48),(R (R Z4394 u48 48) u112 112),(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨(R u64 Z1626 64),(R (R (R Z5457 u48 48) u91 91) u112 112),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2417,Z6364,Z2417,Z2417⟩,⟨Z3422,Z7078,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R Z7141 u31 31),(R u65 Z20 65)⟩,⟨Z882,Z4452,Z882,Z882⟩,⟨(R u65 Z1694 65),(R Z5522 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2453,Z6418,Z2453,Z2453⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3692,(R Z7458 u31 31),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1087,(R Z4904 u87 87),Z1087,Z1087⟩,⟨(R u53 Z1885 53),(R (R Z5718 u48 48) u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2731 53),(R Z6569 u31 31),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3877,Z7683,(R Z466 u14 14)⟩,⟨Z1305,Z5119,Z1305,Z1305⟩,⟨Z2028,Z6022,Z2028,Z2028⟩,⟨(R u121 Z2942 121),Z6761,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 (R u77 Z686 77) 78),(R Z4232 u87 87),(R u78 (R u77 Z686 77) 78),(R u78 (R u77 Z686 77) 78)⟩,⟨Z1495,Z5328,Z1495,Z1495⟩,⟨Z2238,Z6194,Z2238,Z2238⟩,⟨Z3256,Z6952,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3546,Z7223,(R u4 (R u1 Z36 1) 4)⟩,⟨Z922,Z4524,Z922,Z922⟩,⟨(R Z1760 u106 106),Z5563,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2585,Z6466,Z2585,Z2585⟩⟩,⟨⟨Z301,Z3730,Z7502,Z301⟩,⟨(R Z1125 u118 118),(R (R Z4972 u48 48) u112 112),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1933,(R Z5778 u106 106),Z1933,Z1933⟩,⟨(R u53 Z2760 53),Z6612,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z541,Z4058,(R Z7737 u31 31),Z541⟩,⟨Z1336,(R (R Z5173 u48 48) u112 112),Z1336,Z1336⟩,⟨Z2083,(R Z6068 u31 31),Z2083,Z2083⟩,⟨(R u121 Z2976 121),Z6825,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z723,Z4296,Z723,Z723⟩,⟨Z1531,(R Z5373 u106 106),Z1531,Z1531⟩,⟨(R Z2293 u112 112),Z6296,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3327,Z6998,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3587,(R Z7262 u31 31),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z980 4),Z4592,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1803,(R Z5612 u106 106),Z1803,Z1803⟩,⟨Z2661,Z6504,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z346 4),Z3786,Z7568,(R u4 Z346 4)⟩,⟨Z1203,(R (R Z5036 u48 48) u112 112),Z1203,Z1203⟩,⟨(R Z1971 u118 118),(R (R Z5844 u48 48) u112 112),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u117 Z2846 117),Z6656,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4136,(R Z7777 u31 31),(R u68 Z577 68)⟩,⟨Z1398,(R Z5229 u87 87),Z1398,Z1398⟩,⟨Z2151,Z6102,Z2151,Z2151⟩,⟨(R u121 Z3036 121),Z6871,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u77 Z745 77),(R Z4350 u91 91),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R (R Z1604 u87 87) u91 91),(R Z5423 u91 91),(R (R Z1604 u87 87) u91 91),(R (R Z1604 u87 87) u91 91)⟩,⟨Z2353,Z6330,Z2353,Z2353⟩,⟨Z3380,Z7038,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3639,Z7424,(R u68 Z168 68)⟩,⟨(R u68 Z1016 68),(R (R Z4662 u48 48) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1837 4),(R (R (R Z5665 u48 48) u106 106) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2701,Z6541,Z2701,Z2701⟩⟩,⟨⟨(R u1 Z389 1),Z3830,(R Z7601 u31 31),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),Z5079,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2004,Z5988,Z2004,Z2004⟩,⟨(R u57 Z2926 57),Z6718,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 (R u77 Z633 77) 78),Z4188,Z7837,(R u78 (R u77 Z633 77) 78)⟩,⟨(R Z1442 u91 91),(R (R (R Z5278 u48 48) u87 87) u112 112),(R Z1442 u91 91),(R Z1442 u91 91)⟩,⟨Z2217,Z6144,Z2217,Z2217⟩,⟨(R Z3099 u128 128),Z6910,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u78 Z787 78),Z4400,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1637,(R (R (R Z5474 u48 48) u91 91) u112 112),Z1637,Z1637⟩,⟨Z2421,Z6374,Z2421,Z2421⟩,⟨Z3428,(R Z7098 u31 31),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,Z7190,(R u65 Z24 65)⟩,⟨Z895,Z4472,Z895,Z895⟩,⟨Z1706,Z5529,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6428,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z249 u14 14),Z3710,Z7465,(R Z249 u14 14)⟩,⟨Z1098,Z4913,Z1098,Z1098⟩,⟨(R u117 Z1903 117),(R (R Z5735 u48 48) u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2742 117),(R Z6580 u31 31),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3881,(R Z7697 u31 31),(R Z490 u106 106)⟩,⟨Z1315,(R (R Z5131 u48 48) u112 112),Z1315,Z1315⟩,⟨(R Z2052 u48 48),Z6042,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2946,Z6787,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z691 78),(R Z4254 u91 91),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u62 Z1504 62),(R (R Z5333 u48 48) u112 112),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2242,Z6206,Z2242,Z2242⟩,⟨(R Z3260 u128 128),Z6968,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3563,Z7234,(R u68 (R u65 Z62 65) 68)⟩,⟨Z938,Z4552,Z938,Z938⟩,⟨(R Z1764 u106 106),(R (R Z5571 u48 48) u112 112),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2608 u118 118),Z6476,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨Z316,Z3737,Z7512,Z316⟩,⟨Z1135,Z4983,Z1135,Z1135⟩,⟨Z1942,(R (R Z5796 u48 48) u112 112),Z1942,Z1942⟩,⟨Z2806,Z6620,Z2806,Z2806⟩⟩,⟨⟨Z546,Z4092,Z7744,Z546⟩,⟨Z1340,Z5186,Z1340,Z1340⟩,⟨(R u121 Z2121 121),Z6076,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3001 57),Z6833,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u77 Z732 77),(R Z4316 u91 91),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R u78 Z1538 78),(R (R Z5383 u48 48) u112 112),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R Z2316 u61 61),Z6306,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3339,(R Z7005 u31 31),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3594,Z7268,(R u4 Z156 4)⟩,⟨(R u4 Z987 4),Z4620,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1815,Z5627,Z1815,Z1815⟩,⟨Z2669,Z6512,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z353 4),Z3793,(R Z7579 u31 31),(R u4 Z353 4)⟩,⟨(R Z1208 u56 56),(R Z5057 u87 87),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R Z1976 u118 118),Z5856,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u120 Z2904 120),Z6666,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u68 Z586 68),Z4144,(R Z7787 u31 31),(R u68 Z586 68)⟩,⟨Z1417,(R Z5239 u87 87),Z1417,Z1417⟩,⟨Z2161,Z6118,Z2161,Z2161⟩,⟨(R u64 Z3069 64),Z6886,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z749,(R Z4368 u91 91),Z749,Z749⟩,⟨Z1618,(R Z5435 u91 91),Z1618,Z1618⟩,⟨(R u78 Z2383 78),Z6338,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3388,Z7048,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3645,Z7434,(R u68 Z172 68)⟩,⟨(R u53 Z1032 53),(R (R Z4670 u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1853 68),(R (R Z5680 u48 48) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2706,Z6546,Z2706,Z2706⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z3839,Z7627,(R u77 (R u65 Z418 65) 77)⟩,⟨(R u121 Z1270 121),(R Z5088 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2010,Z5998,Z2010,Z2010⟩,⟨(R u121 Z2930 121),Z6731,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u77 Z639 77),(R Z4198 u87 87),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨Z1446,(R (R (R Z5292 u48 48) u87 87) u112 112),Z1446,Z1446⟩,⟨Z2222,Z6158,Z2222,Z2222⟩,⟨(R Z3103 u128 128),Z6933,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z809 u112 112),Z4422,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1644,(R (R (R Z5491 u48 48) u91 91) u112 112),Z1644,Z1644⟩,⟨Z2441,Z6382,Z2441,Z2441⟩,⟨Z3467,(R Z7119 u31 31),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3473,Z7129,(R u1 Z9 1)⟩,⟨(R u65 Z845 65),Z4436,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1655 u128 128),(R Z5500 u91 91),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2446,Z6404,Z2446,Z2446⟩⟩,⟨⟨(R u65 Z202 65),Z3677,Z7449,(R u65 Z202 65)⟩,⟨(R u117 Z1059 117),Z4690,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1862 68),(R (R Z5688 u48 48) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2721 53),Z6553,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3861,(R Z7643 u31 31),(R u65 Z428 65)⟩,⟨Z1288,(R Z5105 u106 106),Z1288,Z1288⟩,⟨Z2020,Z6008,Z2020,Z2020⟩,⟨(R u121 Z2935 121),Z6745,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 (R u77 Z679 77) 78),(R Z4212 u87 87),(R u78 (R u77 Z679 77) 78),(R u78 (R u77 Z679 77) 78)⟩,⟨(R (R Z1472 u13 13) u61 61),(R Z5311 u87 87),(R (R Z1472 u13 13) u61 61),(R (R Z1472 u13 13) u61 61)⟩,⟨Z2230,Z6178,Z2230,Z2230⟩,⟨(R u64 (R u62 Z3171 62) 64),Z6940,(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3531,Z7198,(R u65 Z29 65)⟩,⟨Z908,(R (R Z4488 u48 48) u112 112),Z908,Z908⟩,⟨Z1734,(R (R (R Z5544 u48 48) u106 106) u112 112),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6440,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u78 Z263 78),Z3719,Z7479,(R u78 Z263 78)⟩,⟨Z1105,Z4939,Z1105,Z1105⟩,⟨(R u117 Z1913 117),(R Z5756 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2748 117),(R Z6592 u31 31),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z514,Z3886,Z7719,Z514⟩,⟨Z1322,(R (R (R Z5150 u48 48) u106 106) u112 112),Z1322,Z1322⟩,⟨(R u120 Z2059 120),Z6054,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u62 (R u57 Z2951 57) 62),(R Z6797 u31 31),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u78 Z696 78),Z4270,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u62 Z1513 62),(R (R Z5345 u48 48) u112 112),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R Z2268 u48 48),Z6214,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6982,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3575,Z7245,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z967 u91 91),(R (R (R Z4562 u48 48) u106 106) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1787,Z5597,Z1787,Z1787⟩,⟨Z2635,Z6486,Z2635,Z2635⟩⟩,⟨⟨(R Z333 u87 87),Z3763,Z7527,(R Z333 u87 87)⟩,⟨(R Z1153 u31 31),Z5001,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z1954,(R (R Z5817 u48 48) u112 112),Z1954,Z1954⟩,⟨(R u53 Z2821 53),Z6636,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4118,Z7759,(R u4 Z557 4)⟩,⟨Z1361,(R (R Z5208 u87 87) u91 91),Z1361,Z1361⟩,⟨(R Z2131 u106 106),Z6084,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3012 57),Z6842,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z737,(R Z4328 u91 91),Z737,Z737⟩,⟨Z1583,(R (R Z5398 u48 48) u112 112),Z1583,Z1583⟩,⟨Z2322,(R Z6316 u31 31),Z2322,Z2322⟩,⟨Z3355,Z7019,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3603,Z7280,(R u68 Z161 68)⟩,⟨(R u68 Z1004 68),Z4648,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1825 4),Z5638,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2692 u56 56),Z6524,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u68 Z371 68),Z3800,Z7590,(R u68 Z371 68)⟩,⟨(R u120 Z1224 120),(R (R (R Z5066 u48 48) u87 87) u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1984,Z5958,Z1984,Z1984⟩,⟨(R (R u120 (R Z2911 u118 118) 120) u128 128),Z6682,(R (R u120 (R Z2911 u118 118) 120) u128 128),(R (R u120 (R Z2911 u118 118) 120) u128 128)⟩⟩,⟨⟨Z595,(R (R Z4162 u48 48) u112 112),Z7804,Z595⟩,⟨Z1432,(R (R (R Z5251 u48 48) u87 87) u112 112),Z1432,Z1432⟩,⟨Z2196,Z6129,Z2196,Z2196⟩,⟨Z3086,Z6898,Z3086,Z3086⟩⟩,⟨⟨Z766,(R Z4382 u106 106),Z766,Z766⟩,⟨Z1623,(R Z5449 u91 91),Z1623,Z1623⟩,⟨Z2414,Z6360,Z2414,Z2414⟩,⟨Z3417,Z7074,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3493,(R Z7137 u31 31),(R u1 Z16 1)⟩,⟨Z859,Z4446,Z859,Z859⟩,⟨(R u1 Z1663 1),Z5515,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2450 u112 112),Z6412,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3689,(R Z7455 u31 31),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1076,Z4708,Z1076,Z1076⟩,⟨(R u53 Z1874 53),Z5701,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2726 53),Z6561,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z456,Z3874,Z7649,Z456⟩,⟨Z1299,Z5109,Z1299,Z1299⟩,⟨Z2025,Z6016,Z2025,Z2025⟩,⟨(R u121 Z2939 121),Z6758,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 (R u77 Z683 77) 78),(R (R (R Z4226 u48 48) u87 87) u112 112),(R u78 (R u77 Z683 77) 78),(R u78 (R u77 Z683 77) 78)⟩,⟨(R u77 Z1481 77),(R (R (R Z5320 u48 48) u91 91) u112 112),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2235,Z6186,Z2235,Z2235⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6948,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3539,Z7217,(R u65 Z33 65)⟩,⟨Z915,Z4512,Z915,Z915⟩,⟨Z1739,Z5556,Z1739,Z1739⟩,⟨Z2576,Z6454,Z2576,Z2576⟩⟩,⟨⟨Z277,Z3726,Z7491,Z277⟩,⟨Z1116,(R (R (R Z4959 u48 48) u91 91) u112 112),Z1116,Z1116⟩,⟨Z1924,(R (R (R Z5769 u48 48) u106 106) u112 112),Z1924,Z1924⟩,⟨(R (R u117 Z2752 117) u118 118),Z6606,(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩⟩,⟨⟨Z523,Z4050,(R Z7734 u31 31),Z523⟩,⟨Z1330,(R (R Z5165 u48 48) u112 112),Z1330,Z1330⟩,⟨(R u120 Z2068 120),Z6062,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2955 57),(R Z6809 u31 31),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z710,Z4290,Z710,Z710⟩,⟨Z1527,Z5362,Z1527,Z1527⟩,⟨(R (R Z2290 u106 106) u112 112),Z6224,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3321,(R Z6992 u31 31),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3583,Z7254,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z973 4),(R Z4572 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1791,(R Z5608 u106 106),Z1791,Z1791⟩,⟨Z2648,(R Z6497 u31 31),Z2648,Z2648⟩⟩,⟨⟨(R u4 Z340 4),Z3782,Z7542,(R u4 Z340 4)⟩,⟨Z1184,(R Z5015 u106 106),Z1184,Z1184⟩,⟨Z1963,(R (R Z5838 u48 48) u112 112),Z1963,Z1963⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6644,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u4 Z564 4),Z4128,(R Z7771 u31 31),(R u4 Z564 4)⟩,⟨(R Z1367 u31 31),(R (R Z5225 u87 87) u106 106),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2143,Z6090,Z2143,Z2143⟩,⟨(R u121 Z3026 121),(R Z6851 u31 31),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u77 Z742 77),(R (R (R Z4344 u48 48) u91 91) u112 112),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R (R Z1601 u87 87) u91 91),Z5411,(R (R Z1601 u87 87) u91 91),(R (R Z1601 u87 87) u91 91)⟩,⟨(R u77 Z2336 77),Z6324,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3375,Z7028,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3633,Z7407,(R u68 Z165 68)⟩,⟨(R u68 Z1012 68),(R (R Z4654 u48 48) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1833 4),Z5662,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2698 120),Z6537,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u68 Z378 68),Z3808,(R Z7597 u31 31),(R u68 Z378 68)⟩,⟨Z1235,Z5076,Z1235,Z1235⟩,⟨Z2001,Z5978,Z2001,Z2001⟩,⟨(R u57 Z2920 57),Z6702,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 (R u77 Z629 77) 78),Z4170,Z7824,(R u78 (R u77 Z629 77) 78)⟩,⟨Z1438,(R Z5267 u87 87),Z1438,Z1438⟩,⟨Z2210,Z6138,Z2210,Z2210⟩,⟨Z3093,Z6906,Z3093,Z3093⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R (R Z4395 u48 48) u112 112),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1633,(R (R (R (R Z5466 u48 48) u91 91) u106 106) u112 112),Z1633,Z1633⟩,⟨Z2418,(R Z6368 u31 31),Z2418,Z2418⟩,⟨Z3424,Z7079,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R Z7142 u31 31),(R u65 Z21 65)⟩,⟨Z885,Z4466,Z885,Z885⟩,⟨(R u65 Z1698 65),Z5524,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,Z6422,Z2507,Z2507⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3694,Z7462,(R u77 (R u65 Z219 65) 77)⟩,⟨Z1088,Z4905,Z1088,Z1088⟩,⟨(R u53 Z1888 53),(R (R Z5725 u48 48) u112 112),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2732 53),(R Z6570 u31 31),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z467 78),Z3878,(R Z7688 u31 31),(R u78 Z467 78)⟩,⟨Z1310,(R (R Z5120 u48 48) u112 112),Z1310,Z1310⟩,⟨Z2029,Z6030,Z2029,Z2029⟩,⟨(R u121 Z2943 121),Z6779,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 (R u77 Z687 77) 78),(R Z4244 u87 87),(R u78 (R u77 Z687 77) 78),(R u78 (R u77 Z687 77) 78)⟩,⟨Z1500,Z5329,Z1500,Z1500⟩,⟨Z2239,Z6196,Z2239,Z2239⟩,⟨Z3257,Z6960,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3547,Z7224,(R u4 (R u1 Z37 1) 4)⟩,⟨Z924,(R (R Z4528 u48 48) u112 112),Z924,Z924⟩,⟨Z1761,(R (R Z5566 u48 48) u112 112),Z1761,Z1761⟩,⟨Z2601,Z6468,Z2601,Z2601⟩⟩,⟨⟨Z302,Z3732,(R Z7503 u31 31),Z302⟩,⟨(R Z1126 u118 118),Z4973,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1935,(R Z5782 u106 106),Z1935,Z1935⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6614,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4062 u91 91),(R Z7738 u31 31),(R Z543 u91 91)⟩,⟨Z1337,(R (R Z5175 u48 48) u112 112),Z1337,Z1337⟩,⟨(R u57 Z2086 57),Z6070,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2981 121),Z6826,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z728 u13 13) u31 31),Z4310,(R (R Z728 u13 13) u31 31),(R (R Z728 u13 13) u31 31)⟩,⟨(R u78 Z1532 78),(R Z5374 u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2294 u106 106) u112 112),Z6298,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3331,(R Z7002 u31 31),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3589,(R Z7263 u31 31),(R u4 Z152 4)⟩,⟨(R u4 Z982 4),(R (R Z4596 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1808,Z5617,Z1808,Z1808⟩,⟨Z2665,Z6506,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z347 4),Z3787,(R Z7569 u31 31),(R u4 Z347 4)⟩,⟨(R Z1205 u56 56),(R (R Z5037 u48 48) u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z1973 u118 118),(R (R Z5846 u48 48) u112 112),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u120 Z2891 120),Z6658,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u68 Z580 68),Z4138,(R Z7778 u31 31),(R u68 Z580 68)⟩,⟨Z1400,(R Z5232 u87 87),Z1400,Z1400⟩,⟨Z2154,Z6110,Z2154,Z2154⟩,⟨(R u121 Z3037 121),Z6878,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u77 Z746 77),(R Z4352 u91 91),(R u77 Z746 77),(R u77 Z746 77)⟩,⟨(R (R Z1605 u87 87) u91 91),(R (R (R Z5424 u48 48) u91 91) u112 112),(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨(R u62 Z2354 62),Z6332,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3382,Z7042,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3641,(R Z7425 u31 31),(R u68 Z169 68)⟩,⟨Z1018,(R (R Z4663 u48 48) u112 112),Z1018,Z1018⟩,⟨(R u4 Z1838 4),(R Z5671 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2703 120),Z6542,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u1 Z395 1),Z3833,(R Z7603 u31 31),(R u1 Z395 1)⟩,⟨(R u57 Z1250 57),Z5080,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2005,Z5989,Z2005,Z2005⟩,⟨(R u57 Z2927 57),Z6719,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 (R u77 Z634 77) 78),(R Z4190 u87 87),Z7843,(R u78 (R u77 Z634 77) 78)⟩,⟨(R Z1443 u91 91),(R (R (R Z5285 u48 48) u87 87) u112 112),(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨Z2219,Z6148,Z2219,Z2219⟩,⟨(R Z3100 u128 128),Z6913,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z790,Z4404,Z790,Z790⟩,⟨Z1638,(R (R (R Z5481 u48 48) u91 91) u112 112),Z1638,Z1638⟩,⟨Z2438,Z6376,Z2438,Z2438⟩,⟨Z3430,Z7103,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3522,Z7191,(R u65 Z25 65)⟩,⟨Z897,(R Z4474 u106 106),Z897,Z897⟩,⟨Z1712,Z5531,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6430,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z250 u14 14),Z3712,Z7469,(R Z250 u14 14)⟩,⟨Z1100,(R (R Z4914 u48 48) u112 112),Z1100,Z1100⟩,⟨(R u117 Z1905 117),(R (R Z5737 u48 48) u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2743 117),(R Z6581 u31 31),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z493,Z3882,(R Z7701 u31 31),Z493⟩,⟨Z1316,Z5137,Z1316,Z1316⟩,⟨(R Z2053 u56 56),Z6044,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z2947 57) 62),Z6788,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u78 Z692 78),Z4258,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1505,Z5337,Z1505,Z1505⟩,⟨Z2245,Z6208,Z2245,Z2245⟩,⟨(R Z3261 u128 128),Z6972,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3566,Z7235,(R u68 (R u65 Z63 65) 68)⟩,⟨Z940,(R Z4556 u106 106),Z940,Z940⟩,⟨Z1765,Z5576,Z1765,Z1765⟩,⟨(R Z2609 u118 118),Z6478,(R Z2609 u118 118),(R Z2609 u118 118)⟩⟩,⟨⟨(R Z328 u87 87),Z3738,(R Z7513 u31 31),(R Z328 u87 87)⟩,⟨Z1141,(R (R Z4984 u48 48) u112 112),Z1141,Z1141⟩,⟨Z1945,(R (R Z5797 u48 48) u112 112),Z1945,Z1945⟩,⟨(R u53 Z2817 53),Z6622,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4096 u48 48) u112 112),Z7745,(R u4 Z548 4)⟩,⟨Z1343,Z5191,Z1343,Z1343⟩,⟨(R u121 Z2123 121),Z6078,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3002 57),Z6835,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u77 Z733 77),(R Z4318 u91 91),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R u78 Z1540 78),Z5387,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R (R Z2318 u13 13) u61 61),Z6308,(R (R Z2318 u13 13) u61 61),(R (R Z2318 u13 13) u61 61)⟩,⟨Z3341,(R Z7006 u31 31),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3595,Z7274,(R u4 Z157 4)⟩,⟨(R u4 Z989 4),(R (R Z4622 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1816,(R (R Z5632 u48 48) u112 112),Z1816,Z1816⟩,⟨Z2680,Z6513,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z361 68),Z3794,Z7580,(R u68 Z361 68)⟩,⟨Z1219,(R Z5059 u87 87),Z1219,Z1219⟩,⟨Z1977,Z5867,Z1977,Z1977⟩,⟨(R (R u120 (R Z2906 u118 118) 120) u128 128),Z6673,(R (R u120 (R Z2906 u118 118) 120) u128 128),(R (R u120 (R Z2906 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4146,(R Z7788 u31 31),(R u68 Z587 68)⟩,⟨Z1418,(R (R (R Z5240 u48 48) u87 87) u112 112),Z1418,Z1418⟩,⟨Z2189,Z6122,Z2189,Z2189⟩,⟨(R u64 Z3070 64),Z6887,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z750,Z4370,Z750,Z750⟩,⟨(R u64 Z1619 64),(R (R (R Z5436 u48 48) u91 91) u112 112),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),Z6340,(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,⟨Z3390,Z7050,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3647,Z7440,(R u68 Z173 68)⟩,⟨(R u53 Z1038 53),(R (R Z4671 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1854 68),Z5681,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2707,Z6548,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z421 65),Z3840,Z7628,(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R (R (R Z5095 u48 48) u91 91) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2011,Z6000,Z2011,Z2011⟩,⟨(R u121 Z2931 121),Z6734,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u77 Z641 77),(R Z4200 u87 87),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1447,(R (R (R Z5293 u48 48) u87 87) u112 112),Z1447,Z1447⟩,⟨Z2224,Z6160,Z2224,Z2224⟩,⟨(R Z3104 u128 128),Z6934,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z811,Z4424,Z811,Z811⟩,⟨Z1646,(R (R (R Z5493 u48 48) u91 91) u112 112),Z1646,Z1646⟩,⟨Z2442,Z6386,Z2442,Z2442⟩,⟨Z3469,Z7120,Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3475,Z7132,(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z4440,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1656 u128 128),(R Z5507 u91 91),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2447,Z6406,Z2447,Z2447⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3680,Z7450,(R u77 (R u65 Z206 65) 77)⟩,⟨(R u117 Z1067 117),Z4692,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1863 68),(R (R Z5690 u48 48) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2722 53),Z6554,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z3866,Z7646,(R u77 (R u65 Z430 65) 77)⟩,⟨Z1293,Z5106,Z1293,Z1293⟩,⟨Z2021,Z6010,Z2021,Z2021⟩,⟨(R u121 Z2936 121),Z6749,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 (R u77 Z680 77) 78),(R (R Z4214 u87 87) u106 106),(R u78 (R u77 Z680 77) 78),(R u78 (R u77 Z680 77) 78)⟩,⟨(R (R (R Z1473 u13 13) u31 31) u61 61),(R Z5313 u91 91),(R (R (R Z1473 u13 13) u31 31) u61 61),(R (R (R Z1473 u13 13) u31 31) u61 61)⟩,⟨Z2232,Z6180,Z2232,Z2232⟩,⟨(R u64 (R u62 Z3172 62) 64),Z6941,(R u64 (R u62 Z3172 62) 64),(R u64 (R u62 Z3172 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3534,Z7202,(R u65 Z30 65)⟩,⟨Z911,Z4494,Z911,Z911⟩,⟨Z1735,(R Z5545 u106 106),Z1735,Z1735⟩,⟨Z2560,Z6442,Z2560,Z2560⟩⟩,⟨⟨(R u78 Z268 78),Z3721,Z7480,(R u78 Z268 78)⟩,⟨Z1108,Z4944,Z1108,Z1108⟩,⟨(R u117 Z1914 117),(R (R (R Z5761 u48 48) u106 106) u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2749 117),(R Z6594 u31 31),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z515,Z3891,Z7723,Z515⟩,⟨Z1325,(R Z5154 u106 106),Z1325,Z1325⟩,⟨Z2060,Z6058,Z2060,Z2060⟩,⟨(R u62 (R u57 Z2952 57) 62),Z6801,(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u78 Z698 78),Z4280,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u62 Z1515 62),Z5346,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2276,Z6218,Z2276,Z2276⟩,⟨(R u64 (R (R Z3289 u48 48) u56 56) 64),Z6987,(R u64 (R (R Z3289 u48 48) u56 56) 64),(R u64 (R (R Z3289 u48 48) u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3577,(R Z7248 u31 31),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z968 u87 87) u91 91),(R (R (R Z4563 u48 48) u106 106) u112 112),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1788,(R (R Z5601 u48 48) u112 112),Z1788,Z1788⟩,⟨Z2639,Z6493,Z2639,Z2639⟩⟩,⟨⟨Z334,Z3775,Z7528,Z334⟩,⟨(R Z1154 u31 31),(R (R Z5005 u48 48) u112 112),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z1955,(R (R Z5818 u48 48) u112 112),Z1955,Z1955⟩,⟨(R u53 Z2822 53),Z6638,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4122 u87 87),Z7760,(R u4 Z560 4)⟩,⟨(R Z1363 u31 31),(R (R Z5210 u87 87) u91 91),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2137,Z6086,Z2137,Z2137⟩,⟨(R u57 Z3013 57),Z6843,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z738,(R Z4336 u91 91),Z738,Z738⟩,⟨Z1589,(R (R Z5400 u48 48) u112 112),Z1589,Z1589⟩,⟨(R u77 Z2325 77),Z6318,(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨Z3357,Z7022,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3613,Z7283,(R u68 Z162 68)⟩,⟨(R u68 Z1006 68),(R (R Z4650 u48 48) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1827 4),Z5642,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2693 120),Z6526,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u68 Z372 68),Z3801,Z7593,(R u68 Z372 68)⟩,⟨(R u120 Z1226 120),(R Z5073 u91 91),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1986,Z5962,Z1986,Z1986⟩,⟨(R u57 Z2916 57),Z6690,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 (R u77 Z626 77) 78),(R (R Z4163 u48 48) u112 112),Z7805,(R u78 (R u77 Z626 77) 78)⟩,⟨Z1433,(R Z5252 u87 87),Z1433,Z1433⟩,⟨Z2197,Z6130,Z2197,Z2197⟩,⟨Z3087,Z6903,Z3087,Z3087⟩⟩,⟨⟨(R Z779 u14 14),Z4388,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u64 Z1624 64),(R Z5451 u91 91),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2415,Z6361,Z2415,Z2415⟩,⟨Z3418,Z7076,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3495,(R Z7138 u31 31),(R u1 Z17 1)⟩,⟨Z864,Z4448,Z864,Z864⟩,⟨(R u65 Z1689 65),Z5520,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2451 u112 112),(R Z6414 u31 31),(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u65 Z213 65),Z3690,(R Z7456 u31 31),(R u65 Z213 65)⟩,⟨Z1082,Z4726,Z1082,Z1082⟩,⟨(R u53 Z1879 53),Z5706,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2728 53),Z6562,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3875,(R Z7656 u31 31),(R Z461 u14 14)⟩,⟨Z1300,Z5112,Z1300,Z1300⟩,⟨Z2026,Z6018,Z2026,Z2026⟩,⟨(R u121 Z2940 121),Z6759,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 (R u77 Z684 77) 78),(R (R (R Z4228 u48 48) u87 87) u112 112),(R u78 (R u77 Z684 77) 78),(R u78 (R u77 Z684 77) 78)⟩,⟨(R u77 Z1485 77),(R Z5326 u91 91),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2236,Z6188,Z2236,Z2236⟩,⟨Z3211,Z6949,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3540,(R Z7218 u31 31),(R u65 Z34 65)⟩,⟨Z916,(R Z4516 u106 106),Z916,Z916⟩,⟨Z1744,(R (R Z5559 u48 48) u112 112),Z1744,Z1744⟩,⟨Z2581,(R Z6460 u31 31),Z2581,Z2581⟩⟩,⟨⟨Z289,Z3727,(R Z7492 u31 31),Z289⟩,⟨Z1119,(R Z4960 u91 91),Z1119,Z1119⟩,⟨Z1929,(R (R (R Z5771 u48 48) u106 106) u112 112),Z1929,Z1929⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6608,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨Z526,(R Z4054 u87 87),(R Z7735 u31 31),Z526⟩,⟨Z1334,Z5171,Z1334,Z1334⟩,⟨(R u120 Z2072 120),Z6064,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2956 57),Z6819,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z712,Z4292,Z712,Z712⟩,⟨Z1528,(R (R Z5366 u48 48) u112 112),Z1528,Z1528⟩,⟨(R (R Z2291 u106 106) u112 112),Z6226,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3323,Z6996,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3585,(R Z7260 u31 31),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z976 4),(R Z4586 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1799,(R Z5609 u106 106),Z1799,Z1799⟩,⟨Z2649,(R Z6500 u31 31),Z2649,Z2649⟩⟩,⟨⟨(R u4 Z341 4),Z3783,Z7561,(R u4 Z341 4)⟩,⟨Z1185,(R (R Z5022 u48 48) u112 112),Z1185,Z1185⟩,⟨Z1965,(R (R Z5840 u48 48) u112 112),Z1965,Z1965⟩,⟨(R u117 Z2843 117),Z6646,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4130 u91 91),(R Z7772 u31 31),(R u4 Z566 4)⟩,⟨Z1394,(R Z5227 u87 87),Z1394,Z1394⟩,⟨Z2147,Z6092,Z2147,Z2147⟩,⟨(R u121 Z3027 121),(R Z6852 u31 31),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u77 Z743 77),(R Z4346 u91 91),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R Z1602 u91 91),(R Z5419 u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2342,Z6326,Z2342,Z2342⟩,⟨Z3376,Z7031,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3635,Z7412,(R u68 Z166 68)⟩,⟨(R u68 Z1013 68),(R (R Z4656 u48 48) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),(R Z5663 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2699 120),Z6538,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u68 Z379 68),Z3809,(R Z7598 u31 31),(R u68 Z379 68)⟩,⟨(R u57 Z1239 57),Z5077,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2002,Z5982,Z2002,Z2002⟩,⟨(R u57 Z2921 57),Z6716,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 (R u77 Z631 77) 78),Z4172,Z7827,(R u78 (R u77 Z631 77) 78)⟩,⟨Z1439,(R (R Z5269 u87 87) u106 106),Z1439,Z1439⟩,⟨Z2212,Z6140,Z2212,Z2212⟩,⟨Z3094,Z6907,Z3094,Z3094⟩⟩,⟨⟨(R Z783 u48 48),(R (R Z4396 u48 48) u112 112),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1634,(R (R Z5468 u91 91) u106 106),Z1634,Z1634⟩,⟨Z2419,Z6370,Z2419,Z2419⟩,⟨Z3425,(R Z7086 u31 31),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3503,(R Z7143 u31 31),(R u65 Z22 65)⟩,⟨Z887,Z4468,Z887,Z887⟩,⟨(R u65 Z1700 65),(R (R Z5525 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6424,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z228,Z3696,Z7463,Z228⟩,⟨Z1090,Z4907,Z1090,Z1090⟩,⟨(R u53 Z1891 53),(R (R Z5732 u48 48) u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2735 53),(R Z6572 u31 31),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3879,Z7693,(R u78 Z472 78)⟩,⟨Z1311,Z5121,Z1311,Z1311⟩,⟨Z2030,Z6034,Z2030,Z2030⟩,⟨(R u121 Z2944 121),Z6781,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 (R u77 Z688 77) 78),(R Z4250 u87 87),(R u78 (R u77 Z688 77) 78),(R u78 (R u77 Z688 77) 78)⟩,⟨Z1501,(R Z5330 u106 106),Z1501,Z1501⟩,⟨Z2240,(R Z6200 u31 31),Z2240,Z2240⟩,⟨(R Z3258 u128 128),Z6961,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3548,Z7228,(R u4 (R u1 Z38 1) 4)⟩,⟨Z926,Z4530,Z926,Z926⟩,⟨(R Z1762 u106 106),(R (R Z5567 u48 48) u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2602,Z6470,Z2602,Z2602⟩⟩,⟨⟨Z303,Z3733,Z7507,Z303⟩,⟨(R Z1127 u118 118),Z4979,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1937,(R Z5787 u106 106),Z1937,Z1937⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6616,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4064 u91 91),(R Z7739 u31 31),(R Z544 u91 91)⟩,⟨Z1338,(R (R Z5177 u48 48) u112 112),Z1338,Z1338⟩,⟨(R u57 Z2089 57),Z6072,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2998 u106 106) u126 126),Z6829,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R (R Z729 u13 13) u31 31),Z4312,(R (R Z729 u13 13) u31 31),(R (R Z729 u13 13) u31 31)⟩,⟨(R u78 Z1534 78),(R (R (R Z5375 u48 48) u106 106) u112 112),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2295,Z6300,Z2295,Z2295⟩,⟨Z3335,(R Z7003 u31 31),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3591,Z7266,(R u4 Z153 4)⟩,⟨(R u4 Z984 4),Z4600,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1813,(R (R Z5618 u48 48) u112 112),Z1813,Z1813⟩,⟨Z2666,Z6508,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z351 4),Z3789,Z7576,(R u4 Z351 4)⟩,⟨(R Z1206 u56 56),(R (R Z5039 u48 48) u112 112),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z1974 u118 118),(R (R Z5851 u48 48) u112 112),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u120 Z2892 120),Z6660,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u68 Z581 68),Z4140,(R Z7782 u31 31),(R u68 Z581 68)⟩,⟨Z1409,(R Z5236 u87 87),Z1409,Z1409⟩,⟨Z2157,Z6112,Z2157,Z2157⟩,⟨(R u121 Z3039 121),Z6879,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u77 Z747 77),(R Z4360 u91 91),(R u77 Z747 77),(R u77 Z747 77)⟩,⟨Z1606,(R Z5425 u91 91),Z1606,Z1606⟩,⟨(R u62 Z2356 62),Z6334,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3384,(R Z7044 u31 31),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3642,Z7430,(R u68 Z170 68)⟩,⟨Z1023,(R (R Z4664 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u68 Z1848 68),(R (R Z5673 u48 48) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2704 120),Z6544,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u1 Z396 1),Z3835,Z7608,(R u1 Z396 1)⟩,⟨(R u57 Z1251 57),(R (R Z5081 u48 48) u112 112),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2008,Z5990,Z2008,Z2008⟩,⟨(R u57 Z2928 57),Z6725,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 (R u77 Z635 77) 78),(R Z4192 u87 87),Z7849,(R u78 (R u77 Z635 77) 78)⟩,⟨(R Z1444 u91 91),(R Z5286 u87 87),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2220,Z6150,Z2220,Z2220⟩,⟨(R Z3101 u128 128),Z6914,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u78 Z796 78),Z4418,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1640,(R (R (R Z5488 u48 48) u91 91) u112 112),Z1640,Z1640⟩,⟨Z2439,Z6378,Z2439,Z2439⟩,⟨Z3462,Z7108,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3524,Z7192,(R u65 Z26 65)⟩,⟨Z899,(R Z4476 u106 106),Z899,Z899⟩,⟨Z1723,(R (R Z5535 u48 48) u112 112),Z1723,Z1723⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6432,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z251,Z3713,Z7474,Z251⟩,⟨Z1101,(R Z4929 u87 87),Z1101,Z1101⟩,⟨(R u117 Z1907 117),Z5738,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2744 117),(R Z6584 u31 31),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z500,Z3883,Z7706,Z500⟩,⟨Z1317,(R (R Z5141 u48 48) u112 112),Z1317,Z1317⟩,⟨(R (R Z2054 u48 48) u56 56),Z6046,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u57 Z2948 57),Z6789,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4260,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u62 Z1507 62),Z5339,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2264 u48 48),Z6210,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3263,(R Z6973 u31 31),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3568,Z7238,(R u68 (R u65 Z64 65) 68)⟩,⟨Z941,(R Z4558 u106 106),Z941,Z941⟩,⟨Z1770,(R Z5588 u106 106),Z1770,Z1770⟩,⟨(R Z2611 u118 118),Z6480,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z329,Z3739,Z7518,Z329⟩,⟨Z1148,Z4991,Z1148,Z1148⟩,⟨Z1949,(R (R Z5799 u48 48) u112 112),Z1949,Z1949⟩,⟨(R u53 Z2818 53),Z6630,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4100,Z7750,(R u4 Z551 4)⟩,⟨Z1344,(R (R Z5193 u87 87) u91 91),Z1344,Z1344⟩,⟨(R u121 Z2125 121),Z6080,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3003 57),Z6836,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u77 Z734 77),(R Z4320 u91 91),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨(R u78 Z1543 78),(R (R Z5390 u48 48) u112 112),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R Z2319 u13 13) u61 61),Z6309,(R (R Z2319 u13 13) u61 61),(R (R Z2319 u13 13) u61 61)⟩,⟨Z3351,Z7011,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3596,Z7275,(R u4 Z158 4)⟩,⟨(R u4 Z990 4),(R (R Z4624 u48 48) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1817,(R (R Z5633 u48 48) u112 112),Z1817,Z1817⟩,⟨(R Z2689 u56 56),Z6514,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u68 Z365 68),Z3795,Z7584,(R u68 Z365 68)⟩,⟨(R u120 Z1221 120),(R Z5061 u87 87),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1978,Z5914,Z1978,Z1978⟩,⟨(R (R u120 (R Z2907 u118 118) 120) u128 128),Z6674,(R (R u120 (R Z2907 u118 118) 120) u128 128),(R (R u120 (R Z2907 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4150 u106 106),(R Z7791 u31 31),(R u68 Z589 68)⟩,⟨Z1419,(R Z5242 u87 87),Z1419,Z1419⟩,⟨Z2190,Z6124,Z2190,Z2190⟩,⟨(R u64 Z3071 64),(R Z6892 u31 31),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z751,Z4372,Z751,Z751⟩,⟨Z1620,(R Z5442 u91 91),Z1620,Z1620⟩,⟨Z2401,Z6342,Z2401,Z2401⟩,⟨Z3412,Z7071,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3649,Z7441,(R u68 Z174 68)⟩,⟨Z1044,(R (R Z4672 u48 48) u112 112),Z1044,Z1044⟩,⟨(R u68 Z1857 68),Z5682,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2709 120),Z6549,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u65 Z422 65),Z3841,Z7633,(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R Z5099 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2012,Z6002,Z2012,Z2012⟩,⟨(R u121 Z2932 121),Z6735,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u77 Z644 77),(R Z4202 u87 87),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R (R Z5295 u48 48) u87 87) u112 112),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2225,Z6162,Z2225,Z2225⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6935,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4428,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1649,(R Z5494 u91 91),Z1649,Z1649⟩,⟨Z2443,Z6392,Z2443,Z2443⟩,⟨Z3470,Z7123,Z3470,Z3470⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37198 ok37198)
