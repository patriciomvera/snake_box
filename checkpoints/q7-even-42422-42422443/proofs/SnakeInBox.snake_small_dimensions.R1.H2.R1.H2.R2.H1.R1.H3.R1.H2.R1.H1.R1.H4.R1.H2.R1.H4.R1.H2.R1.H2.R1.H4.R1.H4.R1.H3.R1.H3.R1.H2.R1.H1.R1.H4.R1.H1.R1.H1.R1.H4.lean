import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s40405 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3162407) (lf 1153029268558086192) (lf 90119)) (node (lf 55528894308389) (lf 95668115193886) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823216705583) (lf 9372081008709192351820) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731273498697) (lf 7674566187574735667212) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11476770955) (lf 3424597) (lf 8560262136579375169606) (lf 11476770955)) (node (lf 12550758539) (lf 98967723868206) (lf 12550758539) (lf 12550758539)) (node (lf 7047094345) (lf 1022405085873045518) (lf 7047094345) (lf 7047094345)) (node (lf 16980484301) (lf 1153022669206519822) (lf 16980484301) (lf 16980484301))) (node (node (lf 1269907) (lf 3391869) (lf 1269907) (lf 1269907)) (node (lf 8781505959783715651726) (lf 1035926877187457076) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132505178579145) (lf 140752723378208) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007251) (lf 1153009475872096282) (lf 2007251) (lf 2007251))) (node (node (lf 1319067) (lf 1089614) (lf 1319067) (lf 1319067)) (node (lf 9002857885867424645268) (lf 13690847308) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698569931) (lf 1022431477239513148) (lf 14698569931) (lf 14698569931)) (node (lf 1720444884832075838) (lf 1153012775078117412) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1597579) (lf 3309873) (lf 999903583229427768) (lf 1597579)) (node (lf 1368103) (lf 918821190637289502) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 1144039658134208590) (lf 1597507) (lf 1597507)) (node (lf 16175145161) (lf 7010609501709550452748) (lf 16175145161) (lf 16175145161))) (node (node (lf 11611021453) (lf 3473755) (lf 11611021453) (lf 11611021453)) (node (lf 97318390292621) (lf 131953073193006) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107537483) (lf 1022401787740766228) (lf 6107537483) (lf 6107537483)) (node (lf 16175194287) (lf 1153040261392826382) (lf 16175194287) (lf 16175194287))) (node (node (lf 1761433) (lf 10604290078) (lf 1761433) (lf 1761433)) (node (lf 132503030849705) (lf 1035926877187604532) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698569875) (lf 140752723410980) (lf 14698569875) (lf 14698569875)) (node (lf 2072821) (lf 999907979262738458) (lf 2072821) (lf 2072821))) (node (node (lf 1548429) (lf 15435874309) (lf 1548429) (lf 1548429)) (node (lf 1405154423310975000) (lf 16107044942) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1144036915530088606) (lf 1044959920871243838) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3195139) (lf 999903581887250468) (lf 3195139) (lf 3195139)))) (node (node (node (lf 139271) (lf 3522875) (lf 1153035866433257532) (lf 139271)) (node (lf 7046766631) (lf 98967589650476) (lf 7046766631) (lf 7046766631)) (node (lf 97926681079912863791333380) (lf 1080989262411497568) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941731) (lf 999880490666328078) (lf 1941731) (lf 1941731))) (node (node (lf 95668115996815) (lf 3424615) (lf 95668115996815) (lf 95668115996815)) (node (lf 8707709974640019669132) (lf 8855401021365870575662) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124496039062568972) (lf 1044959918052671508) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 141303419363505) (lf 6493992585651732906004) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1777817) (lf 1144008872278605868) (lf 1777817) (lf 1777817)) (node (lf 12148170915) (lf 138550948364346) (lf 12148170915) (lf 12148170915)) (node (lf 14564384979) (lf 846773493613166640) (lf 14564384979) (lf 14564384979)) (node (lf 17248886969) (lf 6789194540624220913696) (lf 17248886969) (lf 17248886969))) (node (node (lf 122608365609119) (lf 139646903238734) (lf 122608365609119) (lf 122608365609119)) (node (lf 94905178124557991190806554) (lf 138552827412566) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1859747) (lf 972891875365814352) (lf 1859747) (lf 1859747)) (node (lf 3293453) (lf 8560118003799113007142) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1253521) (lf 3342663) (lf 999917877283455038) (lf 1253521)) (node (lf 15637881001) (lf 126455380754476) (lf 15637881001) (lf 15637881001)) (node (lf 127008023060679) (lf 1022413881831981068) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389533805) (lf 8560027918612425900046) (lf 8389533805) (lf 8389533805))) (node (node (lf 14026940559) (lf 3408241) (lf 14026940559) (lf 14026940559)) (node (lf 105015240155307) (lf 12080283700) (lf 105015240155307) (lf 105015240155307)) (node (lf 12322920481182758551622) (lf 1044959918455324698) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 9445818464106941382832) (lf 999902481301864468) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14698143899) (lf 1035926877187244039) (lf 14698143899) (lf 14698143899)) (node (lf 93091568025198314593222676) (lf 1135009369000935482) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12691760790363645214744) (lf 1022421581366280248) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2056379) (lf 999906880153747488) (lf 2056379) (lf 2056379))) (node (node (lf 1297089471455674392) (lf 131950321729632) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 1423171021246464044) (lf 139653278580836) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9003074083391570215076) (lf 17181728990) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277083) (lf 140752387883046) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 155659) (lf 3309863) (lf 7969930285327948841008) (lf 155659)) (node (lf 88255274414891845003001860) (lf 102265185058846) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1432213954964602910) (lf 117654187327566) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 62129454227529) (lf 7674584201973245181964) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13624270987) (lf 3408215) (lf 999917878491414608) (lf 13624270987)) (node (lf 26941055131661) (lf 8486313017503677579310) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564270279) (lf 846754801915494414) (lf 14564270279) (lf 14564270279)) (node (lf 7584211047) (lf 1153024868229808142) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161240211) (lf 3506557) (lf 14161240211) (lf 14161240211)) (node (lf 62125695688749) (lf 963869282075836468) (lf 62125695688749) (lf 62125695688749)) (node (lf 1080978823225868432) (lf 1022418281489170468) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2056371) (lf 7231916395095520575514) (lf 2056371) (lf 2056371))) (node (node (lf 12684845197) (lf 688135) (lf 12684845197) (lf 12684845197)) (node (lf 12819308711) (lf 13690994764) (lf 12819308711) (lf 12819308711)) (node (lf 122610245001371) (lf 124809469460540) (lf 122610245001371) (lf 122610245001371)) (node (lf 141304358756543) (lf 999895885305741348) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 873787397950750852) (lf 3473717) (lf 1153035866164822072) (lf 873787397950750852)) (node (lf 10847144904496058220550) (lf 1134993975838097438) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13624713411) (lf 1026938369496236116) (lf 13624713411) (lf 13624713411)) (node (lf 893027) (lf 1153024868095590412) (lf 893027) (lf 893027))) (node (node (lf 1171471) (lf 3375457) (lf 1171471) (lf 1171471)) (node (lf 97318390243469) (lf 918829987938271278) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698520779) (lf 1022413882368851988) (lf 14698520779) (lf 14698520779)) (node (lf 1144046262788341934) (lf 6493947549655459119124) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1761439) (lf 1080950780913909790) (lf 1761439) (lf 1761439)) (node (lf 797232803100295312) (lf 8855464075059188760628) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 64327403610133) (lf 846767996055027750) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980549813) (lf 1153035864151556122) (lf 16980549813) (lf 16980549813))) (node (node (lf 34636831121435) (lf 16912449541) (lf 34636831121435) (lf 34636831121435)) (node (lf 1515689) (lf 14630469716) (lf 1515689) (lf 1515689)) (node (lf 53332287299617) (lf 1022435875822960708) (lf 53332287299617) (lf 53332287299617)) (node (lf 3547567) (lf 999907979933827108) (lf 3547567) (lf 3547567)))) (node (node (node (lf 204805) (lf 3162431) (lf 140752388063292) (lf 204805)) (node (lf 3825606697) (lf 8043591158634331406380) (lf 3825606697) (lf 3825606697)) (node (lf 125907840311491) (lf 1144052852273938528) (lf 125907840311491) (lf 125907840311491)) (node (lf 1958115) (lf 999883789201260558) (lf 1958115) (lf 1958115))) (node (node (lf 2214731791) (lf 3211625) (lf 2214731791) (lf 2214731791)) (node (lf 34637904994347) (lf 1035923578652721198) (lf 34637904994347) (lf 34637904994347)) (node (lf 13758980293) (lf 1022407285701640218) (lf 13758980293) (lf 13758980293)) (node (lf 132507057856689) (lf 999890386673778708) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14563942553) (lf 1144009971790233646) (lf 14563942553) (lf 14563942553)) (node (lf 1466515) (lf 8855355991966666555450) (lf 1466515) (lf 1466515)) (node (lf 122609976631495) (lf 936845486160740400) (lf 122609976631495) (lf 122609976631495)) (node (lf 140753864818872) (lf 7969786161343779700768) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 105014032031887) (lf 125353251864660) (lf 105014032031887) (lf 105014032031887)) (node (lf 103916399648923) (lf 126458467762266) (lf 103916399648923) (lf 103916399648923)) (node (lf 107598678076773038304280644) (lf 138003609157712) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244303) (lf 999902482509824038) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1646745) (lf 3490125) (lf 1153049060707205182) (lf 1646745)) (node (lf 3959791659) (lf 918828888426643500) (lf 3959791659) (lf 3959791659)) (node (lf 1035945575462789314) (lf 1022421578413490188) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693645) (lf 7674593210272011567118) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879587985) (lf 3506545) (lf 11879587985) (lf 11879587985)) (node (lf 131403519221927) (lf 125356405981236) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712209) (lf 1022413883174158368) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 999903580813508628) (lf 958547) (lf 958547))) (node (node (lf 14698111115) (lf 12483338298) (lf 14698111115) (lf 14698111115)) (node (lf 99517816152213) (lf 981886979791339578) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384921) (lf 1022431476971077688) (lf 14564384921) (lf 14564384921)) (node (lf 1711436586065756220) (lf 999907979665391648) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10805829777) (lf 139646903238752) (lf 10805829777) (lf 10805829777)) (node (lf 12685107381) (lf 138554572243056) (lf 12685107381) (lf 12685107381)) (node (lf 108203214782563847118798918) (lf 5903597691702104670220) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211553) (lf 8560118009296671146032) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548883) (lf 3457325) (lf 999917876343930928) (lf 548883)) (node (lf 125906229436579) (lf 117658348077086) (lf 125906229436579) (lf 125906229436579)) (node (lf 105015911243935) (lf 1135026961187029070) (lf 105015911243935) (lf 105015911243935)) (node (lf 13282160193960214593576) (lf 999890386136907788) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1155085) (lf 3211609) (lf 1153049061915164752) (lf 1155085)) (node (lf 33538393350157) (lf 112161863598126) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638012101) (lf 936826794463068174) (lf 15638012101) (lf 15638012101)) (node (lf 8523735143) (lf 1153025967741452302) (lf 8523735143) (lf 8523735143))) (node (node (lf 10182981044251920580612) (lf 3408255) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11215841098488869093392) (lf 1144013269855010868) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728595) (lf 1022421580024102948) (lf 1728595) (lf 1728595)) (node (lf 1126034062429536434) (lf 999900282681229338) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 12684894357) (lf 14630821978) (lf 12684894357) (lf 12684894357)) (node (lf 1466535) (lf 138552156323916) (lf 1466535) (lf 1466535)) (node (lf 2072781) (lf 140752723607612) (lf 2072781) (lf 2072781)) (node (lf 1153061709118423230) (lf 7674674287159932289060) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 565253) (lf 3277113) (lf 999903583497863228) (lf 565253)) (node (lf 11745419427) (lf 8855419026968287068190) (lf 11745419427) (lf 11745419427)) (node (lf 14161633475) (lf 1135024762163822678) (lf 14161633475) (lf 14161633475)) (node (lf 1007727) (lf 1153029266142167052) (lf 1007727) (lf 1007727))) (node (node (lf 81605370651179753903570950) (lf 3490145) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130304007577741) (lf 1026916379263615022) (lf 130304007577741) (lf 130304007577741)) (node (lf 981896882577490058) (lf 1022421578950361108) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13577312605488510992464) (lf 6493974571253223391252) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825410069) (lf 810742494416699399) (lf 3825410069) (lf 3825410069)) (node (lf 1080961229026295952) (lf 12482887738) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12544308434414017740820) (lf 936839988602601510) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986798679) (lf 1153049058291286042) (lf 7986798679) (lf 7986798679))) (node (node (lf 1288063580369010702) (lf 17046741118) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1531963) (lf 16107044948) (lf 1531963) (lf 1531963)) (node (lf 1859683) (lf 140754334285892) (lf 1859683) (lf 1859683)) (node (lf 3227913) (lf 6789194543922755797030) (lf 3227913) (lf 3227913)))) (node (node (node (lf 335897) (lf 3195205) (lf 1153029269497610302) (lf 335897)) (node (lf 11879653543) (lf 837764093925867564) (lf 11879653543) (lf 11879653543)) (node (lf 1026930679425286276) (lf 138001326563388) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859787) (lf 7305631307199385174030) (lf 1859787) (lf 1859787))) (node (node (lf 3288473613) (lf 3342697) (lf 3288473613) (lf 3288473613)) (node (lf 34637904994319) (lf 9298185929530488422446) (lf 34637904994319) (lf 34637904994319)) (node (lf 15906513101) (lf 846761398985261082) (lf 15906513101) (lf 15906513101)) (node (lf 141303419314385) (lf 7674638249566820237332) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10404224882845061103626) (lf 12080021511) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 33538930286629) (lf 102261024473146) (lf 33538930286629) (lf 33538930286629)) (node (lf 999917878962176198) (lf 138003608895536) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2056315) (lf 7674674284960909033504) (lf 2056315) (lf 2056315))) (node (node (lf 14966841503) (lf 1144031962022789206) (lf 14966841503) (lf 14966841503)) (node (lf 9224227824150619963546) (lf 15301640288) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 130307766132901) (lf 140754334384208) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195157) (lf 999906880556400678) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1006739467) (lf 3457359) (lf 1153040265016705092) (lf 1006739467)) (node (lf 11745468587) (lf 1144008871808450604) (lf 11745468587) (lf 11745468587)) (node (lf 4899528773) (lf 1022435872064864268) (lf 4899528773) (lf 4899528773)) (node (lf 7315497005) (lf 7010555459613533536270) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 3473779) (lf 1204243) (lf 1204243)) (node (lf 96218744414351) (lf 139650057355316) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192783) (lf 1022421579755667488) (lf 62128917192783) (lf 62128917192783)) (node (lf 974931) (lf 999913476418306068) (lf 974931) (lf 974931))) (node (node (lf 102815008776331) (lf 1080966174076698682) (lf 102815008776331) (lf 102815008776331)) (node (lf 134702591025317) (lf 1080966172667281466) (lf 134702591025317) (lf 134702591025317)) (node (lf 1558312547387064394) (lf 1044959920468590648) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 17249050813) (lf 8560226086891635212320) (lf 17249050813) (lf 17249050813))) (node (node (lf 87650737709102135901454371) (lf 1135033558256893959) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 16980091067) (lf 8412697194487219961932) (lf 16980091067) (lf 16980091067)) (node (lf 128108608413863) (lf 1152999579327774732) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359011) (lf 7969840213335401267248) (lf 3359011) (lf 3359011))))) (node (node (node (node (lf 1335429) (lf 3522863) (lf 7674692312553558081592) (lf 1335429)) (node (lf 8412490009117514285188) (lf 126454441230366) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325167) (lf 138546787385422) (lf 17114325167) (lf 17114325167)) (node (lf 16175145189) (lf 1153018271025725452) (lf 16175145189) (lf 16175145189))) (node (node (lf 9887797121270128132100) (lf 3342681) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 90673421238059478307651596) (lf 119858445107246) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8560262142083443769540) (lf 138003608616974) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8523735087) (lf 1153030365788028942) (lf 8523735087) (lf 8523735087))) (node (node (lf 12147957909) (lf 3539327) (lf 12147957909) (lf 12147957909)) (node (lf 11216124826914660876304) (lf 981883681256456244) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698602707) (lf 1022431475628900388) (lf 14698602707) (lf 14698602707)) (node (lf 8389566517) (lf 999903581216161818) (lf 8389566517) (lf 8389566517))) (node (node (lf 1548449) (lf 786439) (lf 1548449) (lf 1548449)) (node (lf 1405154423310975000) (lf 14630469710) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 140202699612319) (lf 1022431477373730878) (lf 140202699612319) (lf 140202699612319)) (node (lf 17249067249) (lf 999902482375606308) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1613957) (lf 3391803) (lf 1153029269363392572) (lf 1613957)) (node (lf 1384489) (lf 9298185920734395400222) (lf 1384489) (lf 1384489)) (node (lf 55530505183301) (lf 1144034160576036954) (lf 55530505183301) (lf 55530505183301)) (node (lf 811051) (lf 999917873928011788) (lf 811051) (lf 811051))) (node (node (lf 96217938911371) (lf 3457381) (lf 96217938911371) (lf 96217938911371)) (node (lf 6936768500368374268044) (lf 963865983540953134) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551661581) (lf 1022431474555158548) (lf 59928551661581) (lf 59928551661581)) (node (lf 141303419363561) (lf 7969714097152671875092) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5973155865) (lf 94564442800135) (lf 5973155865) (lf 5973155865)) (node (lf 3557187619) (lf 12483035194) (lf 3557187619) (lf 3557187619)) (node (lf 12618104419557713788998) (lf 1044959919260631078) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16443580633) (lf 999889287967440928) (lf 16443580633) (lf 16443580633))) (node (node (lf 10805829775) (lf 1144026464464650316) (lf 10805829775) (lf 10805829775)) (node (lf 94905178124558541550665770) (lf 14362083414) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 811043) (lf 138003609075782) (lf 811043) (lf 811043)) (node (lf 3178765) (lf 999895885439959078) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1187973) (lf 3342661) (lf 7969930293024530235454) (lf 1187973)) (node (lf 12416524453) (lf 117659287601196) (lf 12416524453) (lf 12416524453)) (node (lf 56630687948871) (lf 1022401787203895308) (lf 56630687948871) (lf 56630687948871)) (node (lf 1663147) (lf 1153009475066789902) (lf 1663147) (lf 1663147))) (node (node (lf 5436219409) (lf 3506539) (lf 5436219409) (lf 5436219409)) (node (lf 91277957880799342247591950) (lf 102266661453876) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 13758931085) (lf 1022431474957811738) (lf 13758931085) (lf 13758931085)) (node (lf 9445818464107210014928) (lf 7969822183543728963604) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10404369013426299748362) (lf 963869285229969460) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 64324987297813) (lf 1144016568389845050) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287348761) (lf 140749300523056) (lf 53332287348761) (lf 53332287348761)) (node (lf 1007675) (lf 1153024869437767712) (lf 1007675) (lf 1007675))) (node (node (lf 53328528793625) (lf 1144034161046044762) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064504365) (lf 17046683744) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003074085041039229124) (lf 140752723837016) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326229) (lf 999913477626265638) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1812062219) (lf 3211601) (lf 999913479773749318) (lf 1812062219)) (node (lf 11745452195) (lf 981879283209945132) (lf 11745452195) (lf 11745452195)) (node (lf 5436416069) (lf 140752723214348) (lf 5436416069) (lf 5436416069)) (node (lf 16175177901) (lf 8560081961807954444302) (lf 16175177901) (lf 16175177901))) (node (node (lf 1220755) (lf 3449251) (lf 1220755) (lf 1220755)) (node (lf 131404458745999) (lf 8855355988668131672116) (lf 131404458745999) (lf 131404458745999)) (node (lf 101553310987325458780586000) (lf 1022435873407041568) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 679987) (lf 140752387735572) (lf 679987) (lf 679987))) (node (node (lf 120409073868939) (lf 13690830853) (lf 120409073868939) (lf 120409073868939)) (node (lf 9002857885867424759972) (lf 9298185936127558189114) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12765696388194831515674) (lf 882808887701962812) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 69826975227967) (lf 1044957170078908448) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 11476983971) (lf 1144052852743716988) (lf 11476983971) (lf 11476983971)) (node (lf 16980091053) (lf 1035940071327137868) (lf 16980091053) (lf 16980091053)) (node (lf 1044962122311188646) (lf 1153002877862707212) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3227941) (lf 7674701315354766327856) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155655) (lf 3211559) (lf 7674737344151785357360) (lf 155655)) (node (lf 55528894341157) (lf 8412499010814847860766) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216705567) (lf 117653516222542) (lf 69823216705567) (lf 69823216705567)) (node (lf 57731273498665) (lf 999887087601975308) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13624254603) (lf 3473749) (lf 1153040265150922822) (lf 13624254603)) (node (lf 6862972516324592599178) (lf 810743595673223214) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7047159881) (lf 1022407284896333838) (lf 7047159881) (lf 7047159881)) (node (lf 16980484269) (lf 7010609502809062080526) (lf 16980484269) (lf 16980484269))) (node (node (lf 1466515) (lf 3416479) (lf 1466515) (lf 1466515)) (node (lf 8781505959783715618958) (lf 1080962874132250676) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178579089) (lf 140754333990944) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007219) (lf 999890387076431898) (lf 2007219) (lf 2007219))) (node (node (lf 10403094669) (lf 638983) (lf 10403094669) (lf 10403094669)) (node (lf 12819308723) (lf 13690896460) (lf 12819308723) (lf 12819308723)) (node (lf 14698569883) (lf 972880880249536572) (lf 14698569883) (lf 14698569883)) (node (lf 14093884496544902529086) (lf 6789194542823244169252) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1335443) (lf 3326257) (lf 999907981276004408) (lf 1335443)) (node (lf 56628003266595) (lf 918821191845249054) (lf 56628003266595) (lf 56628003266595)) (node (lf 4765294659) (lf 1135033558256894030) (lf 4765294659) (lf 4765294659)) (node (lf 16175145129) (lf 7674692288364302270476) (lf 16175145129) (lf 16175145129))) (node (node (lf 13758505101) (lf 3490139) (lf 13758505101) (lf 13758505101)) (node (lf 103915460059301) (lf 138550143057966) (lf 103915460059301) (lf 103915460059301)) (node (lf 5167996939) (lf 1022405086275698708) (lf 5167996939) (lf 5167996939)) (node (lf 17114718439) (lf 1044957168870948878) (lf 17114718439) (lf 17114718439))) (node (node (lf 1302675) (lf 10603446279) (lf 1302675) (lf 1302675)) (node (lf 132503030849681) (lf 1080962874132398132) (lf 132503030849681) (lf 132503030849681)) (node (lf 981902380672499858) (lf 140754334023716) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007269) (lf 7969930273233320935450) (lf 2007269) (lf 2007269))) (node (node (lf 846764701211852940) (lf 15436128358) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12416622761) (lf 16912449614) (lf 12416622761) (lf 12416622761)) (node (lf 139652943790238) (lf 140754334236734) (lf 139652943790238) (lf 139652943790238)) (node (lf 3260675) (lf 1153025969217847332) (lf 3260675) (lf 3260675)))) (node (node (node (lf 204807) (lf 3195197) (lf 999917877149237308) (lf 204807)) (node (lf 3288670245) (lf 7527082324569524437036) (lf 3288670245) (lf 3288670245)) (node (lf 97926681115941660810297348) (lf 1135032458745249888) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2056429) (lf 1153002877996924942) (lf 2056429) (lf 2056429))) (node (node (lf 95668115988618) (lf 3457383) (lf 95668115988618) (lf 95668115988618)) (node (lf 8707709976289488437388) (lf 8486484154289517969454) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124497688531337228) (lf 140752723279892) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132507191877809) (lf 7231862348601457147924) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12416393365) (lf 11678031918) (lf 12416393365) (lf 12416393365)) (node (lf 12148170899) (lf 139650460008506) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 1022420481317765168) (lf 122610110881991) (lf 122610110881991)) (node (lf 17248755897) (lf 7010555469509138186272) (lf 17248755897) (lf 17248755897))) (node (node (lf 10671579279) (lf 139646433083399) (lf 10671579279) (lf 10671579279)) (node (lf 105016045559987) (lf 139652339056726) (lf 105016045559987) (lf 105016045559987)) (node (lf 1876069) (lf 1022435876628267088) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 1153022670817132582) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1384593) (lf 3375437) (lf 1153040264614051902) (lf 1384593)) (node (lf 8560118009301034123428) (lf 131952938975276) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 127008023044291) (lf 1022418279878557708) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584194637) (lf 1153011674090078222) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715085) (lf 3441009) (lf 10805715085) (lf 10805715085)) (node (lf 97318524510351) (lf 117659824472116) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364581849158054887438) (lf 140752723329050) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9445818463007429755056) (lf 8560136008302017871892) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12550627475) (lf 1080962874132037639) (lf 12550627475) (lf 12550627475)) (node (lf 101716973740197) (lf 963872581281824826) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691792317210438467608) (lf 1022424879901212728) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2072701) (lf 1153029267484344352) (lf 2072701) (lf 2072701))) (node (node (lf 10625756950164884619280) (lf 131948912312327) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 11658900734477227950124) (lf 131956831289446) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1892455) (lf 17181925598) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 1153049059096592422) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 286731) (lf 3326247) (lf 999913478297354288) (lf 286731)) (node (lf 88255274414894044227608580) (lf 112160789856286) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819325103) (lf 119853210615886) (lf 12819325103) (lf 12819325103)) (node (lf 108807456308923179341512744) (lf 999889286625263628) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476885643) (lf 3424599) (lf 8560262142076933308496) (lf 11476885643)) (node (lf 24741897609229) (lf 8855247898978539700270) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012103) (lf 1022420479036063758) (lf 15638012103) (lf 15638012103)) (node (lf 8523751535) (lf 7674701296663068655630) (lf 8523751535) (lf 8523751535))) (node (node (lf 1220629) (lf 3539325) (lf 1220629) (lf 1220629)) (node (lf 62125695688745) (lf 98962489638964) (lf 62125695688745) (lf 62125695688745)) (node (lf 131955422757008) (lf 846766896543399972) (lf 131955422757008) (lf 131955422757008)) (node (lf 1859795) (lf 7674638252865355120666) (lf 1859795) (lf 1859795))) (node (node (lf 1269901) (lf 14362386518) (lf 1269901) (lf 1269901)) (node (lf 1564857) (lf 125358016593996) (lf 1564857) (lf 1564857)) (node (lf 9224371956382669815962) (lf 138003608993852) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140203773386943) (lf 8560081973902582349860) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 106501) (lf 3178809) (lf 999917876880801848) (lf 106501)) (node (lf 10847144907794660253702) (lf 1080950779504394270) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14161584323) (lf 1135026961187029076) (lf 14161584323) (lf 14161584323)) (node (lf 893003) (lf 7674701295563557027852) (lf 893003) (lf 893003))) (node (node (lf 43432789811215) (lf 3408225) (lf 43432789811215) (lf 43432789811215)) (node (lf 130304007577765) (lf 95663149400110) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980235) (lf 1022418280415428628) (lf 13758980235) (lf 13758980235)) (node (lf 1974385) (lf 7674539170375017906196) (lf 1974385) (lf 1974385))) (node (node (lf 117658348617874) (lf 1134993975837704199) (lf 117658348617874) (lf 117658348617874)) (node (lf 1080961229026328744) (lf 9298194940028278063156) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12544308436063486623812) (lf 1022420480646676518) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16443547829) (lf 999917874867535898) (lf 16443547829) (lf 16443547829))) (node (node (lf 34636831121423) (lf 16912523388) (lf 34636831121423) (lf 34636831121423)) (node (lf 1515673) (lf 786516) (lf 1515673) (lf 1515673)) (node (lf 193520556769360) (lf 124809469526084) (lf 193520556769360) (lf 193520556769360)) (node (lf 3383707) (lf 999913477492047908) (lf 3383707) (lf 3383707)))) (node (node (node (lf 204817) (lf 3309887) (lf 1153049060572987452) (lf 204817)) (node (lf 7046832169) (lf 8486313016404165951532) (lf 7046832169) (lf 7046832169)) (node (lf 125907840344261) (lf 9298194966416557129828) (lf 125907840344261) (lf 125907840344261)) (node (lf 2056431) (lf 1153006176531857422) (lf 2056431) (lf 2056431))) (node (node (lf 3288473615) (lf 3228009) (lf 3288473615) (lf 3288473615)) (node (lf 26941189349391) (lf 1080959575597514798) (lf 26941189349391) (lf 26941189349391)) (node (lf 13758980237) (lf 1022408385213284378) (lf 13758980237) (lf 13758980237)) (node (lf 141303419347153) (lf 6789194534027151147028) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14564139161) (lf 837768495663366196) (lf 14564139161) (lf 14564139161)) (node (lf 12550824099) (lf 9298077849736501100602) (lf 12550824099) (lf 12550824099)) (node (lf 14967038163) (lf 1022431476434206768) (lf 14967038163) (lf 14967038163)) (node (lf 140753864687800) (lf 999895885037305888) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 122606218076303) (lf 981902375437156438) (lf 122606218076303) (lf 122606218076303)) (node (lf 105015911211163) (lf 131956025983066) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678076773038304280612) (lf 1044959922079203408) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293455) (lf 1153024869840420902) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1646761) (lf 3359055) (lf 999907982081310788) (lf 1646761)) (node (lf 3154468899) (lf 8855355984270085161004) (lf 3154468899) (lf 3154468899)) (node (lf 126458200129735) (lf 1022424876948422668) (lf 126458200129735) (lf 126458200129735)) (node (lf 7315693613) (lf 7969741115451901263886) (lf 7315693613) (lf 7315693613))) (node (node (lf 14027071633) (lf 3359091) (lf 14027071633) (lf 14027071633)) (node (lf 105015240155279) (lf 126455917625396) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750412365) (lf 1022418281220735008) (lf 53331750412365) (lf 53331750412365)) (node (lf 958515) (lf 1153025968144105492) (lf 958515) (lf 958515))) (node (node (lf 14698373275) (lf 12482723847) (lf 14698373275) (lf 14698373275)) (node (lf 103916265447589) (lf 8855419042361449857082) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311374549144) (lf 1022435875017654328) (lf 119311374549144) (lf 119311374549144)) (node (lf 1711436586065690684) (lf 1153030366995988512) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 88521290481808) (lf 139646433230855) (lf 88521290481808) (lf 88521290481808)) (node (lf 139100906021045) (lf 139654083887216) (lf 139100906021045) (lf 139100906021045)) (node (lf 108203214782563847118798886) (lf 6493893502061884063756) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244321) (lf 1153022671488221232) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522861) (lf 1153040263674527792) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 119857371365406) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551866543) (lf 125351037239374) (lf 140200551866543) (lf 140200551866543)) (node (lf 132506789404901) (lf 7674638245168773726220) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 9887652990688889487364) (lf 3227993) (lf 140752388292696) (lf 9887652990688889487364)) (node (lf 33538124849165) (lf 11677581358) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564335817) (lf 1022431474152505358) (lf 14564335817) (lf 14564335817)) (node (lf 7449927759) (lf 999906878945787918) (lf 7449927759) (lf 7449927759))) (node (node (lf 83418980840614172431630340) (lf 3441023) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11216124826914795126824) (lf 963869282746941492) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 5839167571) (lf 1022424878559035428) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 999902481704517658) (lf 2007157) (lf 2007157))) (node (node (lf 1319061) (lf 14630469639) (lf 1319061) (lf 1319061)) (node (lf 1564839) (lf 139651667968076) (lf 1564839) (lf 1564839)) (node (lf 16913219788) (lf 140754334220348) (lf 16913219788) (lf 16913219788)) (node (lf 1148555359906676926) (lf 8560118002699601379364) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1155205) (lf 3309881) (lf 8560145037491505184828) (lf 1155205)) (node (lf 127005338427555) (lf 1026907583170740254) (lf 127005338427555) (lf 127005338427555)) (node (lf 8338874188302428700867) (lf 9298185951520720978006) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909387) (lf 999907978323214348) (lf 909387) (lf 909387))) (node (node (lf 81605370723237347941498886) (lf 3514795) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103915460010125) (lf 1035923578652573742) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 1022424877485293588) (lf 1679437) (lf 1679437)) (node (lf 13577312605488510992432) (lf 6789122476433113088020) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972893717) (lf 11543814188) (lf 5972893717) (lf 5972893717)) (node (lf 1080961228892078224) (lf 12482936890) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12544308436063486509076) (lf 1022431475763118118) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 17248985321) (lf 6493992592248802672672) (lf 17248985321) (lf 17248985321))) (node (node (lf 10805829787) (lf 17046683655) (lf 10805829787) (lf 10805829787)) (node (lf 34638710399003) (lf 16912449620) (lf 34638710399003) (lf 34638710399003)) (node (lf 827491) (lf 1022431477910601798) (lf 827491) (lf 827491)) (node (lf 3260681) (lf 6936768496512700645414) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598041) (lf 3227973) (lf 7674737351848366751806) (lf 598041)) (node (lf 12416524455) (lf 112161729380396) (lf 12416524455) (lf 12416524455)) (node (lf 1026932878448541828) (lf 1022395190134030348) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859755) (lf 7674566188674247294990) (lf 1859755) (lf 1859755))) (node (node (lf 5435957261) (lf 3359083) (lf 5435957261) (lf 5435957261)) (node (lf 34637770743823) (lf 9298194936729743179822) (lf 34637770743823) (lf 34637770743823)) (node (lf 14027432077) (lf 1022420479841370138) (lf 14027432077) (lf 14027432077)) (node (lf 141303419314353) (lf 7969786154746709934100) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10404368998033136959498) (lf 918833288956182580) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 33538930286613) (lf 1026922976333381690) (lf 33538930286613) (lf 33538930286613)) (node (lf 1777753) (lf 1044959919931719728) (lf 1777753) (lf 1777753)) (node (lf 1024123) (lf 7969822190140798730272) (lf 1024123) (lf 1024123))) (node (node (lf 122608365592719) (lf 119855693693018) (lf 122608365592719) (lf 122608365592719)) (node (lf 9224218816401005428890) (lf 15435874400) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 134705812644005) (lf 124809469689944) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227925) (lf 999907980068044838) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1812045835) (lf 3490127) (lf 140752388128836) (lf 1812045835)) (node (lf 11611234467) (lf 963864884029325356) (lf 11611234467) (lf 11611234467)) (node (lf 5436416071) (lf 124809469067276) (lf 5436416071) (lf 5436416071)) (node (lf 16175177957) (lf 7674638246268285353998) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812111379) (lf 3506547) (lf 1812111379) (lf 1812111379)) (node (lf 105015105904783) (lf 918833285265195060) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843418185) (lf 1022424878290599968) (lf 62127843418185) (lf 62127843418185)) (node (lf 974899) (lf 1153035863748902932) (lf 974899) (lf 974899))) (node (node (lf 120407194820747) (lf 1135009369605242938) (lf 120407194820747) (lf 120407194820747)) (node (lf 134702591025301) (lf 1135009369001033786) (lf 134702591025301) (lf 134702591025301)) (node (lf 1558312547387064346) (lf 140752723574840) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 16980484285) (lf 1153035864554209312) (lf 16980484285) (lf 16980484285))) (node (node (lf 11208532131) (lf 1144040758115811430) (lf 11208532131) (lf 11208532131)) (node (lf 12685058221) (lf 8855419052257054507084) (lf 12685058221) (lf 12685058221)) (node (lf 131407143297191) (lf 6051198665889813790732) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522851) (lf 999902483180912688) (lf 3522851) (lf 3522851))))) (node (node (node (node (lf 1597573) (lf 3211569) (lf 8560136028093227171896) (lf 1597573)) (node (lf 8412526037914533249156) (lf 131951999451166) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325151) (lf 139646433230926) (lf 17114325151) (lf 17114325151)) (node (lf 132506789388489) (lf 7674674273965792755724) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9887797121270329483268) (lf 3359067) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 90673421238057828838834188) (lf 11677728814) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663051) (lf 1044959917650018318) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 999913476015652878) (lf 7449731119) (lf 7449731119))) (node (node (lf 810731505810817156) (lf 783713199668314119) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 97318524526761) (lf 8855419039062914973748) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134467) (lf 1022435873675477028) (lf 14430134467) (lf 14430134467)) (node (lf 7852564565) (lf 1153025968546758682) (lf 7852564565) (lf 7852564565))) (node (node (lf 12684796045) (lf 15301640197) (lf 12684796045) (lf 12684796045)) (node (lf 171527639564328) (lf 786510) (lf 171527639564328) (lf 171527639564328)) (node (lf 140202699579551) (lf 1022435875420307518) (lf 140202699579551) (lf 140202699579551)) (node (lf 17249050865) (lf 8560136017098110894116) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 122887) (lf 3440955) (lf 999907981544439868) (lf 122887)) (node (lf 2751782949) (lf 9298239963929923944478) (lf 2751782949) (lf 2751782949)) (node (lf 55531042054213) (lf 9298185953719744233562) (lf 55531042054213) (lf 55531042054213)) (node (lf 614443) (lf 1153040261258608652) (lf 614443) (lf 614443))) (node (node (lf 783713206245908618) (lf 3506533) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8707709976289488486564) (lf 1026916379263664174) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124497688531386436) (lf 1022435872601735188) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507192074449) (lf 999887088138846228) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1253525) (lf 1080958477495304236) (lf 1253525) (lf 1253525)) (node (lf 3557187603) (lf 125356808634426) (lf 3557187603) (lf 3557187603)) (node (lf 1540295949653041234) (lf 140752723427366) (lf 1540295949653041234) (lf 1540295949653041234)) (node (lf 16443580601) (lf 7305658338692754096160) (lf 16443580601) (lf 16443580601))) (node (node (lf 12819112095) (lf 8926265422) (lf 12819112095) (lf 12819112095)) (node (lf 94905178124558541550665754) (lf 125358687682646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876195) (lf 1044959921408114758) (lf 1876195) (lf 1876195)) (node (lf 3195149) (lf 8560081975002093977638) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1253509) (lf 3162439) (lf 999913479236878398) (lf 1253509)) (node (lf 15637749925) (lf 119858310889516) (lf 15637749925) (lf 15637749925)) (node (lf 98530627489893313900199942) (lf 1022405085738827788) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023323630321834) (lf 6125057700878335901710) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9731956877) (lf 3539307) (lf 9731956877) (lf 9731956877)) (node (lf 91277957943850287122169870) (lf 837768491972378676) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15906480269) (lf 1022435873004388378) (lf 15906480269) (lf 15906480269)) (node (lf 9445818464107210014896) (lf 8560117993903508357140) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10671579283) (lf 981883683739484212) (lf 10671579283) (lf 10671579283)) (node (lf 93091568025198314593337380) (lf 963872580610719802) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287332425) (lf 140754334122032) (lf 53332287332425) (lf 53332287332425)) (node (lf 2072827) (lf 7969849211738563002400) (lf 2072827) (lf 2072827))) (node (node (lf 53328528793617) (lf 1144034160575987719) (lf 53328528793617) (lf 53328528793617)) (node (lf 68723570860085) (lf 126459138850916) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003074085041039229092) (lf 140754334449752) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162395) (lf 1153035864956862502) (lf 3162395) (lf 3162395)))) (node (node (node (lf 5033385995) (lf 3244369) (lf 8560226107782356140102) (lf 5033385995)) (node (lf 12550791339) (lf 1080958476085887020) (lf 12550791339) (lf 12550791339)) (node (lf 5973286981) (lf 140754333827084) (lf 5973286981) (lf 5973286981)) (node (lf 16980484325) (lf 1153018271159943182) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (node (lf 7010555477762724118670) (lf 9371864822732938641460) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 101553901283135817486237712) (lf 124809469231136) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 111830139851395718072385586) (lf 6493974574551758274586) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8043618172539877081226) (lf 13691297868) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9002857885867424759956) (lf 9371972912422530613306) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967070931) (lf 1022424880169648188) (lf 14967070931) (lf 14967070931)) (node (lf 1720444884832141422) (lf 140752387833888) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 8338730055520019054755) (lf 1144052852273938439) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1135011022429913260) (lf 1080976068271931468) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1071983720075411622) (lf 7674539165976971395084) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3260709) (lf 999903582692556848) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 286727) (lf 3227943) (lf 999907980739133488) (lf 286727)) (node (lf 88253503491431971867082756) (lf 6862999530218191224862) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216607263) (lf 126450682986574) (lf 69823216607263) (lf 69823216607263)) (node (lf 62129454243913) (lf 1153009474932572172) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10403045515) (lf 3490133) (lf 140752388145222) (lf 10403045515)) (node (lf 1417261) (lf 7896017207143898185774) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 1022408384407977998) (lf 13490512069) (lf 13490512069)) (node (lf 15906480301) (lf 7969840194643703595022) (lf 15906480301) (lf 15906480301))) (node (node (lf 1728659) (lf 3441021) (lf 1728659) (lf 1728659)) (node (lf 8781505959233624260750) (lf 1135006070466002996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131955422757064) (lf 1022408385884373028) (lf 131955422757064) (lf 131955422757064)) (node (lf 2056419) (lf 1153012774407028762) (lf 2056419) (lf 2056419))) (node (node (lf 12684845205) (lf 688133) (lf 12684845205) (lf 12684845205)) (node (lf 12416606375) (lf 117661435084876) (lf 12416606375) (lf 12416606375)) (node (lf 14698504347) (lf 1022435875286089788) (lf 14698504347) (lf 14698504347)) (node (lf 141304358887647) (lf 6936768495413189017636) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597587) (lf 3375413) (lf 8560181064089500958776) (lf 1597587)) (node (lf 10846892702916925472774) (lf 9298077834343338311710) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5570650179) (lf 1135039055815114830) (lf 5570650179) (lf 5570650179)) (node (lf 8855486620552901755048) (lf 7969840193544191967244) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13758734477) (lf 3539291) (lf 13758734477) (lf 13758734477)) (node (lf 95119232770189) (lf 139649654702126) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107553867) (lf 1022407285298987028) (lf 6107553867) (lf 6107553867)) (node (lf 16040911023) (lf 140752387686414) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429708435) (lf 1026907585385365534) (lf 14429708435) (lf 14429708435)) (node (lf 132503030833321) (lf 1135006070466150452) (lf 132503030833321) (lf 132503030833321)) (node (lf 48933972369429) (lf 1022413883576811558) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007221) (lf 999913476820959258) (lf 2007221) (lf 2007221))) (node (node (lf 1302559) (lf 16107044869) (lf 1302559) (lf 1302559)) (node (lf 12416622745) (lf 17046683726) (lf 12416622745) (lf 12416622745)) (node (lf 139652943757470) (lf 1022425980218163268) (lf 139652943757470) (lf 139652943757470)) (node (lf 3416479) (lf 7674728330355460833316) (lf 3416479) (lf 3416479)))) (node (node (node (lf 335879) (lf 3244349) (lf 1153040264479834172) (lf 335879)) (node (lf 3825541157) (lf 810742496161595436) (lf 3825541157) (lf 3825541157)) (node (lf 97926681115943860034904068) (lf 1135033558256894048) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1941707) (lf 6493947546356924235790) (lf 1941707) (lf 1941707))) (node (node (lf 1187857) (lf 3506535) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 9298140893534214635566) (lf 1433647) (lf 1433647)) (node (lf 14027432139) (lf 140754333892628) (lf 14027432139) (lf 14027432139)) (node (lf 141303419347177) (lf 7674584206371291693076) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14563877013) (lf 11677319175) (lf 14563877013) (lf 14563877013)) (node (lf 1532083) (lf 918836583800078394) (lf 1532083) (lf 1532083)) (node (lf 14967054551) (lf 1022424879364341808) (lf 14967054551) (lf 14967054551)) (node (lf 15638143161) (lf 7231916398394055458848) (lf 15638143161) (lf 15638143161))) (node (node (lf 12819095707) (lf 117653516222471) (lf 12819095707) (lf 12819095707)) (node (lf 105016045559979) (lf 14630518874) (lf 105016045559979) (lf 105016045559979)) (node (lf 59930430971941) (lf 122059750137936) (lf 59930430971941) (lf 59930430971941)) (node (lf 3162383) (lf 7010609516003201613862) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1646737) (lf 3391821) (lf 1044957172092174398) (lf 1646737)) (node (lf 1400875) (lf 138550008840236) (lf 1400875) (lf 1400875)) (node (lf 117661167575234) (lf 846753702403866636) (lf 117661167575234) (lf 117661167575234)) (node (lf 7584194605) (lf 6936723447322287325198) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456909) (lf 3457393) (lf 11879456909) (lf 11879456909)) (node (lf 105015240155303) (lf 119858847760436) (lf 105015240155303) (lf 105015240155303)) (node (lf 12322920481182758551566) (lf 1022407286104293408) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 974965) (lf 1153024868632461332) (lf 974965) (lf 974965))) (node (node (lf 14698111123) (lf 1144013270325116980) (lf 14698111123) (lf 14698111123)) (node (lf 101716973740181) (lf 9298122885732774887482) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691792317210304249880) (lf 1022425979412856888) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1711436586065756268) (lf 7674737335355692335136) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1297089471455625232) (lf 138547391594592) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1423205656064065580) (lf 138553901154406) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 65427989127239) (lf 140753059471464) (lf 65427989127239) (lf 65427989127239)) (node (lf 3522847) (lf 6936804530807277813808) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 548875) (lf 3375405) (lf 8560226095687728234544) (lf 548875)) (node (lf 99517413499043) (lf 10603839518) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819325087) (lf 1026940568519524430) (lf 12819325087) (lf 12819325087)) (node (lf 13282128667113555558440) (lf 1153011673955860492) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13624369291) (lf 3473751) (lf 1153040265822011472) (lf 13624369291)) (node (lf 33538393350181) (lf 102266258800686) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027399365) (lf 1022424877082640398) (lf 14027399365) (lf 14027399365)) (node (lf 7584211023) (lf 7969849201842958352398) (lf 7584211023) (lf 7584211023))) (node (node (lf 46732801155093) (lf 3359103) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695688721) (lf 1026919677798547508) (lf 62125695688721) (lf 62125695688721)) (node (lf 131955422724240) (lf 1022420480512458788) (lf 131955422724240) (lf 131955422724240)) (node (lf 1859763) (lf 7969786158045244817434) (lf 1859763) (lf 1859763))) (node (node (lf 1548443) (lf 14362001415) (lf 1548443) (lf 1548443)) (node (lf 1515687) (lf 126457528238156) (lf 1515687) (lf 1515687)) (node (lf 1794253) (lf 1044938474623098940) (lf 1794253) (lf 1794253)) (node (lf 1153061709118554334) (lf 1153018272636338212) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 172037) (lf 3211577) (lf 1044957171689521208) (lf 172037)) (node (lf 10847144907794593103878) (lf 1134993975838146590) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13624729795) (lf 1035953265466703956) (lf 13624729795) (lf 13624729795)) (node (lf 892971) (lf 999903580276637708) (lf 892971) (lf 892971))) (node (node (lf 43433863667727) (lf 3440993) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915728511117) (lf 981880382318821422) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698504387) (lf 846758100450377748) (lf 14698504387) (lf 14698504387)) (node (lf 62129856913457) (lf 999883789603913748) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1253401) (lf 1144001175226662919) (lf 1253401) (lf 1253401)) (node (lf 8855234388183685070992) (lf 9372026952319524274228) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12544182333624451366932) (lf 1022424878693253158) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8523800679) (lf 1153040262198132762) (lf 8523800679) (lf 8523800679))) (node (node (lf 34636696870927) (lf 16912449543) (lf 34636696870927) (lf 34636696870927)) (node (lf 12416622761) (lf 15301640276) (lf 12416622761) (lf 12416622761)) (node (lf 193520556769312) (lf 1044959921273897028) (lf 193520556769312) (lf 193520556769312)) (node (lf 3178761) (lf 1153035864822644772) (lf 3178761) (lf 3178761)))) (node (node (node (lf 335889) (lf 3350935) (lf 7674728344649111994430) (lf 335889)) (node (lf 7046897705) (lf 8855247897879028072492) (lf 7046897705) (lf 7046897705)) (node (lf 918844288368394372) (lf 9371981942711529554020) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958091) (lf 6125039686479826386958) (lf 1958091) (lf 1958091))) (node (node (lf 5435957263) (lf 3260777) (lf 5435957263) (lf 5435957263)) (node (lf 34637904994343) (lf 1135002771931267118) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027432133) (lf 1022413882771505178) (lf 14027432133) (lf 14027432133)) (node (lf 141303419347121) (lf 6936768486617095995412) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1269787) (lf 12080021509) (lf 1269787) (lf 1269787)) (node (lf 12550824083) (lf 9371864826031473524794) (lf 12550824083) (lf 12550824083)) (node (lf 14430134471) (lf 936845487771353136) (lf 14430134471) (lf 14430134471)) (node (lf 134155989614776) (lf 1153018272367902752) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 12819095695) (lf 1026938371710943318) (lf 12819095695) (lf 12819095695)) (node (lf 9224227824150620029098) (lf 138553095848026) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598382910851810972958756) (lf 140751447810128) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3326223) (lf 999903582021468198) (lf 3326223) (lf 3326223)))) (node (node (node (lf 900812294652559492) (lf 3408207) (lf 1153030369411907652) (lf 900812294652559492)) (node (lf 3959808043) (lf 981879282807193644) (lf 3959808043) (lf 3959808043)) (node (lf 126458200121538) (lf 1022425976460066828) (lf 126458200121538) (lf 126458200121538)) (node (lf 8389501005) (lf 1153012773601722382) (lf 8389501005) (lf 8389501005))) (node (node (lf 14027202705) (lf 3391859) (lf 14027202705) (lf 14027202705)) (node (lf 131404458762415) (lf 131953475846196) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843434573) (lf 846764697520144416) (lf 62127843434573) (lf 62127843434573)) (node (lf 1007735) (lf 1153029266679037972) (lf 1007735) (lf 1007735))) (node (node (lf 102815008776339) (lf 918836587491065914) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916265447573) (lf 9298140900131284402234) (lf 103916265447573) (lf 103916265447573)) (node (lf 1794139) (lf 124809469427768) (lf 1794139) (lf 1794139)) (node (lf 14020088513050675347516) (lf 7969930276531855818784) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1335331) (lf 1035953267547095140) (lf 1335331) (lf 1335331)) (node (lf 12685107373) (lf 139654889193596) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563297027211302) (lf 7674485122781442850828) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277089) (lf 7010609521500759752752) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1138821) (lf 3408175) (lf 140752387964976) (lf 1138821)) (node (lf 125906229502117) (lf 10603986974) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200551866527) (lf 126450683084878) (lf 140200551866527) (lf 140200551866527)) (node (lf 15638257893) (lf 7969786150348663422988) (lf 15638257893) (lf 15638257893))) (node (node (lf 9887797105876965343236) (lf 3277145) (lf 140753059430504) (lf 9887797105876965343236)) (node (lf 59926403915789) (lf 11677630510) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638077641) (lf 1022435872199081998) (lf 15638077641) (lf 15638077641)) (node (lf 7449927727) (lf 1153029266276384782) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182981059645284720644) (lf 3473791) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 91882494582086001678942224) (lf 8412679166894570913844) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107603027) (lf 1022425978070679588) (lf 6107603027) (lf 6107603027)) (node (lf 8389566565) (lf 1153024869035114522) (lf 8389566565) (lf 8389566565))) (node (node (lf 12684894349) (lf 786437) (lf 12684894349) (lf 12684894349)) (node (lf 104465954128038) (lf 688206) (lf 104465954128038) (lf 104465954128038)) (node (lf 140202699612375) (lf 1022424880303865918) (lf 140202699612375) (lf 140202699612375)) (node (lf 17249067261) (lf 7010609514903689986084) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1220741) (lf 3326265) (lf 1153025970828460092) (lf 1220741)) (node (lf 15503581351) (lf 1080950779504492574) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 1026940568519573594) (lf 1613893) (lf 1613893)) (node (lf 909355) (lf 999913475881435148) (lf 909355) (lf 909355))) (node (node (lf 96216999387275) (lf 3375461) (lf 96216999387275) (lf 96216999387275)) (node (lf 130304812884133) (lf 1080959575597367342) (lf 130304812884133) (lf 130304812884133)) (node (lf 42336231399437) (lf 1022425976996937748) (lf 42336231399437) (lf 42336231399437)) (node (lf 111225344864161882050265136) (lf 6936696429023057936404) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3825475609) (lf 94566926106668) (lf 3825475609) (lf 3825475609)) (node (lf 1466419) (lf 117660227125306) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 122056931565606) (lf 1761367) (lf 1761367)) (node (lf 17248985305) (lf 6789140497428692369440) (lf 17248985305) (lf 17248985305))) (node (node (lf 88521357615247) (lf 112156629106695) (lf 88521357615247) (lf 88521357615247)) (node (lf 33539064422427) (lf 17046683732) (lf 33539064422427) (lf 33539064422427)) (node (lf 843875) (lf 1022435875957178438) (lf 843875) (lf 843875)) (node (lf 3293449) (lf 7305703377987562766374) (lf 3293449) (lf 3293449)))) (node (node (node (lf 598057) (lf 3260741) (lf 999907981678657598) (lf 598057)) (node (lf 15637749927) (lf 11543363628) (lf 15637749927) (lf 15637749927)) (node (lf 1026932878649892996) (lf 1022398488668962828) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 2056395) (lf 7969714093854136991758) (lf 2056395) (lf 2056395))) (node (node (lf 3288604689) (lf 3391851) (lf 3288604689) (lf 3288604689)) (node (lf 34637770711055) (lf 9298239972726016966702) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323533) (lf 1022424877887946778) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789224625) (lf 1153018271562596372) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10404369013426501148690) (lf 98964972666932) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 31339638464533) (lf 1080966172667134010) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348821) (lf 140749300326448) (lf 53332287348821) (lf 53332287348821)) (node (lf 1040507) (lf 999900283083882528) (lf 1040507) (lf 1040507))) (node (node (lf 8191210140627843104910) (lf 1026940570734198874) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9224227823600260169882) (lf 16107044960) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 128108474179749) (lf 138003609223256) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277077) (lf 8560181054193896308774) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2885787659) (lf 3539279) (lf 1153049061109858372) (lf 2885787659)) (node (lf 12550774955) (lf 1144008871808499756) (lf 12550774955) (lf 12550774955)) (node (lf 5973286983) (lf 138003608600588) (lf 5973286983) (lf 5973286983)) (node (lf 16980517101) (lf 7969786151448175050766) (lf 16980517101) (lf 16980517101))) (node (node (lf 3422724115) (lf 3539315) (lf 3422724115) (lf 3422724115)) (node (lf 105015105872015) (lf 8043699249423435006004) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192781) (lf 1022425977802244128) (lf 62128917192781) (lf 62128917192781)) (node (lf 811091) (lf 999917874464882708) (lf 811091) (lf 811091))) (node (node (lf 120409073901723) (lf 1144016568860000314) (lf 120409073901723) (lf 120409073901723)) (node (lf 103915996881045) (lf 1144016568389992506) (lf 103915996881045) (lf 103915996881045)) (node (lf 1558312547386998810) (lf 140754334187576) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 9445872513900345131196) (lf 999917875270189088) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11476967587) (lf 1144040757645852679) (lf 11476967587) (lf 11476967587)) (node (lf 139100905971885) (lf 9298140910026889052236) (lf 139100905971885) (lf 139100905971885)) (node (lf 1071984270166999238) (lf 7231790286609372577804) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3178789) (lf 1153024870511509552) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204363) (lf 3244337) (lf 1153024871048380472) (lf 1204363)) (node (lf 8412526040113556504708) (lf 138549069316126) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200551768223) (lf 1035953265466703950) (lf 140200551768223) (lf 140200551768223)) (node (lf 15638241481) (lf 999900281741705228) (lf 15638241481) (lf 15638241481))) (node (node (lf 11610988683) (lf 3391835) (lf 11610988683) (lf 11610988683)) (node (lf 97318390292645) (lf 125356003328046) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302231115) (lf 140752723230734) (lf 5302231115) (lf 5302231115)) (node (lf 16175194343) (lf 1153035863346249742) (lf 16175194343) (lf 16175194343))) (node (node (lf 1302681) (lf 810734803271188510) (lf 1302681) (lf 1302681)) (node (lf 97318524526737) (lf 9298140896832749518900) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134419) (lf 124809469263908) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 999906879751094298) (lf 7852564533) (lf 7852564533))) (node (node (lf 1220749) (lf 15301910628) (lf 1220749) (lf 1220749)) (node (lf 1405154423310975000) (lf 15301640270) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 139652943790294) (lf 124809469476926) (lf 139652943790294) (lf 139652943790294)) (node (lf 141304291885296) (lf 1153024869706203172) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 319495) (lf 3473723) (lf 1153030368875036732) (lf 319495)) (node (lf 3288670247) (lf 9372026940224896368670) (lf 3288670247) (lf 3288670247)) (node (lf 55531042086981) (lf 9298239996915272777818) (lf 55531042086981) (lf 55531042086981)) (node (lf 109412288176133264657432618) (lf 140752387670028) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 86871083442314) (lf 3359079) (lf 86871083442314) (lf 86871083442314)) (node (lf 8707655931444491223180) (lf 1035923578652622894) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12248998395249496195084) (lf 124809469132820) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507192074417) (lf 8560009907512451268628) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1319065) (lf 1080958476085460999) (lf 1319065) (lf 1319065)) (node (lf 1482931) (lf 126456320278586) (lf 1482931) (lf 1482931)) (node (lf 1540295949585891398) (lf 140754334040102) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 16443449529) (lf 999890387479085088) (lf 16443449529) (lf 16443449529))) (node (node (lf 14966595743) (lf 126450682937351) (lf 14966595743) (lf 14966595743)) (node (lf 94905178124558541550600218) (lf 126458199326806) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892579) (lf 140752723689542) (lf 1892579) (lf 1892579)) (node (lf 3244301) (lf 1153018272770555942) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384581) (lf 3227975) (lf 8560226103384309628990) (lf 1384581)) (node (lf 12416589993) (lf 11543511084) (lf 12416589993) (lf 12416589993)) (node (lf 98531217785703672605851654) (lf 1022407284762116108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 7305649321597894688782) (lf 1941613) (lf 1941613))) (node (node (lf 10805715087) (lf 3285391) (lf 10805715087) (lf 10805715087)) (node (lf 91277957943849737030778894) (lf 112162266251316) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707800064226900869260) (lf 124809469181978) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8892402629997261095088) (lf 1153022669609173012) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671579275) (lf 98962489376775) (lf 10671579275) (lf 10671579275)) (node (lf 93091568025198314593337364) (lf 102261024522298) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287332377) (lf 846777891659677752) (lf 53332287332377) (lf 53332287332377)) (node (lf 2089211) (lf 999903581618815008) (lf 2089211) (lf 2089211))) (node (node (lf 1297054836638023696) (lf 125351037239303) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 68723570860077) (lf 131956697071716) (lf 68723570860077) (lf 68723570860077)) (node (lf 8707908163813707907236) (lf 127558584352872) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3195163) (lf 999917875672842278) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9597722763) (lf 3342673) (lf 1153035867104346182) (lf 9597722763)) (node (lf 11745452171) (lf 1135001672419639340) (lf 11745452171) (lf 11745452171)) (node (lf 7047028805) (lf 1022398488803180558) (lf 7047028805) (lf 7047028805)) (node (lf 15906676941) (lf 7305739393590442262542) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 3219847) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715651750) (lf 98962489589812) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901350691461298454544) (lf 138003608764448) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056437) (lf 7969714100451206758426) (lf 2056437) (lf 2056437))) (node (node (lf 10805797013) (lf 13690830855) (lf 10805797013) (lf 10805797013)) (node (lf 9002839869819446395028) (lf 9298239979323086733370) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967070923) (lf 891816086956720188) (lf 14967070923) (lf 14967070923)) (node (lf 14093884496544902529086) (lf 1153049058693939232) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1351717) (lf 6420241643651337650206) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 9298185946023162839116) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 999883789067042828) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 8560145030894435418160) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 548871) (lf 3260711) (lf 1153030368069730352) (lf 548871)) (node (lf 88255274378863047984037892) (lf 98966650126366) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1432213954964701214) (lf 139646433132622) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 62129454243881) (lf 7231862344203410636812) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11476787339) (lf 3359063) (lf 1153049061244076102) (lf 11476787339)) (node (lf 33538393350187) (lf 8043591159733843034158) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027399367) (lf 1022413881966198798) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 999902480899211278) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 3473789) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 1144013269854961716) (lf 1450033) (lf 1450033)) (node (lf 114912656949392) (lf 1022413883442593828) (lf 114912656949392) (lf 114912656949392)) (node (lf 2056403) (lf 7010555466210603302938) (lf 2056403) (lf 2056403))) (node (node (lf 1269909) (lf 1089620) (lf 1269909) (lf 1269909)) (node (lf 1515699) (lf 119860458373196) (lf 1515699) (lf 1515699)) (node (lf 122610245066907) (lf 122058407960636) (lf 122610245066907) (lf 122610245066907)) (node (lf 141304358887615) (lf 7674638258362913259556) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597603) (lf 3424565) (lf 999913478834225208) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 1080950779504345118) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13356277955) (lf 1144052852273938510) (lf 13356277955) (lf 13356277955)) (node (lf 909421) (lf 999902480764993548) (lf 909421) (lf 909421))) (node (node (lf 7527046280383705464964) (lf 3318163) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511141) (lf 918829986730311726) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980291) (lf 1022408384810631188) (lf 13758980291) (lf 13758980291)) (node (lf 17114718383) (lf 1153049057485979662) (lf 17114718383) (lf 17114718383))) (node (node (lf 1761427) (lf 1035914782559158279) (lf 1761427) (lf 1761427)) (node (lf 132503030833297) (lf 1144013269855109172) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972254741) (lf 1022418281623388198) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549861) (lf 8560226083593100328986) (lf 16980549861) (lf 16980549861))) (node (node (lf 18144022454287) (lf 16107217008) (lf 18144022454287) (lf 18144022454287)) (node (lf 1515701) (lf 14362001492) (lf 1515701) (lf 1515701)) (node (lf 1144036915530088606) (lf 1022431477776384068) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3514795) (lf 1153029267752779812) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598023) (lf 3309885) (lf 1044957171957956668) (lf 598023)) (node (lf 7046766629) (lf 7896017206044386557996) (lf 7046766629) (lf 7046766629)) (node (lf 125907571876035) (lf 1135039055815114848) (lf 125907571876035) (lf 125907571876035)) (node (lf 1941675) (lf 7969687072256372719630) (lf 1941675) (lf 1941675))) (node (node (lf 1140973581) (lf 3178857) (lf 1140973581) (lf 1140973581)) (node (lf 26941189349415) (lf 1026916379263762478) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082829) (lf 1022405086678351898) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057856721) (lf 8560027921910960783380) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12416458905) (lf 1135002772535476270) (lf 12416458905) (lf 12416458905)) (node (lf 1466531) (lf 918836585008037946) (lf 1466531) (lf 1466531)) (node (lf 14564384967) (lf 1022425978875985968) (lf 14564384967) (lf 14564384967)) (node (lf 140753864818904) (lf 7674638256163890004000) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 14966579355) (lf 6443139079) (lf 14966579355) (lf 14966579355)) (node (lf 105016045559963) (lf 125358956118106) (lf 105016045559963) (lf 105016045559963)) (node (lf 57731139018789) (lf 124809469624400) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211535) (lf 7969840207837843128358) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1384601) (lf 3457357) (lf 140752388079678) (lf 1384601)) (node (lf 3154485291) (lf 139649520484396) (lf 3154485291) (lf 3154485291)) (node (lf 126457260597442) (lf 1022420478901846028) (lf 126457260597442) (lf 126457260597442)) (node (lf 8389501029) (lf 7305658328797149446158) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940557) (lf 3482023) (lf 14026940557) (lf 14026940557)) (node (lf 97318524477583) (lf 12080382004) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920480632667160590) (lf 1022408385615937568) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 958563) (lf 7674701299961603538964) (lf 958563) (lf 958563))) (node (node (lf 12550627467) (lf 1144013269854748679) (lf 12550627467) (lf 12550627467)) (node (lf 103915996995749) (lf 9371909862027747311674) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564384969) (lf 936849884207251512) (lf 14564384969) (lf 14564384969)) (node (lf 14020088513050675347516) (lf 7969885240535582031904) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805829785) (lf 138546787385351) (lf 10805829785) (lf 10805829785)) (node (lf 103916399665325) (lf 139653412798566) (lf 103916399665325) (lf 103916399665325)) (node (lf 57731273252903) (lf 140754334580840) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178785) (lf 999900284157624368) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 286739) (lf 3440941) (lf 1153035865627951152) (lf 286739)) (node (lf 125905692565667) (lf 10603888670) (lf 125905692565667) (lf 125905692565667)) (node (lf 17114325179) (lf 1080983764853276750) (lf 17114325179) (lf 17114325179)) (node (lf 13282160193960348811304) (lf 7674593209172499939340) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7453250302387237781643) (lf 3490135) (lf 140752388227152) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 837765194645454894) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564270277) (lf 1022425976594284558) (lf 14564270277) (lf 14564270277)) (node (lf 7584210991) (lf 999903580410855438) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182836929063844724740) (lf 3383707) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 62125695672337) (lf 1080962874132299828) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080978823225868432) (lf 1130506871569350692) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1728691) (lf 1153018271965249562) (lf 1728691) (lf 1728691))) (node (node (lf 10805747853) (lf 14630469637) (lf 10805747853) (lf 10805747853)) (node (lf 1564851) (lf 131955086458956) (lf 1564851) (lf 1564851)) (node (lf 2072795) (lf 1044959920737026108) (lf 2072795) (lf 2072795)) (node (lf 1153061709118554302) (lf 6936804524210208047140) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 303109) (lf 3227961) (lf 7231979464182001549372) (lf 303109)) (node (lf 11745435815) (lf 981871586628550686) (lf 11745435815) (lf 11745435815)) (node (lf 14161600707) (lf 1035945568885276758) (lf 14161600707) (lf 14161600707)) (node (lf 909411) (lf 1153025967607234572) (lf 909411) (lf 909411))) (node (node (lf 81604190059559036492267526) (lf 3473761) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130304812916909) (lf 95663954706478) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698504331) (lf 1022420479438716948) (lf 14698504331) (lf 14698504331)) (node (lf 62129454063665) (lf 6051252713483388846100) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214797333) (lf 783720902088310828) (lf 2214797333) (lf 2214797333)) (node (lf 1080961229026328720) (lf 112162668904506) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12544308436063486623764) (lf 1022425978204897318) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523800663) (lf 140752387784730) (lf 8523800663) (lf 8523800663))) (node (node (lf 10551816850933027127310) (lf 17046683653) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 12416622745) (lf 15435874388) (lf 12416622745) (lf 12416622745)) (node (lf 193520556703776) (lf 140752723673156) (lf 193520556703776) (lf 193520556703776)) (node (lf 3211529) (lf 999917875538624548) (lf 3211529) (lf 3211529)))) (node (node (node (lf 598033) (lf 3547567) (lf 999906882167013438) (lf 598033)) (node (lf 11342766245) (lf 102266124582956) (lf 11342766245) (lf 11342766245)) (node (lf 8412634141899923931268) (lf 9372081028500401651824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958059) (lf 6493974567954688507918) (lf 1958059) (lf 1958059))) (node (node (lf 2214731789) (lf 3309929) (lf 2214731789) (lf 2214731789)) (node (lf 26941189316623) (lf 1144009971320225838) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 1022418280818081818) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057660081) (lf 7010555462912068419604) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 50031738740763) (lf 12080685108) (lf 50031738740763) (lf 50031738740763)) (node (lf 1482805) (lf 102260219166778) (lf 1482805) (lf 1482805)) (node (lf 14967038151) (lf 1022435874480783408) (lf 14967038151) (lf 14967038151)) (node (lf 140753059381432) (lf 6936804522011184791584) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 14966579343) (lf 1135024762768031830) (lf 14966579343) (lf 14966579343)) (node (lf 9224227824150620029082) (lf 139652607492186) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678076771388835266596) (lf 140752723771472) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178773) (lf 1153025969352065062) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1138699) (lf 3440975) (lf 999913479639531588) (lf 1138699)) (node (lf 3959775243) (lf 94564443078700) (lf 3959775243) (lf 3959775243)) (node (lf 1646665) (lf 1022431474018287628) (lf 1646665) (lf 1646665)) (node (lf 8389500973) (lf 6936768483318561112078) (lf 8389500973) (lf 8389500973))) (node (node (lf 7674638256168252850316) (lf 3424627) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 131403519221903) (lf 138550545711156) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750412361) (lf 1022420480244023328) (lf 53331750412361) (lf 53331750412361)) (node (lf 974947) (lf 999907978860085268) (lf 974947) (lf 974947))) (node (node (lf 120407194820755) (lf 102263507550266) (lf 120407194820755) (lf 120407194820755)) (node (lf 101716973625493) (lf 9371927876426256826426) (lf 101716973625493) (lf 101716973625493)) (node (lf 50033349713947) (lf 138003608961080) (lf 50033349713947) (lf 50033349713947)) (node (lf 1711436585663037500) (lf 999913477223612448) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 2617548835) (lf 1135033558861054054) (lf 2617548835) (lf 2617548835)) (node (lf 139100906021037) (lf 1026932871938031692) (lf 139100906021037) (lf 139100906021037)) (node (lf 131407277777063) (lf 7969633027961332547596) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293473) (lf 7674692308155511570480) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 1153049059767681072) (lf 1204357)) (node (lf 6641602578041397330052) (lf 125354929586206) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819226783) (lf 131948912312398) (lf 12819226783) (lf 12819226783)) (node (lf 16175145191) (lf 999895883695128588) (lf 16175145191) (lf 16175145191))) (node (node (lf 81000834017446539126980612) (lf 3293529) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651620) (lf 117659421818926) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638143177) (lf 124809469083662) (lf 15638143177) (lf 15638143177)) (node (lf 8523735119) (lf 999907978457432078) (lf 8523735119) (lf 8523735119))) (node (node (lf 12147925139) (lf 3506559) (lf 12147925139) (lf 12147925139)) (node (lf 11216124826914795094032) (lf 9298122882434240004148) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107619411) (lf 936838889090973732) (lf 6107619411) (lf 6107619411)) (node (lf 8389566549) (lf 7969849208440028119066) (lf 8389566549) (lf 8389566549))) (node (node (lf 1319053) (lf 1089632) (lf 1319053) (lf 1319053)) (node (lf 1515577) (lf 14362001486) (lf 1515577) (lf 1515577)) (node (lf 122610245099679) (lf 936853182742134846) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304359002353) (lf 7674692301558441803812) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1351813) (lf 3359035) (lf 999906882032795708) (lf 1351813)) (node (lf 1035923583082487970) (lf 1144001175227203614) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 46734412161093) (lf 1080983764853325914) (lf 46734412161093) (lf 46734412161093)) (node (lf 811083) (lf 1153035863212032012) (lf 811083) (lf 811083))) (node (node (lf 96217938927759) (lf 3424613) (lf 96217938927759) (lf 96217938927759)) (node (lf 130303739076749) (lf 1135002771931119662) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 936830092997951508) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510795824) (lf 7674566191972782178324) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5972959257) (lf 981879285692973100) (lf 5972959257) (lf 5972959257)) (node (lf 3959857203) (lf 119859250413626) (lf 3959857203) (lf 3959857203)) (node (lf 65426915254343) (lf 138003608813606) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248985273) (lf 6936714450018637217824) (lf 17248985273) (lf 17248985273))) (node (node (lf 122606352326811) (lf 1026932874152804428) (lf 122606352326811) (lf 122606352326811)) (node (lf 34638576115739) (lf 119861129461846) (lf 34638576115739) (lf 34638576115739)) (node (lf 811075) (lf 124809469542470) (lf 811075) (lf 811075)) (node (lf 3326217) (lf 7674638259462424887334) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760605869320014184452) (lf 3293509) (lf 1153030369009254462) (lf 79791760605869320014184452)) (node (lf 11879653541) (lf 11543412780) (lf 11879653541) (lf 11879653541)) (node (lf 1630279) (lf 1130484879725854732) (lf 1630279) (lf 1630279)) (node (lf 2056363) (lf 999887087736193038) (lf 2056363) (lf 2056363))) (node (node (lf 5436088337) (lf 3457387) (lf 5436088337) (lf 5436088337)) (node (lf 91277957943850287122169894) (lf 9372026949020989390894) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15906480325) (lf 1022425977399590938) (lf 15906480325) (lf 15906480325)) (node (lf 141303419117745) (lf 7674674278363839266836) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10404369013426501148682) (lf 98961684070407) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 33538661720085) (lf 1135009369000886330) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287348809) (lf 140752723509296) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007707) (lf 999902482107170848) (lf 1007707) (lf 1007707))) (node (node (lf 1318945) (lf 1135026961791287386) (lf 1318945) (lf 1318945)) (node (lf 1548349) (lf 16912449632) (lf 1548349) (lf 1548349)) (node (lf 134705543946405) (lf 1044959922616074328) (lf 134705543946405) (lf 134705543946405)) (node (lf 3293461) (lf 1153030367398641702) (lf 3293461) (lf 3293461)))) (node (node (node (lf 5033271307) (lf 3178833) (lf 7969930297422576746566) (lf 5033271307)) (node (lf 11611234443) (lf 9371909854331165917228) (lf 11611234443) (lf 11611234443)) (node (lf 7047028807) (lf 1044959917515800588) (lf 7047028807) (lf 7047028807)) (node (lf 16175177933) (lf 999895883829346318) (lf 16175177933) (lf 16175177933))) (node (node (lf 5570207763) (lf 3252619) (lf 5570207763) (lf 5570207763)) (node (lf 131403384938639) (lf 918833286473154612) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192777) (lf 1022431475360464928) (lf 62128917192777) (lf 62128917192777)) (node (lf 811059) (lf 1153040261795479572) (lf 811059) (lf 811059))) (node (node (lf 120409073868947) (lf 1144016568389681159) (lf 120409073868947) (lf 120409073868947)) (node (lf 6936804533563976614036) (lf 8855464078357723643962) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12765696388194831515674) (lf 855787289937690684) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2089087) (lf 1153040262600785952) (lf 2089087) (lf 2089087))) (node (node (lf 12013838499) (lf 1135039056419192944) (lf 12013838499) (lf 12013838499)) (node (lf 16980091061) (lf 1026932871938179148) (lf 16980091061) (lf 16980091061)) (node (lf 1071984270166999206) (lf 7674512144379207122956) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3195173) (lf 7231979457584931782704) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335435) (lf 3260721) (lf 7674701319752812838968) (lf 1335435)) (node (lf 8412526040113757855876) (lf 139648580960286) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1144019321196232862) (lf 1135032458745249870) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15638241449) (lf 1153022669072302092) (lf 15638241449) (lf 15638241449))) (node (node (lf 112711552835723) (lf 3440987) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915728511147) (lf 126455514972206) (lf 103915728511147) (lf 103915728511147)) (node (lf 5167996995) (lf 140754333843470) (lf 5167996995) (lf 5167996995)) (node (lf 17114734831) (lf 999917874062229518) (lf 17114734831) (lf 17114734831))) (node (node (lf 14429708441) (lf 837756396002066439) (lf 14429708441) (lf 14429708441)) (node (lf 132503030849709) (lf 1026919677798645812) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569923) (lf 1044959919126413348) (lf 14698569923) (lf 14698569923)) (node (lf 7852433461) (lf 1153029267081691162) (lf 7852433461) (lf 7852433461))) (node (node (lf 1548437) (lf 15301640199) (lf 1548437) (lf 1548437)) (node (lf 171527639466008) (lf 15435874382) (lf 171527639466008) (lf 171527639466008)) (node (lf 122610177982622) (lf 138003609010238) (lf 122610177982622) (lf 122610177982622)) (node (lf 3162371) (lf 7674701308757696561188) (lf 3162371) (lf 3162371)))) (node (node (node (lf 581639) (lf 3506491) (lf 999913479102660668) (lf 581639)) (node (lf 3825541159) (lf 95669054717996) (lf 3825541159) (lf 3825541159)) (node (lf 97926090784102505085681668) (lf 9372081016405773746266) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1958125) (lf 1153049057351761932) (lf 1958125) (lf 1958125))) (node (node (lf 95667176464522) (lf 3408231) (lf 95667176464522) (lf 95667176464522)) (node (lf 8707709976289488486540) (lf 1135002771931168814) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124497688531386380) (lf 138003608666132) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 141303419363537) (lf 1153009475469443092) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1515673) (lf 1135001673023848492) (lf 1515673) (lf 1515673)) (node (lf 12550840499) (lf 131953878499386) (lf 12550840499) (lf 12550840499)) (node (lf 122610110882003) (lf 1022418282294476848) (lf 122610110882003) (lf 122610110882003)) (node (lf 17248887001) (lf 1153012774809681952) (lf 17248887001) (lf 17248887001))) (node (node (lf 105014166282383) (lf 138547391594574) (lf 105014166282383) (lf 105014166282383)) (node (lf 94905178115550791936065562) (lf 131955757547606) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1859779) (lf 140754334302278) (lf 1859779) (lf 1859779)) (node (lf 3260685) (lf 999900283486535718) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1646725) (lf 3293511) (lf 1153035866567475262) (lf 1646725)) (node (lf 15637815465) (lf 125355869110316) (lf 15637815465) (lf 15637815465)) (node (lf 98531217821732469624815622) (lf 1022408384273760268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194661) (lf 7674584203072756809742) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456911) (lf 3375473) (lf 11879456911) (lf 11879456911)) (node (lf 97318524510375) (lf 12080234548) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535523106831) (lf 138003608715290) (lf 44535523106831) (lf 44535523106831)) (node (lf 9445818464107209818288) (lf 7674692292762348781588) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12550660251) (lf 1026919677798285319) (lf 12550660251) (lf 12550660251)) (node (lf 93091568025196665124454420) (lf 1080966172667183162) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103971162662587912732344344) (lf 1022420481854636088) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056411) (lf 1153025968949411872) (lf 2056411) (lf 2056411))) (node (node (lf 10625756950164884619280) (lf 126450683084807) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 68723570810925) (lf 138553766936676) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003056068993060733092) (lf 138004280361064) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244315) (lf 1153040263003439142) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10403029131) (lf 3375445) (lf 999917877820325958) (lf 10403029131)) (node (lf 12550758563) (lf 9371981911925203976236) (lf 12550758563) (lf 12550758563)) (node (lf 5973352521) (lf 1022401787338113038) (lf 5973352521) (lf 5973352521)) (node (lf 15906676909) (lf 999900281875922958) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 3375485) (lf 14161191059) (lf 14161191059)) (node (lf 8781442908838841073806) (lf 1026919677798498356) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553901350691461164236816) (lf 1044959918857977888) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007267) (lf 999887088541499418) (lf 2007267) (lf 2007267))) (node (node (lf 10805797005) (lf 638981) (lf 10805797005) (lf 10805797005)) (node (lf 9002857884217955877012) (lf 9372026955618059157562) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967070875) (lf 936852083230507068) (lf 14967070875) (lf 14967070875)) (node (lf 1720444884832141374) (lf 999890387747520548) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 55528894275619) (lf 94568603549726) (lf 55528894275619) (lf 55528894275619)) (node (lf 34638576082975) (lf 9298239989218691383372) (lf 34638576082975) (lf 34638576082975)) (node (lf 62129454243941) (lf 6493974566855176880140) (lf 62129454243941) (lf 62129454243941)) (node (lf 3326245) (lf 1153025970023153712) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p40405 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f7c1eb8d3ca3eb1ec447b887a9a7b185c31082610ea22f6c69e890f11fe1da43b5871923ea43b48ffc32700d934f63ae8be1121a46fa4dbcdd10caa00e401984dd1b6231ec25b89b68fef47cc32586fd0d561b6c36c874704ba03b4249814b1bce47fc14282ad054e31ec691802b048e480c30888c911fa1fdc10381ef1a7a2674881520388fa36c4900c03900d947fe3b091fd874e0fea3fcc8f70ff147ce382864b0ec21bf430c91f30db6176c15383faa3f7038403651f983420af28fbc14b00d947d65ef866f14bd47ce38287250c321d241b585daa3e30c7c8f7c6a1060147b685387170c561d922bcc3bd23be15e28f5c519085e11928f4c39523cf04048f2c13f0255478e0af90ad87da42b28f0c34d069645b28c4c75d0d4e46228efc841109e22928eec75d0d461e3a8edc0e903d5222e47c888aa3b31a34276863d236a1382439c8b310e5475e0a5825d23ab03b403651d3909e2102461c8e71185474648688370efb1d543be86f30771473e45585aca39b434c47f51cb8d660c1c17e51c98c8618fc20d8792a38f145c2b851c58eb2053c2ba51c3920622aa8e0c8ff10d7243c43551458b6a45128dfc72d0d221dea8dec0df017946ee22c85e8a2c722c48b15181892201b246ac89d11aa46023edc8fb0fb546e63f69127a24e015a8dbc7eb105f23dc41751b591aa240c4364897912e20ce4538832a367145c29d51b1823a01b28d7c68b0f5546b6345877a91af235c31e51ab8d3e1e328d4c6a105f945be3b0870f06960d348b7858a8f4b1e9448051a789da1ada8a8c757094219b48a851a584f6196a8d1d16d0cb51eae3ab88b10f56458a8d0c15f2325467e3b084130d4e1e4a8cdc6852335467613a83ed2337029415f47ab91361dec3d586e511fe1d928ccc90f1135458e3ab85750ae618cc8b147818eaa1e020bcc761050205e41e951978d2e1e02867d0cf10d522c63a9890d12221eac3d288ff113a465a3d3c7a7116144a602b91290741465e2ba85730c561ba43b251958aaa14ea8c9c761068a10341e7518b8cde462c3bd432f8ec210543c9432b865e018c19551918ec205d48af518f8eaa1d9440c918d8eaa1cb4348877c8bdb16d42f6476f8cda1c5c3b7518b90321daa8c4c4130f1d461e20c878ea30b095412785daa30716f42e08236a30315c437a863c91a71eac469863ca2ff18f416b88d5120620528bec63d11fe243c46948a38f4e228a8bdc66d22f31d548ba876522ef23fc3d5889b121a430a8bac4a50d2e1d5437286e90ef6142c2b85173920622728b8c4af22df12b4014516d8956129c014516b8ef6142e285889ca2d3023421881090051459e1f78683057545968a48912a2c71bc43bd51618b7e1704014515f8a32165c2c5515d8e5e1dea8adc90710cf239c43351598d66455e480890311c1455685088dea2a71a14883515192221e9444e890d0f5623fc3b286e90ae1453e3aa877ca29b16ec393867b0bb5452e2dd867f220d2066898890c8f531ea440c514991f223028a3c3ed079942a6854863ca28b11642f6514381ca0cc28a0c63d1142239c46b513f814a0b0289ec62d0c761adc16584e4a277144c29c477b8eaa1dea89cc571097e44de44d890f10c544d60af83d4a267226c898c90f11fd205e4738816a25f030c060801d00c204aa896c0f9023544ae1cf8057225320c4893c8dd0f6544961a481050e2117be213846685d317bc1748236a24700dc12781f304350e0601881330a4e04521bbc3770e060e020f0c12f01e6043c0f091218fa2055e47e87e882ab055c0048154a23f033c0ee511d81fe03f4388511b8002000c0a85119867e0f3288bc4870a113db629f87109ecf445c7b384731ed9445e23a847f1ec9445601a814300d9444e0f98219042e1cac1bd511183e60862887c72506f544361388273046d442e883865b0ebe05ea884c251049e0aea0fcc1f90505441e3b082750cb5441601982b709aa029a881c25300d944061248398a1ff09c434290fd8952196a87dc8fd103515262a48710a1f31b4428750f7891601b287acf7d0d5e3dca879c2ad066543c63ae8710a1df23f43fb50ed875e186457450eb828e07aa42dc8fb10b543a63a990e70aea0eec44d86eb0edb1eac47f876ca1cf1d4c41b883f0f561e9c47f88a30ae615d4374862b0ed906be1ff80ad035d439613a82c103160f4a871c75b0cf61c9c3ba50e1892a01b286fd0df0eda23fc3d5883711d60ee431c86faa1bf18a431686fb077223bc47c883aa1bb01842b550db90d218f43d388d8a1b3144c2aa8538a1af159c2a850d582de05cc01450d3921e20da868d0bd0b55433e48788a88a171e9448845058a0a019428550cd89d6127425f509fa13e162a865c4eb0b5d42ce2d9871d0cd642ca864c09103fa0b02863c5550b5543162dd85d8a1871d5434b84a50ef61bc42b850c1891e1d1a85fc14f078142f685088a8a1771c6433783df0ecd42e63aa877f0f021b943138766a16f244441cc903107142d619b83b8a167080c2e750b189d616aa857c755113622743d587a511fe24443b286270ef542b613a83d0a157053c13685730df20f02854c90311a9429e3ab85150ae1429621384850e461142851c757029e0ef2850c90f1219427e28f8521005142762de86a5046a17ea84dc42d08d9426624e845909c1425e03080670665) (ReplayFast.packedGroup 6 0x88418382d68ea326ac1a7805900ba0e043a8832922621e0c1fd803712660f7c1018f9c8f07016402e83290cce16cc38c8345106e26c449983df0406250c4d1869904ce1cb43c183fd080a248489a864f0db617f42e588b5116e243c47c88bd101e17ac16682968f07199c3a980371f46268c39689430d32017400c82370b66016400a840d017624844f785fd0b9622d4487890d0f0527be4d1801b006e017c4c08467015a27ba898c6170d3a1b6a41bc40f128d1d464d586670e321d4c1c08751128e26c44a1914712d20f6c1368337080220da819c76722624742817d02f206521c64738870a05f171c8175147868a09d48a351f3806a00cc00b8015034615fc0bd475193560ff433387190ea6250c3a8896907b609b419b883787721db63b688369cc3149c9184d758e4a35d23a8c033006e1d4272ec035006e0cfc1f4837e91730d6c45c88e71051396e1fd8f9c9bcf00cc01b831f04e20af26edc2971ba322dc47c880e9b7f193c36f4db1902e20f26bac035006e0cf41d3837c9a47080c6864d0f847634e2681d22900ad31ee17182eb07a927be72d8e610bce39724dfc0572452026a3a8c2750ea125ce02c805d0651251e34f878e926f1a742fb49358b3646aa46ac5530b55226e44d890f115216aa460d13709751fde2dd87f69127230447c886e90f30d141ca47f78e4618642ec475187da0b021c0c381006600dc6f386170bfa1fdc3af875d0ea2195c325876110f213a436a82bd11aa24d44498940926b199c3af8893126a45e449b48d58b66275c4fc897313de24fc4df82690e5a1a4433584a511aa240c43688bf122213942f5878301520b5411082ff128d224e0198037112526de47388b89127356c691828f18f521e61c080330072195426e8033007225ec6e88db1096e31ea43bc6910bd11ec647b87b100ad1eee8fa805689fb28042008a0887030e0437e920f1bce188c3258d0f0dbe1fdc91c86170d56340c27e87450f76050403647d180ae26dc10247c5916e23e448247bb9aea04d46e880d701ca037c1918c7b193e01c401d87bb01621f1447d87e7223d1eee3ae8761034a06ac20f8da289fb374437e92391a06035c3a58ddb08fe04dc2d484fd10f621dc43c88f711f623f444987c50f7615942b185350fa211a42138db1006210f42938cc5222a067406f8c7b193e01c404a47d18a6a1d7c3ae8dbf007e378c09f806d01ca037c63d8c9f00e2169c0d280b087031bf49078de70c46192c68786df2472185c3558dd11a06035c901874b1bb604dc2d4838108d647ca1c0cdd11bb611fc29a85631126224447b88fd10f61f4427f838123e747cc06f9232870312cc23385ef004236c425b8c7b01ca029c0d082a9033a364c6918cc506ae0e02901d2030ad201b406f91f30a86378a91dc2e5046d48e6902874b2403051c90048ed920623b437d51f39ba236fc26f8c9e9a1f379c9078d0f23e548de91a8a4f07b6290291ac3dd07be2b628f9c6fd23e61d2c3119233875601b23d9c7b300ad48c69168111245f2244915c8fd0fa1343e90787f71bce343c8f986d50bfa031407380eb01c248aa87dc7bb21f60c62916c47b0ac948ae38a86670b661d446ad8ddb1a0631ec64f8137005601c401d8765120e239c45c85cb0b92090c147847b00ae024c914d2130f5d489e44988f7243f1fac0f251f38ebe489c311875f0eba47ca687cde70c46483c3af875d0c961bf468786df243e1d2c91491f380da15a48f952298a061d7c2c952278a06164a912c317073e488e417881c82af055c3dd521f8c96343c36f8de70c46483c32b921f07fa0eac03680e106021d743b08b4124432fb42008aa291df23e447786faa43f0e2c6d1521da3f20aea90dc8f7112548663f3921791f61f12876c1df112623dc3f54d0f9bce1fdc90786fd21da1d2c1d586230dfa1d2c1d3806d0b861d84193821f16821d841fd8a6515de0f641018d0ea1db43b43ae8beca42b21e4909c8fd0f7543b63b08b411bce483c31190ed1b4610040a0806d06462a8a876d20f0fee170c6f386d50c46378c87686170ebe1d7432a82e5046e009c2ce856900da1144072920789ba164a876c6230e8a1d7c3ae876121da368c90381d10b41481e2b4806d0ad60c8c094841ea40b0524900c0e900d943b638483fd0729379e3fb920f0c961bf436d86d90e92481412e80ed00da00dc01c8de71a46171c6d847f7a41e1c1432586fd21da1fdc30c86db0db217643a4825d01da48023fbd20f0c96481c3fb825d2423188c36d520f8c961bf431086d9241b124c3a347f7a1da1fdc9088bdf0ec2364c9068327241d484687687f70cae192c3b086df17be364c90680e7057e483e59d83dd14bd48364ce806ca41703ac0365207a1da1fdc37e87490c4618846c9920b240e0f6c5ef520b8ec22cea903c7090dfa2ba41bd8bdf006a195c1ee8a5f00da0c9c05082bea1db1fdc38487610dfa481430c8d9321da1d2c6ba814506f633141a98ae8a1db18645ef861921d9481637e874702961d22876d0ed07b62cea3fbc6fd0fee1d24310874b240a481a904c5450ad5481e2b585451bc5481637e87f70e9615a4901c75f0eba47ce2ce8de29a7b015c10389b7a1de1eba3fbc7f70e8a18848f989b70c961b7c6ed8bad033e33142938db10072133422a47b38f66044446e87d4936f47cc3fb86d5136e)) (q (ReplayFast.packedGroup 6 0xf4a957c7af1012089229cc5391116227a956c8210f5d4aae12087b0a55309ec1e652a7a53615d2420c40310822272952c33707754a8e04280c2a5431ebc4108316a30f19a48c3529fa3a2437a94ec21506f14a6e8998766a53319bc3b348fda2e61e9447e5297887a1554289871b0a554a5639390c4a52702148de5291810a02f2947c6a70f194a362e4928b8a564a2644288baa50f19b43b248f389d623ca942d1330ec94a0e07080c0a50321c4450527f834e16ba93ec7a70b5549ee28b9279894215c2929c90710e2490a922c257043d48063908748a3db097c31251d9894a15c28e8c52b1102227a8e3c4a10ae946ee3d788210631462e336918ea30f10f42e4513f84da0f02437c86f227b222c29c513981be0302889c26711a143ce4518570a1cb04d489550df8942429a85fc71d23a126fe01589be8af31d642bc50ab893a476284fc69b227942663ab913898f71d84872493587fe42aa487c75321bd24362dd924492071d4c8c548fd8ea647b247dc75f213d23e601b91128bb316ec2ec48f78e6246ea47ac759217d23ce349909891e316d492948378eba20da475c75d230d239e3b08c7a91cb1d6448648778b6a21da46ec75d1269236e12e920091af1d5c8e348cd8d0a44fa465c0e521e50ef63ac83bc8b9316cc2e4410f805a043a2f4c5b50bd1081e0178206841300bc1044205805e0812220c031088110fe018843e888700c422140978056025a04cc02b0131024e0158092812b00ac04a409b8056026a089c02d022502be01d80ae816700ec05940b1807602c2113c03d044d08a601e8228844b00f4112422d807a08b208ac02d022911160188444841700bc105422b807a08aa088c02d0221117601f845c88bf00fc22f445b807e116a3bfc7550efd17ae2da85ea90cb240c43247f1921e1fc23dac90f0f69221e487888680272374009485591ba2152403c8dd100d1fee46e87fa8f7f23743df48b391ba233240fc8dd103d217647b88ca90a723dc429480591ee20123e9c8f70fa5213e47b885c83e3213c0f84813909e204a3f2c84f0fc9223e459888e910b22cc4424869916621a2468c8e711ad22de47388e4904f23e4413488191f2220242cc8f9116d21364268858919f21344684899909a226243ec84d10f921864268860914f229c467484b914e212a423c8a7108d208645388209013229c40447fd914e1ff23d0c8fd0f41214647e8850908723f442147dd91fa1f723cfc8fb0f3d212647d8848900323ec40046fb91ea1bea46cc8f30df51fce47886fa8fe323ac37d463d91b618f23dbc8d90c7907c63f981f08f6b1fc40f840578f6e015a3d7c7b500ad1eb63d780568f471eb402b40138f46004a3d0c7a1002549de21e86690e36130404882c103fa173a420c841109e49d648c914e913b100c0a783bb0df21d541de863b0de618d48a78911120622742bb51978eaa465a1dcc75907710f063ac83c087771d641dd43bf8eb20efa3b2c7530ec91dae3a9876a8aeb1d5c2ba45718eae15c22b9c7570ae515de3ab85768b9716cc2e545cd8b6617322e7c5b30b9d251e3ae8946926f16f449b519d8d0a46721c0c75b070142b63b090aca3c71d848f151f184e247c28d5c75d23550ba612882e8a30b16ec8c2512d806a44b28b3c27522cd49ce34b915ca2bf1d7c8af51198ec24462888c24f2221441607391048f231d743c8478f8eba1e3a3c6c75d0f191e4e3ae8792843300dc10c43d58ec20f522c5c75f0b1507ee2e081fa886716fc21945fb8b7a17ea053c033014d046e01a811a8bb716ec2ed45df8b76177a2fcc5bd0bf117de2de85f68beb16f42fa4217806e085a10fc037043d086e01b821a843b00dc10e444f8072113a226c0390899114e01c845288a300e42284455807211521e6c76107990f3e3b083ce87a31d841e843d38ec20f4a85dc753217517762dd85dc8bc316ec2f047758eb61dd261fc753187d1fde33987f69bcf19e46f350a5807242928dad1b50c7949c6148828d1c191e7e3cf8012a4df02ec043926d8112196a935c057021e48ac3d74f059e0a3cfc0d38e6ca4d33f8c3578fdaa4cf3a9c0d38f30a4cb2fa4551830914c9498e23485bf085e1c42930c653050209fc388925f8a361474014525d9eb241042d49044a4b7194c92d4e61826600c4730525b8ca2023c8b0525983a20e5292bc4310962495600e8522a4a71a442f5525181c2492a927c42d08cd493637f8746a497022405e42df85c20b7c1ca48bd8b7a08d445e52498e4618643a352478cd6080c14b4c3f8eae1d5461f52458b82194c10d82bc989716cc2da8c4aa487127427584e49f9f3a441678fcea47f0eac91f45d98e4643042ec5241828204fc3a5523f875201b291ecbe508b22f02918c62307521d22914cf391d760d547aa4e419de2390426f8eeea41f3a3c82d84df20a91db63a9876ca387428445a4901a3862402819c7532065480e098912aa3eb1c042a0874aa3a316cc45a88250b960d6c2fe83970e91451e38a86670ecf1d4c3b34e5b8b7a22f23a8c9ef0ea2379c4d580390fee00dc1a7899d12660f7c1018e5b0ea20e0413d834508160f340c683d4a26b20a4408c8e7102142d67ce8ee506aa40727d1c4a5214d1d463a889ef9aea253a3b4c7530ed1243613690b4917b185c49b4783853e196a3a8c0390fee1d444ce42d7a262) (q (ReplayFast.packedGroup 6 0x4ebaa24c33104ba097c3a7544784ba0cc2a22c48b08d54d7e342935ea88721343ec544181e64ffa69ec6af2129181601786050bfe34f2a1fc06b00c61432a1ec5ff088145663309158a87711dc3d8543981da1434a1bc06b066150d619e8394a8671a9411a85f6a863191432c82ba89ab131c26a865aa85f150c2b5542d89b21132a15c8c30fe54f8e06d93e2a85317542284107820e1c42a13c33d0e2150960fb821aa847174c10d47fd80a6013c02a82050ffa1f5c3e09421821e0024049541f8f7a026aa0ec3870e21506e1c88710a8331ff43e0541781e60442a0ac54f08c9504e266844ca82348ac088540f84125036114940b90021fd2a04c7fd0fad500603894008f8f484c3e354078cfe196c15285daa80b01842835403869200a2a00c0b10f8e484c04a53ff80e6024c0a993fd8fb61ee29fdc07d01b602f29fcc75927ee1df6468883d122a1df29fbc6ef0dee4fd68a793f3a16e0ee29f8c257043545668ac8764a7df096410c53ed81d243aa8c0c03923014fae2ea845498af00b40158c56a7d31d843ad93e7a46e2bbc9f2ca6507b22d029f1c07d014d4f8629187108de71bcc1dc53df871224da9eec0cb01923d1a9edc0d7019a393a9ecc02d006200bc76153d7847a08aa9eac47f1b954f4e3d788a70c2121de396918d22ca21da9e8c1ef04094f3e1548218a79b33041ab8d1ea7770bac06f8328a70b1c548c74b0f807200cc26e4a6ba77616342c7857b0afe29ac9e68be9161e4f3c47f90a127464e129e7d287171d4f361f493c4a7971e049e4d0bd0b5d29ae5358beaa78f19bc3b553c58ec20cfc39283d30ca61c429c3c761270d4eb61a293aca787144c297535581ba0302535ca6b26aa4f062c78bca94d74eec2ca857f0b1a4cf43c48be9269642b453589090f4e2f545df8ba117622e3c9dfc4eb218d4d3613d934ca77b091c89353bba6aa2f2a535cb0f14d54ee638b9298a71f0d14207938f27214ede1e8864f0f1d4ed61a2840f079d4ece3349350a7631efc3ea53af80c20cc29d6c40b04f60f529d5c4a109814ea689388950ac14e9e3908746a74b49841e653a3868a102c9a253a18cda1daa9cfc10102554e76378939b8c6615c29a2c27b268a4aa29ccc3a726ed4e5e13a83ed07994e5648b89090f021dfc31393938dca1d925a4cb5509d62d229c8c40f0f1d4e3e32783d4a71b09b4851538b88062cfa9c4c6830ee94e1e1a28710a5bb154c96e536f8e4a4dba9aad3550ada06942d15385a6fa2a829bfc8a51146474c48b937ea707080c38e85caa70318ec1e0537f88061e043bf86350de60f029bec40526f14dee1ed88e4a6f31a643c05377867a443a9bac7330be929ae5358764a6d71c5c3b453598e521dd298cd31926374c6c3ba5355a6aa4dac9ac5355a6aa2cfc4758aa11762053c28a857317424d7645287e526b923ae35388eaa6e71c843a5537187fe09b447a536f874e1d2a9b6c3ff04da22948e988f4a6d74d545d88b3f26d31c5c28a814f0ae6228c48487650ed2199c33783d707b62f745318aed26cf1cac10a9365867a0e9c1bc536384e20afa9b0c27106014d761ff935ca6bf09c432d535d829e02b40d8535b829e0efa9aad355267a4d663ca8be8a6ab0d142079354a6af080c1ad535597621c5c9aa88ff23323e8c5d053558ed21d941eb866f079a09d4531533d881e0d1499e878e94d719b453553538a2a15ca9a8c43d0b9d4d3e10a837ea69b0fa488c4af995f213ac581534b87d24cc29a4c33f24c244629a3c4a50d36139a9a2c18d07a94a76395929ca6871d9440c877ea68349841e9533f8e56431231bc6370ae12fee3368bfaa67b193c99dc3d5031a0f3299cc66f0ec92c3e38c8717161d4cde336929aa66b08542ed4a6b8cde29aa999c18707a54cc619f83cea65f22c43bf51138d36444a996c14f078218ec8e2532b860e0b6a994c7190ed10b6e056869b05b518a63148764a64f21143e9810ea64b1fc447f532381ae46e68dc81dca64302b434d9242a32b144c8ca531f8cb20afa98ec4a5015a1a6c272531b8c7e1e3a98cc7030f1e193c1e653178d4e1e3a98ac62f0ef54c4e8998574a623488c18c530f867e0dea95ac3ed25690ad615a865aa5fb1a5c8cb84eb25fa490a986d22b0f594c2e10a93098cfe1782983c717250e44cc86f53058c561d92981c269066e0efa980c5130a5516b685e85aca5ff09d41e652fd835616ba97dc33f0e214be638b85550ed24bde48085ac8f771eec27d52f58cce1c543b252f3810e030a978c27522314b7e28a92dea5cf1c5c397855525ce16b2977c71125db10ac22652eb8d461e32857d0af0ae218ac319876510321dea974c71f11dd4b7e38b88fd215e15c448892dea5cf22ac45487a521424b963b292e38c4e1dea970d0a10ae24b7e319877aa5bb17f43a352db8bfa115c2fa52d9914615ca96bc8190ecd4b5635285f4a5a707dc10b52d1910a2422965c3db25954b3e2138464a59b4a1c275927da4fa2422965c767239a0eea964c6690aaa1c6c289843d0a5612ec441c86711054b1e4848764a58b45cc2b852c38e2e4a1a960c55521114afe21f884d00ad176630e85d8889719f422590c4a57b23b448848d99146236294ac67b25294a7e21e929ea577021405d52b98e42480424b874aa56f098431252b584ea0f4a959c555239f23f48e752b187d2) (ReplayFast.packedGroup 6 0x62c16082bf2aba0d3c1bd874319f2546c0998114aae716ec2df845319e6194cabc955703160b0415f93992ab9555e65185bb0b7e114c6798cef0e1a1bfc66381a301e6555c672837f06ae55dc67587410e8633fca8d9572aaef33bc1ab8131048a519aaabcca30b7616fc2298cf319de0aa4ab68ce919ce00f411e95770672555c67555779946331c07985bb0b7e114c679870d0dfe0d3c1bd87410e8633fc67c847d026649ac06c9576aaf30a140ce8c5b2aea55de2828cf6aaeb12dc069809aaae7171c586557186a604c40875565aaca554e0789160aa9f553c6d684791b95343eaa98d0f1a3d55be1ab93d0908b04dc0978cba87cb1ec442283e4aadb1c342dd86ff22460e341bd556baa8e363c6a18d5f19a632bc6bd824b01aa0ce409780f308fa0d3c08787d5224e00f41c68d2aaad3036c03e80baaacf00dc01982c0aacb04bcaac9327a64e0f92ab1c83107415586067955f80e6024aaaec5bb0b824fc2aadc0d90196324aaacd559195e0d44652555986a60d54686555786a654aaaaacd810b523612aa9c24704823412aa8c031005e344aaa7c48108fa369a3e8c1ef0fa1552eaa587acaa9b033c06b8c6ea84348aca10554ba4560452aa4c4d908a5551e01680311965551606f82eb066154e606b812f005a1f543eb9127108e1204a9c526b805a49aaaa1c36f067155066e585a91bad54fe329848728960b0415f803704b203b4919553d807a00ec642553b80fa02faa88c6af2a2134e6a9d8d53047a34e2a9dc24b04823492a9cc3e51b1d278e01e89e31a7154de67d95359b8e16a46e95533997616a465c55318daa4adaa94c0cf00e654a2a97c0f31cc154b6468883d077d54ae5708ae9087a2b72a94c0932a4f055c0ef43398b76170419c55259ad2358c25b8c62999f333c66483551941548e2e38cf2aa4303548dd551f8b76170412d821aa51b19a421e928caa3b13d421e8da6aa3733cc2938cf8aa3316ec2df8450aa2f016403180e701da2432a89d51319cd545645387aeaa27179c67a5511859e2082a87cdd91b9e16a4680550d899a12342275503806a540aa85cd1f19820d546b855099a12171c6b149e38b7616f44ee89df0bfe278aa78c7b129e14ab69568310aa0f448c17e550581ce141a906c6210db105ce37f8495241905be0b9816f22c10ce612c821a84d733ac67283551945088e0e7830483ff0c7c36d41f184d6088c0ff833903e1540e07d807f22c154062dd85bd00d2019c31254ff914a474c1dd54fd8a0e1b7aa7dc797235553e622c8dbaa66b125436a90a581da14320b2c16902ca00a274ac72b2669225e1cf88970ac13a063d788332201398e31f8647060120d630688cf106a0e7a721d12329da327e33f90c492bf327c392803d1cda0e347408c9f007e3a648968e431cc63a8485287230e723a54891895f1d4d398e8968e43007a39b41c68e81193e398c29394f91d29398e01e8e6d12ae0d547318723224553e664f803f214a3a62a7bc42708a153d642a889492bf398c1aa85c712bd327e01e8e6d007e3a6464f94f50a8e12241c8838d0e92498e2f89262a9eb00f4a778e6ca9e7153438841e383c61fa4915810ea9e31fac0f154ef871a1d2a896c13b225953b60f982169f670b547d954eb869609fc1e654e98bc2096c8624aa789ea13c455354e78cfa11242f054e58d0a0b029bad3750e21538e7138f99051e3fcaa70c0e501da1372a6fc7370e21537636786c30cb5536e0ba916f29ad5366a6a83d2a9af05d4a6a83d4a2df1c3c8b754d58cb209fc14088faa9a7103c3c954d184b2087aa55ce5b2262533c12894aaa99f1a7430b86d8a6b319d41f59358a99b1cbc28b90aea66f4cdc93d54cba5ae1dea371c517298d1b86371863f0dc123de2da88f6a99304f409554c78eca531689991d8a987226c8ec54c18d0e1e3a93fc4f1094a1a343308765120e23fc484887123321e9c272927f0ae918161238604a97f16543c954bd920e22dc358516f8b1612bc8b754bb8a32154290fc7b1243d52e624e84e0a96f46440ba865907a952d68e08764a96742848df54b18952457aa57c257065152b606883110126484c40d54ab81da0ca2a54d14f0c6a0ee2a53c3450799529625d84e90db1528e46887f2a94326dc45045c98b9212eca4fc8691175430622a8491218152762488454a93718543a6549988b249cc48a887109c1525e8ec88a312121daa456c8ad0b5552563ae9426a9271a2c33184f50d61524613483b8a91f17f418386b2a91b0524a45c0eb03d552261a1811706f5521e16182bf041a09dc0145485a1421deaa41c71929030f6c3b35155a2aa1deaa3fc1450ad54cd633f9334a6931d849a4547d8e2e1d92a3dd475028204ac2a0838f28e551e620d812aa8ef188c3a8806ca8eb040c08294738e721c42a38c2d5044951be1aa82048f9b21843e6546d8282151c095546b8c7e193426e44db8bf61892265c4db0996196aa34c34b04fe0f4aa33c10f0732519641987d6a88711c42118111288610faa31c5e7044d518616280baa8bf00ac06987a2a8bb1254287945b8d8e1aec32d522780aa014402692270abd51661b7811aa8af1cac2f054558d461e4a410c7af10420c52a29c5a92125181601e802f03de181411388010fea1e8c3048206a8a310fca27c84d0f855136076850ea897039c28653af80ce)))) (q (q (ReplayFast.packedGroup 6 0x85446694e704ee09cc0148343022e0dfab38d5d10be959be8ef83beacdb189c31693f4a3ef09748fb566b84ae0aa4199566984ae085ab00c44d2c021142b33c47f01b21e8ab32c40b256a0ca2b31c48708d559860e19290acbf073c941533f842e4cfc10c565d80d6019419486a10665596e12085c72cb307bc10355658e46176a936c0df017e5594936405580aa013404d944fa89e1102b2bc00d016559562f88466aca70384b28c1cb25214fae24893eaac9f175410d564d82721ec2b25d11129da1cac22556498cf21b72b23c03110a61ec4003843eac8b037c95d415782ae0792b21c1a72a7d590640f87ecac7f038405f560781ce581a870c25f21c158f6046808b0cb558ee1a08028ac73009c10c563781c2141ab1ac6770cb558ce0bb8028ac6319b425084baa41704f490554f5a9ea10fa8d5c79923554bee3b092faac5f1a9c20e878eac5b4ad4883962b82ce058c8b05629ab1e037c9375627893a12ea376d1570d6d0c0e243846685f70c0c32782fa8c7b1bbc376863cac4b10349a556238b6a1a2446956218c2a50cab0fc9190f01587648389b70b9d586e1a292a8ac33037494854d78e1e15eca6b56178cc2520ab0ac09f04ee023ab09ce9f2112137c83f56118b321e42b07c54f0255583690995caac1719cc2ed5609804a1192b03c4cf014d5816033806303d5580e0389602abd70b54af55603818e0252ad1c4b32b45580633e85da854b0a9432d55ff83de0892a93d527012957f6244806cab3301e4acc55fb8e7a4472afcc1ad2b3157de24684cf2a0957d60e793faabe7218402b55f189660252af7c6ab0a0957b607080bcabd7179c11555e38e6a4492a17c489029250baa9cc07301a6340cae6410986aa54e2083c109020d0b0e24b95e285730ae432382c2abd3134ca8255e789665412af2c0252851578e0a49594a8231584a088890abc30794a1087e8a9eb53d42af55df890e1192aeec73b0e21576e2488450abb3037405e55d7833a0afaaeac217193e086aae9c48b08c956deadb810eaba3109c242844cab9f123c2b555cd81a612dc04a55cb80e6025222dc47308b55726130806cab8f05240f555c583664e7aae1c071018e02c2ae0c1a503d556fe30c86730db556f6892812aab7707748db839eab730444adbd22b2b6b1fa40ee438f871e1c42ad9c799128d56c62448464ab5f070cacb55ad81f2073409555ab87061c42ad4c25b21ed50ee01f943a802f005c03655a7802a01b21b8c37106c61c42acfc1c72b3d50869099420822b519408a55a5a24a560aad1c49301d6141a87cc429089d0dce24a90f886cb046c1b283730e215686097941681070204041865aab3f1514acb520989260504904559d8baa113aa14c4912851566e16a80aea9db093ca76559989be02c23d9c02d0f65565e0a0939eab2b00cc071806cab27124c28755918856114aac7c2e305de196aac6c1c7273d131e07384c70106029aa0cc09928324f42ac5c0f306aa043a04bc28f012d562603080690a1a19dc2835587847e0e62ac2c5d32245560e0a085450255560601e84770bce1ebcabfc809045155f6032806308a255ee013821aa45f0444917855eaaf3152c082812aaaef11ac23680652ae7008405f50dd80ca4372ab6c23b03de0822ab5c26104b2176aab2c08705c602fa890c1df22420442967c485259d438607690e0aab30b9c11b801f017d555e018847b224d504e2469412aa7f01e4057553d98de16a46384d9b9b3616a46cc54c3810a45823faccdb0b5233623b1c6532aad0f961d3833887c70f8c34186ff07f21dd43ca879b0ca6559c38685bb0b7e1d8c2c8858f08a60f943fa82c12aba095c9cc818706de045c92d949981be0cc4993c2eb05ce0e52589c51529851fd62dd85bf08a60f9432995670e1a1bfc142818b014202740ce82a9256a0dfc3fa916116260e2c09181270b42367456c8af10806281a589c6ff0e1a0dfca9e85bb0b7e114c5894b199ad216a46b54b13a2c203c437f870d06fe16ec2de812702464c9c2d091ed0e7e1254a9a8af716262c8c5938b2116322bf4250868b09da5262a9ec5bb0b7e114ca958cb2a64f04bc08787d50fae1fec41993271a1a55946845327a64e54e6122839ca64f35c4a84824704151fd61548cab0e820e343fa4cabaab234246af835719551fd6aa582a92ab2551c3299567050a343c9938cc11966329c6558ca50b8e00f40f7825d0e86081c19888450fea43bc16288010f5a518c06b8cb52a7e32e2993d1610246049c2d08d1d06ae36221f2c6532ace16ec2e086ff050a0afc15d818b013a0674ab6954707ca0ce4a8f821b0e9a34e4aa5806b00ce4584a25856b01e204942a28cbd27f654f49938d6d06a63622993c12f021e1f54a9c912724d7032464943e5aa8e1c3437f834f06f60e5c3a087432ad634e4422954b07ca4c9c6a28cd51a5a0354079803d24d5552e237944b2a9d4c9e422954707ca4c9c66d8ccb199a149c01e80d52a950f966548ca701aa00f41f2532781e64c9a1f1c3e30d060fe4ab98193273155ce32981972aaf0b04aae82be908f1abc67b47c1994604cc67c43e387f233bc34186ff0eea1e6c3299567050a1d8c2c895730f82211caab8187033a331c16082bf04ae55741a7811707c60ecc678954524b5555eab987bd0fa616ec2df84530ca61c3437f8ca32aae) (q (ReplayFast.packedGroup 6 0x1a84b4d57a184a20ca2bcfc75d0d4e4692bcec5992f055e6e2ca8790a86f0194a1b57998b361e42bcbd2851f455e562ca878caf27106c3c757918836251ab5bc599082a05d4b5b578f8f120f52bc6c3f32f115e2e8ef9352af130c7cbc3c27123355e161f9833f04ea58b4466820d2cf55e0e20d8792af03123422a577f88365df62cd879287df0fbcb4e441387d6104a97fc3ef25fd5dee1f8961aaef30fc4b3ec2752cf95dde13888cc874b0cf408c83a506f55dd635185f4aee7123c22a50dba1b6589ab52c6a72d495dae45b88aead4b166cbb55457807200dc2f042118422515a209c4132d495dc620a9764aedf10548f1576d8d4e5dae20e8792a53f145494f41438286046abb4c16b04f6161abb3c5b50d261294468416dad5a05c40b69160aecb057c9a5576386865d86328871089e71c9419f92610b0d10de21b84f286870d041a1575f8aa65d5294ec3f325395d76b1d871089e713cc25d575b8e2e1d4c289970caeb318e437b83b8aeaf17f4baa548f8d5e41928b8c01f068e45c411881f50c9a5afa119c233291d5d5639283a70e995d4e453860c8883171c22057518e4653a2958c7010e99161e19f92b082ef05dc2c39161270d5d3e21e9626ae9b05d4b56574b84f65d2620883d0ae8f0cfcb555723887a5c8aba2c7030e995d0e24e88d0ae831a6c468573f8cb20af2b9ec4a1097d5cee0b596a0a42b485427c5739868a0f52b9bc1f3046d5cd6018802b0985486690c81deaa4f01cc0679526ae6719f4862573181e6043a0f1c0f3025e078ab97c02d006214c243dc87b10a61102b96c67d0bb95cae1a2840f2d6d5ca620796b8ae4f053cb74570d8b6a5c32b92c4ed2c4d5c8e29893ab021602440d153658e4a4d92b90c8c311ed46c60ea80b723615c7e2da869311a15c768ef83bcae37146438857198d26234ab8bc027089253a2b8ac41727f55c4e31d83bcae231a34b885289a51214c2b88c4ed0d615c3eb3796e2ae1b1cc4477570b8d4617dab84c759113e229447791d30c720f02b83c48f089915e60a785788853539c21456f38eb2053c25096f2ae0b191432c82c0adff10acb7f44298b7619fc98584292dfd5c0e01b803305715bf635384190f25515ea2b96fd0bb55c0621596fcadff4c2c74a96fd892211325fec6630cbe2ff2b7dc02502f54d3e395934ea1fb19dc87e56f980ce018419456f7893a1302b7ac0e5014d5bce8a096e2ade3060c16056ef8ce22342b76c25d06515bae10682c09e8b149c7a252f187ce4bc2b74c515094a15da8d3c68d234d5b9e13d83d0adcb53548b783d2ad6f5adc1ea56e18e3610f4b7096e38a2a5b8a93bc9b710ce49dab71c4a10aed5b86a5085ce885310a432d56df8852114ab6ec48f08a15b6e34786b284230844014561b8816586ab6cd4e92d761132b6bc42908995b560a2811a88c7118c01456d384a608dab68c64d0b155b3e8a08576ad9b116483f56cb828204aab64c25f06655b1e1998300ad8b14542bb56c381da0ccab60c4310a455afe17e91bd06095af601080bcad7753a403584912d7546168c28236ad77085c2ed56b9a94e5ade327879291db1d5c28a88ecad6b037c19956b382be5ab2b58d4d522de0f52a74c5e129d2085ab57c15f27595ab61a2840d07a95aae13d841107a94b168ae8517258a2442b54c8d311bd5a9e33c86dea3cb08d4b4b8395004a4792a47c6a505fa523c2fb56a584f64462a6cc17529b15a8e07c812aa2e309e411881fa8b97199c38a85ca86871c3c1a191710b154c4e250931325e95a8619f92b4aa5b1d64a965391a722193cb3e51cb8d4a50cc11a85fd23955a7e3508271063e19e417e9123057559ce47f86352ce55a7613a94a685af0b5c72d569b84e219e432d5699829e1e043bf86350c661bc42bc5697a13a574ca195695a17620649be569382d653961a283d2a7e31a14a7293f1057d4a9e25092a6ad231be42bb568f82c2162ab46c3df04ce0c2485d92471027204c48552d7a5ae453ab45d483239a4deaa48c33707b25242b44c0130fc2054ab32c3452cc9225e09c8896a8ef1884a3b53418ec24d029d2c761274959fe32a967ea9eb11eca7a541182665042a0cc23b28315606120958086cb050c1b253758b7a4dd2890c12f2241519e0989466a80f16eca0352618ec24982855c663215542662509098926b1d6449a54e787e6539ab43c139073d4c0638b9300abd70904af555f9819a57e29fbc62f27ed4a7e38d929e921b190448641e1805a078247cc24f11f1592e01b964aab1704c4ac55599819a566204bc0d1012d55be11d956e83e316cc0f8555981be5562b42c12f022150060639400a8c70904a31546f848a51ba3dac5b90f6959ae072966aacab122cb2a564f84b6593aa11c25b284558562559614ab5b04ecad6559d89225672a16c48f28594f4611d93d0aa2f1904a8b47638c821d8aa2cc14328b150d61d3943491ef1a4c47b5415890e50529e7c257279d4f7606693dca7b703649ed48f18e5a23c291dc2512475232e12e88ca92bf00ec4af54f7890a53daa9dc0db2a755a0e2479518a6171cac9855681890e493a1c0c643070117be24285eea22300dc888567f820e02340bd567d881e529ab1dc3432c7559ee8b691e102c60f4a917c133245d59e618f9362acef474c4858768aceb07a40f3806cace7434c1dc54e78e56) (ReplayFast.packedGroup 6 0x6352c6cc91526f9635e28a843d0a6140be8178f94b1ab1554295477d8eaa1a5c24e877cb1a713ac86d44c189421454334843d0eaa16ccc5590df253e228444f89b710ce23444409187098212ec3488531048e120406981332a29456e32f843d22b64b0a460c65f087a128486f84f51181634639792deb19f1a2c3c058cd89e251f448090c6b1970f5c1e9515ba2b65c92c64d1870f8a1d9ac63c7530b665d0448392f4b18b145433394c6ae435c8445058c381e656de09795b6ae471454b9158c189e2431ac5fd79d0b325b4249ad19921a624d2c5ec6a121f962ee330947cb17300fc01e85ecaf9b5f34a3e58b78cee5e9ac5ac81926d562ce2788fa325024c72c58d6f923b5628625298a0b15f2de494f8b4aa3af1c8c8eb428b85161302964c4eb093a4b228ebc69f23ad5456a8a860eb15b13d486858aba1be52849d958a9891211a2942c66d0de21b949429278a72b45449ca877f11461bc493c51d78ce61864adf92490bb21b648eb8748a65f03a419952c79162458c997878111461b9431392c6b14f007409558a58202628e042817aab931254ae458a18d2e4b12c4fc68b258962762cc91aab1374374c34589989e219842d589010ec9625e20d8790b12b1e04c49c8fd1221624637487648fa308ec3e8588f80e202baafdd5fb02356236247803901be47dac45c73d0a821c42c44c1ef2b01621e8098ed50a4e4002089c13301e6044ac42c0e5066517762fe85dcb10742ec53358818236068aba4c27b02be5d22c3fc6772d561c348f097a6b0fb16345e7587b8a2e47622e5c5cb0f8a4bd2c3ccd032ac161de25088d08bef4534a7685f6b0eb0f6c57850b7880642da9c6c70d27195e9e3b097a6888311f422057178cfa5c5a87ec75f21f95a1e1269686abf301e4afc58738e5e608a9d9c71b276517b639685ec82db194c0b651878e36461a5fec66117f94e0e3359382917319ac9c18203117161c633b86dab0df19a4c32586d817e0752c35cfa3170161a62498506902b205416e488391061302c33d17311ad515e33d9456b0cb10f4c305863920e219cc3050db893a436ac30c4eb2c4d617e45585aab0bb1a3427886b0b0b71a243585859893a46d2c2bc591170d615621a85fd2529614e548830914a561465768a8106122902c27c24b2959613613683b8a34f198c8d3584b863e5922c24d2f5178d611e57298458b1a2b72227c427089d4e0641c9173270107fe33c86a103fd610e37a9278b08313c435b583f89ea198c35b583d8d161ac2c1dc697296d2ffe2788bfea97313aca5c5641ac8207729c0d3810aed5d0e3369742b07316cc33498378eb21a6413688d0b06b1d64134866511a160ce3358b2897df13c427a8bee95e713d4579583181aa46e2c17c4f50b551bee37d9822b05345cc2ba5699b0522bba85bc89d216e5a62c16c2710d420c7c17e582ba3a6246441f88a30a2e453c3198576b0530fcc532530d8d420bfa089d30d0225609e37a8576b04b10f42749626b0471a5c8a7581d8d326072c10c27105fd607e322864d0db50aae14e82ab0cb5607634b8ab6b03702b4747472b84ea0ca2108c72b04214b5eb3692d6b0331a7430985f4b02f19e436d58158eda0ee2bf9c69d2fe5604e32682fe88c7118c2fd58118cc21d92c07c49d0d624b6c270580da50e2064939423384f208cabf9c6732fe5602e24a8506b01309b4bf854bb8b2a52ea98cc3f126315bbe3ac8269296f1274b77472982ea165c8b794b6852b0a2c14a88d087d71ca41f59348b00f1a2c8ae58058cd61eda31bc7570ef6244c31b89109ba337449235803880652429fac4010d3209b49fa58018a324e1abffc8ef113e15c2bfec1a723715fee3aa85b50d22528abfcd0d311695fde39483f70ee95fd62c78bc4afe7184c36d57f18d3612744695741894a5d02bf7c59f0f2144f689e8912afdb14549bf57eb8c9e0afabf4c4e909c95f9e33c82bcafcb08c41ca57e38e1e500c256858aafc31124219416982d212bc2c557df84625afabeec6970ef55f6e33c82beae3316d4b8c45ed8d2217b2982d1730f4a4c14b6257d98cde4a12bebc26d077d5f561248e80afa744b40d157d187ba4ee2b3bc3db2ced4c9619b932529055f3e0a790e715f95f368999352af97197c46857c988a61262be3c0f328cd5d6ebad8904af8b434c9ad555984a25562be1c3ff2d154e3637f85bb22220de257ec3ff27192bde57e8af6af8305ac95a57bf8b2a5bf2a01c34728055ef6b6f95910b155eee33c96fd083209c418f91f10b324fec15f57b98cb212b4257956700515edebcd9795078e19340bc4afd964613b457e57b58b2a53ea108d45704215ece1b38710aeb320e4bac90a8ad7306342c541798a3216542c54177868a05e49da840f02ee5ae2bd8c037006a0dfa9fcc697093a4fe2b51c6a7297d5a7e09d96a2ace31a74b38516ba2d6437ab38c6132ce243129bfc14f26fe15ca9a8c4172d3d4a26334928926a15296334843d09421a7c33a90df114226dc43391870bfa5292bd7c8a321bd5eb6336968a8c6f23bc8b986368c731d5431c57a987e24682a54c16b27594fde34c97a8a1ff1d7c35090fe8df7142c8ec46398c721bec47791d3122652a231cc63927ed5eae1f4961aaf531a5c5575677acee2392bd3c6a123495e9682290390a4e3b92b12c15f2c495e8e0c584dcad37))) (q (ReplayFast.packedGroup 6 0x346c68c85cf06b60d842d4833b1cc16616b1583d282e7192432086d902e603b491f5983839a107aa91d52319c905f60c7817d24b56606aaa8ceeb2ff194c32082bd063e0c9420f99610246073492d4e1b8ca6190415e831f064a460a2f5c7310bd5136e12d8e1b092e136aa8ec1cf2b0546de06a91b69d030cdc1ed835a887710ec5f585bb2a3a1e741f183a707ca1d045f08e8114ce347e68f8af0b2f732a42938d449a3f080c68f551d88762fac7408de517b216ec5f086510c8216f495b8745092a1244a878bb52a3a2e4ccb7c19709b910ee37f843b2a0265bc3a5849732f565f66908d57051e31e2cbdc56b0a8a3782cb7c5bd0b7610ec39f996f0bfa2fac38685c10dfe1e741f1877132260de45f08be7136626bc5338af10cbe1a2410193831a12341c68d885902720c3c12488e3225611fc35859778b7616f4cb8c06500c61892cb7c5bd0b7610ec37f825f23da019424b83330e960f8c3ce443b97d61bfc3a68e810875657e0c083d29d0316ec2de996f17c110eecaf8beb32e2326c21d8cff02923a046a9997732f32a941848a66b2ef1924329830107260bfa740c70d065603a48ed8333082e08bc1ca443b807635c47408d1f048a00bc06481350b7610ec5f059719ae23a0468f8245005e657c2dd99711aa665dc67f813501aa2f844d9843b976a44ac237843b2a3236b2cbbc14932eb03740dc81eab2e716ec5f05971a64e0caacb7c5ff17cd65b61f88b3cb2d71abc6ab59698576066c15e4e818b761704740995f04393a062dd85c11d02095c10c995f87c61e74caf59618e1a16f42e08237072a605420f53278e1a4c9a740c6ff32c200dc32985bb0c8217042df94891d02086415f809d00513a0638686ff32c20e941a78beb00d6018c11c824f2a320e54cb385bb0b7a2f845f389b3135e2ed42ff8d711aa633fc6d6813501aa10ec7405967837607aacb0c6ff32c21d22cb2c5bb0b820a9ccb1c257043165861fb879c908f33fc4238ce8b2bf1bfc3a4595d8c92194438686412c59656e19b871d04d2080c923913506b561e66798c6b19aa033c0979878ad0b0024b4259598c0244aacabc74b092e47b2a61c101298565563a59953892e1892ca8c6490ca608bc17f594f89261432ad4c6a12b516536323864f0db54d2639297b12691652e0679949825e07720b8c28102e25ab2ca3c4a1094a2e02ca2c0e92dd947ee24991faa2cb19848bc45eda37e45942f659438ae644cc9b5594195320c2452d593fa8061c42c9ec6210c4601b2c9dd08f210a137c7525267a37e2cf27bed2671ef964e67bc85e71ed1639630b85f4afd319bcc7255a98cf20c7c8f886df01525fa270dc0372b51383e7078e2b0712386ac9bc721270d64d6b4f9398b2670d1c388593182c2457ab5bc1752d6e1c3c9b84987930e01b2c97c16b215964b62758505211164ae0bc864d297d48961249224b25304fcac659279226209c48a8811136e19ac134833707b21c741019383052e0d6cbee835f0b9e11f41259202b24b1d5ca4b86f52e815c4e28b970ca1d35c4c8744565a4361592b2bc0570f6221843e4965708b9648e1ee82690802648634c9032b0571cbcc15591fa3321bd48ec591d84ba0cb2c11d4b311fd60560e283949d1f069c747538184ae0cb21e0c51730564e041e089110c6a453abe5c3370e326052bb1c72f229d45163989144aebb1c943af8651095e5d72bb0c75f2ec2162a974c7250ebe14642ca976302f1428e48a92728c73144c39786388423147c2908645042136c628a92e8921f16ccbe542db84da0b6c6d890a28edb1db41df463d8c7a608a261c6f50dce1bbc37b890e86e7039c1b944bd898618ac25e53f3936e4e0a819d033323a1bac9f9591da29e1b94819591b8cc21d9ac02c5b30eb209a4c0259198b6619a424e87b6b22f19d4bfb59158cc25a2ac89c25b043164461a5827f07a9643e25398b6a28b1a4c8a2590d8e5a532a3d5c6910f55642e39794caae3712942ba567380fe00a2b36c75f2e354b5eb3692d72ce61d9ac84c725006e00d41be4211895e12a410859078a6a167ac82c0ad154563b67d18ba2b1a716ccc69585984860c4440e87f90f6200160028204ada307bca0693d0ad23163459b47d1807a1f42277c75909dd4dc6b688792a27f61745ca47e3829e4d6c37c857289df053c25298df107a2284b48937085bb16cc3349859248506be1ff814f094a06bc16e883d114244fa16ec1d9015a1a6c25283ff04da1d642d9881710e2637cc7682db05ba4c7432f823d09de54820d7c14f094a06bc3f19173107244fe2bb86f9227d640e1ee8a66b1db16ccc7658e78cd2639c8c356798cf259e2c04c7593011640626286d8b1ff068426e58efb1de461ac7ec6d90db603b428358fb91fe4664c7ccfa3174963de80085c71f1963d606f82e72f4158660da9618b1e73dd49aa8e9eb04b19a4c125301887a4b0c9689300b1e3100454b58ef8f8a4b0abeec29b01a20a5a14cd7dd0b5e03540678298afbb03640698298a5c34664970450b9f46142cbee548591fe1a64a4258ed8cd6444a8dbc13503ca46dc1cc58eb87fa10149a68a94b1d320643c058e7a93e61929e1c55527850a2e31d828ab1cb099c85446f38f021dfc31a86f2b1c710f486d58e18b325db2c6fc26d2e81637694d8fa2b1b75c242bb58d3887a19a4c6958d58a26) (q (ReplayFast.packedGroup 6 0x48fc073997c86771924320843b00f61e6c0f886df0c4254641f18a67135e26cc4d885bb17c2170437f923104321d2c19d814124162bc4c9e8203018a140c6898d0919ca2e4c21c85b121c90d769c197f9292107c621d85fd0b762f8403d83e314ce19ac4d886ff0f3619043ba83d703e22bc41ae92413279338632086ff03421dd2658c5bb0b82658a1b0cd1918ba12dc689433b80f607c632097f680f707c41eb8bed0b762f8433389b119620d8403d843b0c9219041d383ab327a1d143a08af106ba1b7ca8b833b31050d7618383270646299c55282032706099c6ed41f193622fb42dd8be119620d8421d83e5074e0eacc9e8af103e20c9c1ae41f186c20e9c5788cb10e8a0f945f685bb17c20e5c32986410576299c0f890ba99632fb4658836100f616ec5f08a6719c20ce468f4ce1874e0d82658c6490ca21c3432089b12c5a0d841d38b4300f661d46c78cb1031a3382658c07b168661d46c78cb1033233fa658c07b06c232c450f85bd17ce01ec2df8129178611b4a7c8ba4996306a41c58da0961f2fb44fcd875168527ce32486410dba1d0436f49e981ca0ab40c483fb275a5bb24eccc671af612dc6c049c18cce63224a4cc5b19d20a3c672439b84320dac15f436187360d844a4870d0dfe27040cf837c93a3095411b49c187360d844a486530c8247e45788bed0b762f8403d8a6712eb4e0c42c89052175252638685bb0dfe0de45f089c117d90d861cd86530e1a16ec32086ff06c20de45f08bed13622bc465580f922c22524686820314ce259604e82c092932bc44d886490ca21c34320987507be2d0cb168a6686c327a41f6870d087627a41cd82ad1c360e541fe831f0ca21c2c2de8361083e64244fc896513e625244ba925902521d4c38c937b066e5ae44e8883b2e2627624f4c39b0e1a1bfc4f483fb32120df40c281170336496c99398f533060e524f4d3a312e65be41cd807b0876194c38686ff07d22c3c1ea8cb106524eec03280e524b603e409389e90da615ac3a54cb184be067c4f44b0f8e1a0f1cb15839500b25e824f4d50b15e123566868d43051e319a2d8c2450492341a2b7cd111ac20d54658439b83fa01ec2dd8be10b962fb2131c6ff0e9a1b443a5407b88761bfc2fe8bed00f61d343a499730ade1b5c13185b10735180ecb383948737124c21d86ab0e1a16ec2de85c117ce180c1cd82192222018c46a439b806e0a144f4834f0426124c0a0920b00da33ac67480c526220e6a4f4c4930e1a16ec2e0821b2246545c46ac067072a3454cb395128b6317f437f874d092610ec3a486d70d5616ec2de85c10b62086c10e912304720a1468a8be7136626bc30089b9026a54844f445b18bfa1bfc3a6843b0e921b5c274870d0b620dec1eb914712121e9c46a49e99a8e179c69249b99a4e179c6b248d591aa2f622d8c03709261c342dd85c1028a0dd42d882192222299c1ca80f922c226e40c386510e16194c9e2808f168656b41ee85451b1126e6385950300fa4f14ca8841f168607441ee8d888b6300dc3298641057e084c073806c84c717f403d86ff0e9a15bc249843b0e921b5ccb9870d0b7a26e4c84936506fa05140c8826313d201b411c96832aa254242d8952293d31c3403180e701c2460c1ca80f924b60f1ccb042638e1a1bfc1be81453212124c131806d23f6039c08b818524b5098e11782629383194c32082bb138126e62fe807b0dfe15bc21d87490dae65cc5f686530c8226e4cb4819f13832bc41aec35d14cd26e64dc85fd00f61bfc3a6814108761bfc2fe807b0e9215bc07581eb0e9a124c36b89b115e201b40b68cab04c60fec0ca8e1a937310ec37f85fd00f61d242b786d732e61d342de96832aa25424a91824d0b6304d42d880d517ce26cccac45b19a0e171c6a2456fb2e610ec37f85fd00f61d3432486410dba05042b78d1512825a0c2d849418b76170401b825723fe08622d8c6490c8217f421d86dd0d56194438685bd0b8216c41288237063e0c8c036990912ca2c3c4f489411382080c4dc84eb1a3116c6a8485fd2a9e1c341ca8d050b6134562de85bf0a8e11a2682c0e932cd15be2fe807b0dfe1d34324864108761b740a0997317da1aac2de85c100be01942378567091e12242b7923b32ce34142d895089a0b16f42e0923b0e1a16ec37f955d32ca4f3c1bd80f92d3e56b4c0a925a8b630934aa89523026a16c401e8d051a32345406b85e72a2934162e381ef1b4e369406b95808b6334142e38d2c8adf1c341ca82210b7a4bd448388c317ce2f0c8a28ba4884b58ac1ea43618e1a0c7c19282ad230665fc1ca435d87be348a03dd9730bfa190421d864900f61b6c36e8bed0ca60f941d3874315e20cec8a390bb07ae0aec533433b887626c45ec83a715e20f9433383970ca61904483886703e2299ca8b82bd247e02442808ba5219a2e4a0f8c905104e241c4db87150cce0f7c1018d1b0b9e0d842938bb480f726c42dd8be108762fb42fe83e5074e0eac0b987430dae0cec18f8667074e0e5c5788aa532ba2d0cc3a94830b7a2f9c48581f111fe434c4828827120e1a544d789b30e2a199c3a985b1066e5f0c13683bf06ba287c468807b01e604a45e1970d084a15bcb44433b860e0e5ccb986670e2a2bc453383df040642eccad833b168633940b691daa68b4d141fd433b920a209c48389b70406) (ReplayFast.packedGroup 6 0x7240be922b0b7617040578c6b006601fc9e781891a2635ec1ab817f19e604bcaa9810e815f02bc0be921319c206d464680711196024a0dacce113d202bc0f88dad039205f49159961010a344c12381b519e604bca10810f050a03c48b08973302a63d416292af1a5933860e480cf018e33cc64681b5828e06d48ed49e9869e0ce468983571af606340e448cb850a232a0e4cce113d233cc0be921319aa072463580f3015e48ac087804b0266572cad18da899c327a4679834f0672344c1ab81991af527a666a81c918d602bc0be92132ac20a149f78d451197097407683330dae36ba0e4ccd501e6620c057817d2456232c679812f021e0d3c19c8d1313d2072412182471a8a07c46d649e9815e27a43a298151b5927a607380331b52351c23a8dad027e369413090f69197232c6a289e92c8203cc0be922b021e0d3c1ab83391a2527a60a380af01ce00cc0be90ef026636a42499103241634b412c8d13032a35ec146956e919702bc01980f302fa48ac12e88cb021e04cc6d484932415232e2e085bb279e344c1ab9640839302bc66a80f302fa48ac679812f021e0d3c19c8d1306ae35ec0e48d4511961b5c67089e8839333cc0978cd5005a03543d887c903923234b2182cf05a234b41c48d94839357d46d540af805a369ca30838d1a5a00f4c8480af1a8a08f4a988cf3025e56046ca92f1058a0b3c64681c901b601f40e680ba83930724a98838d1a5a02bc6a2823d007a51840168c6b27de61e20e4c0af1a8a0e34696802d007a642411e953119e604bc6d394612b02365497882cf191a0b140e492a2a5e3369c97894612541560611e803d059a4a84978d2f11b5d54c60578d4502fa6424909962d27de557cb8953ef8b761704142828f27de344a057c17d21de0e3469699092426654464680af18d601c4a988cf301260a1465899571a2554c6ca88c8d015e31ac038817d071a34b4c84803d28c2369c909802d025e54c4689960304761ec43f587c92b0206ac1c58d94ab0302c427581de815f6544646825d071a34b4c84803d28c200b42dd85c1279e0394689823b2b020ab40c4832919aa0b1403c819519e604bc0d387b10f9202baac0c5c10b764f3c689817d245635ec1ab818b032e335467980f32b0165460be990924566584689995d19e604bcca8803300fa458407881a11af665a61ab810eb2a300b41c68d2d02fa43bcc8499611a2608eca30803d32ba33cc0978c6b32a235eccb48285031a61e2cb4cd130476037c12e8329058a4abacb0c25d02fa484c2dd85c1006e08649e7828518d6557ca618cd4b2bb05f4877838d1a5a344c0cb8c6b32af06646bd9951852655bac84cda701a6035c635819719e505f61c6817cae27060466a55eb88ce3692a30cda708fe553c3a28da8a5e31abc3a08dac82fb34b40be8daa8457070c95d417d87163654401817d00a204bc0998cf31b5250bc0de95831b4a007411587451b5908aeaf585e7191a08ac06e946082fb0e2c6ca8803005a16ec2e099092e2605f46d698153192655c0f78d13006e0ce412c821906d64bc46bd995d191a032c0639950b2bb16f42df94c319aa0ecc59e85e71b4a65662a7846cb2af51c41128c8d058a073c060417db2120e2c6ca813f007a200c13083e51a2607bca388225191a0b1416681cf0176351400a807d2b4e31ac237817d0f59654663593cf1a895c4e12097131b59642609f85bb0b7a0194c84823b047a09046898d451b5a250495b5909818a0e2c6ca803d10061eb4c0a8dad07ca1d146898da903de11fca388da701c23232c64c03d04821eb2c41c03d071a34b2b89c7411b5d180e110813d01d20e5c3868602aaa306643ba417d81a643846d3412dae265544096813519e603e40be81b923b54abe01e92aeaaa36324b898035047e00f407c916100de620cc8492af9a2655440f792aeb21316ec2e093cf18d600ac6819530b10708843868397072a5c4c09d80c53106659c67958c98b7616f42378daf2c3a11bcaa780ed0dae1432b89c3972f425c4ac41c0c9019e323463581cd05d601f406280bab02b11bc6a384772ff334546d257a18e1a1bfccb2837b2ab95c4e6598131047e344c0f78355044a20044158398ad9304c41cc5689855a0caab20c1951af558b60cb8c6aac3b097c3698624ab0304bc087553199620a14049415d82ba4582a91cbc70406296aa90c0d52c820c42300ca5f0bfe18048dd4c878192035464349658ca619044b2417d806a05f2a8dc99d270624caa8ac6b322ae646aa81c6d32a05366e344915899e3366c67855138b7616f437f99570e915436a1b91ec81f700d42e085bf010a03ec014550980e652b2a81d9772d9153e606480af27ab485c3f381dca78b65e45f553bba1ca36ca6b2cd6519e948e691c84830902370a91cd3d51bad47fe14789bea3f316ec2df950ca1cb372c2f38d329bb716ec2df858d08a5359667385e719fd358633387152c3a4bd26a3c47d090636a2693cc6b18e2149c62a4d2584ba5b0a691d51b1945347e6f28daf0b8e3482682d52319fd270638d89c0887765ec6a7433b8ca61c34cc241f18b7616f424a9530837f06fc87541738e8209842dd85bd0dfe4adc91c89f280f701ec21d86490c821e6c4d881f10db605cc90041f180f60f8c53389b10b76170421d86ff0f3648c410c86490c8218840f886df0676))))) (q (q (q (ReplayFast.packedGroup 6 0x33dc2408ca314a2316c069893d196204c40998ceb311a33e2658c60119ca1f44673803d19fe091c01780390b7616fc3d692132986331c63595ca927b33dc5288c5b01a633fc240860119ca091c01780390c92194c32088470dba252415e94c3127931ae2598452927b24f462d8ca3198e557c3de87b102665a0c67c4a518b7e16ecaa449318dfe154c3a646018c021bfcb41874c8c0333fc8fc8cf70b7617042df82590672550c10c834f06d6328cb418cf90266552401682850902194c3208c5b057e034ca1098c90c02339a0aec261222902ce00580b302ba002ca8c848d0b7a17bc498806900ca06f40f5415d8b7a17bc67a84df18d502ce00580b302ba27a467a415d801647e4528415b82b60572528c00b1696065c4f48dbb0b7616fc2298b01090203345284b018b7653dc6d940b3801602cc6358193169647e46e5847708ae192405486530b7a32c46cc8b01071a4eec699830505aa2aca580cd99197200b46e584770c9202a401d86530b7635a412681311602352c180955b05a2595c95085ff15612c066b48cb900721c342de86ff2f4234641be835516024394128874d091e4812658ccb90e1a16f42e086ff196248ec9dd8cb31ad25e8468c837d06aa2c02659c0e9037643aa658c02d1b9600ec0548d4b2ab6092cb418dc302661ec43de85bb0b7e114c25984d92c0631ba3e5c8090f95329609e996694db16ec2de8a6c991b11d4b264c6ba3f233da536c6d523d902ce005847314da2d2c27480cd0b7616fca8c84530966136462d8071012a1ee43e1921710fa02cc27d82c50d5650dc4234b4b8b7616fcaed4a6d94da002a56dc3dd0ecd29b623980cd0b7616fc0cb845314a31c340c0865303320f4c6ed81932d0616ec2e085bf09661644a8c95db00ca01a40358b4b04322b6c6508c55195e3294a00829314da053c5284b4b8966194c8cd91db034a06f4a008c7295b700b401d85bb0b82086456d8cd318ce36146c78d0d00f2025409982471a052b6e37f870d06fe194c1e98adb06ae3174ae0940095b72b6c58283dd148928966f2996b1b9d27a62dd94f69263371c26f8db6919704f4ae248078202232a3fec7c7012504b62448d14801f2fd45a5814f1449002e0058cb31b561ff429a88071b52153c6d2803f08ea061c0cf8193033a33546bd8cf318d604dc01580cf001e55843de921b0f62158c2d48da71b5e04b46b19543071a1d0468748078ffa15146d547fd801632ccb4f8dab001632cc01a86510ca604ec07c958d039e45840ce808e8c07124c2b5437b88da1262188c6d72899081607c9160836b0b44546417d900e20c2057c0f92a39003e14282930522344c6588d448017002c0578d63021609241228d452f42344a005c00b1b4e02bc6b18131005a0c440be87d50c061ff4646803b0f5a43bc1bd8d1306aa562c0878cd501e2003c10288cb18d60a4c0da48cb8b8216fc019967286f7002c6d38603062202bc6b181310ffa32340be87d502161c3437f88cb069e0dec08780f3031a3352465c0af02165e846a2803b1ac604c401685bb0b82448ca8f821d1a5a36b414295108ffb002c6d3860302fa1f5418880af1ac604c401685bb0b821ff46a288cb1a2600dca618cd501e6043c1a783532246547c10e8d7b1a5a36b414282b3319231ac90981c8919705f43ea87fd1a8a002c6d38603062202bc6b18131005a0d54ac5810f19aa000c00794c30f5a00cc8778c6b051e08123fec0af1ac6042cbd08d132b1633540e193272c89180e0578d63018a036406680d301ae35146468c6b19e6180c03e81b91a5a0b9c05d417d801664240be47d184a21806173918282fb00b40058da7062202bc6b18131224e00f46968003015e358c2dd817d2246344c1aa8950862311bc23f84732ff236a20bec34f28cd002e0058cd501e602bc6b1817d069e0c420bec0af001633540798d6302fa0c460969466839301cc068809282fb002c66a80af1ac604b4098810b005a16ec2de85c10b7e0d541a98d131af65e8410d951f043a0acc6a2806b1b5a0a1463580d12abe27a43de400b80160604679400b801603240be400b815e358c09685bb0b82002c1a7835506a6344c6bd8037043a0acc1428c6b0392024c037810122c1072667087bc825b16ec2de8239049a09246d68d450daa1254312400b815e358c09888cb03ba07246ca81a5005a16f42e085bf0c021ef440e83111a26002c91d8d2d025a0b146d5959f282a36a46d284751b5e1f4436b82850655002e057810b0e1a1bfc1be8d131ac604c46a28d470016062c635400b805a0a3c04994211262002c3fe87ac9a8f194c32082bd03120aea188c0af021616ec2e097a11a8a351c10e9123050a545c6968311058a0b3c95d8c8c9a8f02bc0858d63026200b438685bb0b821bfc1bd839928ce20c40018009224e0624c0a8c6b1b5a024c14299128c0302bc3008d62919702bc6b187eb03e2344c670834f119533860578d6302165e846a28249026200b42dd85bd0b8216fca8f821b1b5a01ac4f4d43b2bd5232e0578d63021607c468997a11a8a09243f58601905e5b220f8c7eb105e04260988108839306ac0becdab2ca63232057cdaf015e05f4679812f039200b43a08dad1a8a092c06a98830ca616ec32085bd0316063463582bf27de180453041b5831a35ea0bfc2bd07f505f60c081c8815f) (q (ReplayFast.packedGroup 6 0x559a4f6d60309be4852242c0e1222d113e242844e88cf0384243957308cd2326a3794092b15201e0d6953e88832a941e6c4031519081e12491b6840b0d5477141e1a0de137c83540b3819e02cc403954d14da31dc0648c530fa2317c5a58c6d0bce0814a6181e0840b002c2dd85bd006e081c4f641e18166033c40380c918a61f4462f954d14da31dc5a58c6d0bce194c38685bd18b2081463383d3167a0ecc0f08c68840f171c62e42058166033c40380c918a61f4462f954d14da31dc5a58c6d0bce002c2dd85bd32ca31742e38bda83c30bacb2f8c728167201c06b804b018a002c329870d0b76170437f8033279e110405981a11a3201f43e88d8122c234cc07882070b8e372c0c58cd907a6081405d83cd06fe32e46cc87d706ae0ecc0d4883303c22814ac381cf1ad21d14a9a43cd9b0200cc5bc420781ae170440385bb279e110468c80b30fa234cc019807d22c203c40d08d810096194c38688c9079a081c3fd87d516f30814cb48cb8840f07bc02680c50b7655b4103828507be0f64053859116f12326403844101660baca9d4441900e1bfc536844111920e343a648c981922fe42208c6b191e002c4038a6d193617042dd93cf1906171c027804d0dfe32142f38cd50c1a1d1c46486d721de3494142965a8883124c00580c917f231ac6478423100e29b464d85c10b764f3c6418033018a05040368251190a179c63888572bce1102638c1ef009a55fa635c80701922fe4243944b0dae32725fcc03300fa4584403812323792d2e2de85bf060502ee0e682eb017529b624a8a6c900f035406b8c87192e352cafa88070e1a1bfc385976109a64f8c1f18592873708e4125824d048e0e6c69f4b01a42648acb42809494a303540f240978da21432005c00b2d06025a4f4c0cf2b4218169d895ca89ff11dc893409780162d2c66a84ff012e0f943024097801616ec2df954909fe27a41208b0119aa002c8fc809717f234cc2d48a5097f30e3466a439b8ca616ec32085c11a0e0e6c19c4a5180a2013411c85bb0b820e346538c5f1a1e0ce410c834f050a57824f4cb0109fe0144026823919aa002c8fc80970b761704aa08cc113d20ce410c834f050a2944af08c76960313fc66a954313d30e3468746059bae091c68d44ff99aa002c8fc9239012e00e42dd85bf0c0a370c6eb80d7160227a4aa495432a32114c638818700ca01ac2598cdb2b961f0c102887d033e259427f86ab0d5e0ccc6a749e98c0a27a46da8b01012e002c8fc8dc301ae375c4228cbb005a50ec6bd4b01801616eca7b8cd5072e2944673860518e2025c00591f92a6a370c06b9239007235146da8b01096654645fc8cdb2b961ef43dc87b1242e21140ec8ce12a86081464a8d1b033e25940e78d85052627fa5fcc00b23f248e43028a5118e233541cb8ce71a8a2c0425980971b86035c2dd85c100d6061c42287ad2426026c14282191a360a4c0c69554960332c40054605801647e404b85bb0b7e1814aa4954c8c0b025c3028cd5001647e491c89e91a8a34bc09b85bb0b7e2fe401687ad2426114c00591f9012e16a409b8039096613646378d4716012fe604b86050b52335400591f9247227a46a28137072e16ec2df954908a634546738c6f096658343d64605801616ec2df8c6b001647e44f480970b7a181406b80d5016655346a584d90fa24eec5fc4605801647e491c8cd51a5e27a46b18d45012e04dc1cb8d9514a2339c6b087ad00ae484c43e95cb0c0a32d40c38cd68c0b47e463e95432a3234540c3806500d613fc26f8cc918fe1aac3578ccd06661f44198828519960b143024c7d9972328427f84df0d5e31f465e8ca901be59426b0cd45012e04dc1cb8ce700ae21f444c88cf1ac1365600591f9247233544f48d45012e04dc01687b11af71fac6bd4d61812e04dc00591f90b7a31bc63684ff09be1aac3578c5318c2037c12e83330fa20cc42b1828507c6317c16284590c0a18346b08c449af7079404b4d639a8a025c09b8397001647e401c85bb0b7e114c26c954d19ce1eb402b921310fa13e463795cb19b2351eb0194c31925339e016802f0056339c62a4d45871a24f2697c00b0b7653dc04b800b23f2372c06b9541026e48e42dd85bf1b7600fc5288c7700561eb43d892130fd6077c0d2951908a6019425980952c0601bc05e8c9a94a329440054d2d81e61eca68accb9030e336266ac6ff0e9927a64f4800a9603025c00591f9019e1fd45808073005616ec2df943b0f7a3352679c5bb0b7a33ca689c261230133ce131862499cf3174aa18c6299c3069cacc4cb3807e11d490f4c9781aa033c630493d807e00f46974931826a35aa3fcc1a72432590a059c0d724d5025e04b800b0166546403499748167025c059800b2a32019403481eb037a325a300c5bb0b7a587204bc00b016632042dd85bf2bb647e43008ce5007224f4b418cf9196633a449880970ff203e48b0807d12920e3467393d101f70d3c896409781f6331c3de85bb0b7e55242298c5b096601cc04b4cb399ee16ec2df8cb301a6552462d4cb38c021f4449e80fb007217042df8cb318b601f407c80289967339c01e8cc719fe33dc2408ce5048e00bc2dd85bf00e632cc3d6921319ab57c42294cb3998e01cc673968319f204e46758cb1096644b41a7836d28320a4c6774cb18b7616fc229493d99fe) (ReplayFast.packedGroup 6 0x1adc35885fd132e138c64884572fe25dd416382371cd1265e2768663006a00dc16882cb059e5fc46988d97196e345c1c483551acd262e32c84dc930f1c64c0849738cc25f0a4b7c05b134d25a61aa8f3292b308dc43cc40f10f124961fe91dc8ea3006c4d545dda922080c86990be80b7006c02d805905ae1e648d597910ea220dc33c83fb03d647ca00dc01b16f2253c4cb805900be006c48e89250e421dd4340850f083a0174341832d17f200dc4a1899d134e24cc4bd8203061217724a5cff51c320a4c7c649258f2a0b5a00dc3f7003520ee34d80ad05b9006e1f882d70f2a1c845fc805b00ba017c00d841b2f224774bcc86250ad61d1a00dc41d002a006441d83f905060b5c35185bd0eb6005400d87730b22163c258865a90770fe44a583fd129e10744b983d70ee61644492839712d20cdc41d492585ae1e543908bf900b2017402f87490c4a1a7ca7e483b97f225a4492883a9297017416b87950e422fe43ad805f2b661e443c786250c9256943a3483b877220ec4138933133a24be38e9356924b10741368269125d0816102901b06ae3b6a16bc2d713612466c3791371f4507860f08e9291cb19ac63643f5894a45047d142d7883a016401b805d1a2a0b5c4a58331134e0fd420089691aea459c499830911c90fd668a82d71296269c1fa8933061235d4472c99717f226744d3841d00b20174198803700be253c101859112f6143c2eec4f51f0d0fd668a82d71296269c20e805900ba0cc401b83f52e06459c4a783d712d223948e98919319d0b5e2ee89ab05ae0f5c48e42d78f3627bc5fc899d124a00dc1018f9d05ae0fc44b442d78cea345449282670d321004a488955107a1cb440b82d71345255619b93f492a70fc448e4925924a17744d5891d8cea1c8448e49258bba24944d5494b8bba26aa492c3f912652486c8098fc923b1e6c3ba43f5883a016402e83f506625c0a102c3510409177668a894b19ce17744b7898b0d16248418491590bfa2474b46895512b2256c4a989d5124a63444e6495b806e00e4b9649598bba262c4b78cd726f92556490898b123a5a34330868b061217744b7894b3022241c45b86b709d2335c019803909521374323867d2e9a4df4492491d931619843458921061217744b7894b3022241c45b86b709d2335c019803912aa256c25484dd0c8e4df4ba6891c92ab25544c585dd12de335cc68895902524df448e492193161aac2ee894b124224ca4a5c98b0cc234544a5896d12d1252e2ee8d151ac2262c345894b12aa10042c6989512b525b61ed896c92df1c4c38b8715190e27224a9c9552d1a2722490c41d00b200cc01b805d0d0a09d419882bc8bbb35d44c589531a2a25bc2028c77068a1c5c1fe868b006e00e49cb894f124224cc0af83092d1a5ab48ac899d0c8e17724b7c97b00b6016402e805f12de24443d292c3130d25bec67898a92a710744a1898b0cc235844a984011af5254e4a9896f258623fc8698d471ac3262c3308b7907ae25a44b6c4011ac1254e4c5866112da10046b0968b07ae2de44a94d7bad16253a6b1c69d31c9358613699209a9f0f74819498b9316269a6a3c9691a5e253a699c3d726d5262e20e8d3311fe42844c589429a6700e43fb92f51339262e4c5812926fa2482697c40126f5345620e894299cf1c9472e4cdb8e2e19b494d90de99af2064c0847c5887a1f12665d36b11fe332686990a108061bca660cebb1de216a477a4cbbb24e46fa650c915116e60f220ecd75083932763cd9916990f00dc01c867d0bc1321634586b2940b52cc85f49918ee21e7220ecc77083a00dc01c894f0e3e26444998a05133a2fe43fb87230bbe178430a89ab134e19744d183df0d166432502c933040628144d5859118ee016401b803900be25ec21e8fa70f36265c2878c87134d281649985c3083a0f7c8a3890711fe26dc850951b0bfa32824c8c41d0066006401b82711bce269c642899d193a25ec34293f1057a0f5c1838a050cbe1a2c0198039228e241c45b86b709d21374254898122f22642642c0370072321264ecde7134e3274502ca051355327663b98ef0bfa17fc64e47c5a1761f1485944c18e36130265cc6170e8d32d638a928699631a2c33094ca939b04a44e6498b930249cc4c54ca79c7e41d425b9090994346fc64ed4331345326e37891ac98e313d4a5e49e585223e224ebc661292d274e330876a8fc7471431d87e2939f19b495349bb9e6a0d5c7a7441d936231dc4dd841d139e46244b449cf8f32273c8cf8968939f1a9c638878912d2016402e827b325e5b1a20ec41d137623ac3cc8795132e0ec402d805903d65bf4bdf91f307ae26ac9b589090f4e262c4c098c1134d26ee4dd88ea939753fc2b949bb8f32269c20e8795124226444d586612f9a053c9d18968883b5a9420e962f31c256cc3ca8c77137626044e589a69377274c4dd89e113ca1c5c3309796939713c44e589d7139e3e8c2aa889a93971c5c3309797319a272a64bc6613199321e27a8fa4990b1c8c9844c83826a3b6263fc459227531f61fd81a298ef017c02d805d00b2261a638c059002a638405e47fd80e2031c3fe988e98db16cc469880d248d31ae38d928c98d34e0c1ec8dd098bf0cdc38f866d25953176392833d2cd9314e21e90b297f31c9ca2b4a0587f228125bcc725067a5ec2502c2710d06))) (q (ReplayFast.packedGroup 6 0x4a6a95fc5d925d9173632f85cca5774474b6a48d98ea6145446c8fa29047233c41152af833e37e22e6c02f006217fc2e652a789ea12f2950d49f21654a6e28a972ea26b0d7c89a829aa51b00ac01896f68b9f1c542e75281965e0f6c56e4d0385a237420e4c0d1047a340c0e4415b8e62116434984a50a2e21bc2704015802a056a8fdc01523f549ae00a962a8677005419d4173802a05ca930c0153279497e00a92e8a4b70054bae523f802a59d291dc0152bf948e600a993ea4670054b5851d7802a475a90ac01530fd118e00a8462a4170054a6d5205802a5b928fcc0152805435600a90d48e53005439451f7802a5f8a1f5c01507d505de00a817689e7005427951f3802a5e120b6c01502d946c600a91b0885300542144343802a0d0a8f0c01529b1475600a920aa37b0054b3d51b7802a539a8d2c0152c75468e00a91f6a2df0054a6b516d802a53520b2c01502c9438600a90e082df00540b75169802a521a8b3c01522dd458600a9340a27700549d25137802a497a88ac01524c1243600a890ca207005492d50f7802a45a2876c015247d236e00a88daa1cb00548b650bd802a458247dc01511f541d600a90f680530054014406d802a01b2704c291051a3822258ce29051e3e72046c08d0961351e16281a52506351a834c62d0c6a63a43b250338a3e1464236501b8d2e1cbc3bd90bd277d3ff635386a3046d3e9e00a849323a93e26259992c9e9f199cc6347978e361e5a6d8c7571b61055e06781569603033c5804c8d807e323279ac33f26913cce1ed97ca9dc71d4cbf443c18e5e0f0216dc3ff05b53b66334974e9da31c6cc62428b8c5a0a2a753c75731bd3a4e38b98dc9d031c5cbcb49cd811627323a8c4ed0ea10f3620283cc99e712546794c6984d231a273cc3d932b5397e38c8e8095b719bc56d41bf81ba06fa72ec5c1326538fe11d96d09c1f1c6cc6b4df78e2e4c126f3c6692dc1265e35389969bb703ccab840bb81be02ea6ebc23b2bfd374606496429b6716fcc874daf882a5ada6d6c0c7311d0e9639283a49b571c949874da98e4a4bea6d3c72529113696392949486f31c941bc437f8e4a0dfa6cac72528451bf637e86ff0e020d923cbc797294935ee397853a9aeb1cb4bfd4d678ea65d0a6b0c755307522e638e88b89a8f1014c0d4d318e3259da68bc6452f7134563ab974099cf19ccb384cd78ca259fa00dc6632e49003625b96470f7a0254000800d003532de21595da9923131c9314c87aaf2506a263c7252b09020607396f5098e0ccc04094dc98ef12dc4994c6d9ef6419c0d58ea497f31e9441c8337290618b41dc4997883609e411889970609223628b853d268e21c44464425802a194c2124b79a7e624524fbcf6f1cae137c7b449efa1be52848c349e1a4f64a0447949d5b1762064c0349cd802a09fcb1948c983de23224e4c1d102550df6392837c936343b42b149ab8e6e44924d3c7252259268e06e90ea933b04fcabc941c932f073cb7e4981802a44948d146fb8a2e1bea4bdc291039125c692880c1017a143428380870d4258d24b7c0152b911fe606487f892b704c40f8911e929f171c2938b0c928711e401880d7026a1eb249fc14502361c94a2c848f0e8a580421583649277033c06b8e369127154409485a28bd317a444984e08623124c1884933819e572a494c68d116e21c4276980e8ea3127434684e08aef19941338309052d14ce1ec8269066e080c38e866b120e241447f89b71022209c86990b3052e5f74740835f077e11f412481311a5914b600a870923c2469204fc68504ee027c15e441d805e4ef20abc1572ac10d6627a84ed16a10b5e29986e90a59017e41f91d31146242c2bb862b0ed5017600a806d23ee097c3a4405b802a03b487091f70e91016633986192ac900e600a9232806f1c5c94d96c480674c7494096e8803700c425b8479257d00566ba801b135600544bd8033126610744a1894f006e17f44ad896f2d1a267201bc05b134e345400a894f00361a3c4d5897b0e321984019893307be0c24a8a4033883a016402e805b066200cc01b803900be1a1415e86590a1a137201ace791ffa0b547dd40199d4e41a416a8fe2802b260468a801900b6005427689a6802b016402d841d00ba0b5c196805f0966142400a80bf129e00cc01a8309132e0a3c3a88dec806b19c4133805900b6107402e82d7065a1a6c24e805f096614244a7801b006a00dc6a68ed11f0e35241ac8357215252dc47089070d6e1d9c4fb401985ae016c00d893b003224fa3a8c035006600dc6fb8e091c260d5416882cf1c1d0b5e02d875105ae13ac4f042d780b6006c3a889f70cda253c38c87530d36016402f84b30a120b5c00a841d017e01744948c91250e241c47f974330120cc44b88e73081e0b2474549298ea2016c00d89f70cda253c38c875300b2017c2598509015a24a44d182d105a626c4bf888ff0ec926c602d841d00b201741988d489347016c00d89f70cda0b5c4a7968b2ede25c24cbc05b003627dc336894f0e321d4c34d805900be12cc28482d7002a107405f80371a2e397c0568929250e241c47f974330120b4c4b884151f3d1d4600c8750858f198c16882d3234e5fc446f40198cc6253c3a987190eca13b4331869b093a016402f805b0966142416b8015083a02fc4a7801900ba241c47f8871116e) (q (ReplayFast.packedGroup 6 0x1d7432586430eb61e74afcc73f0db957c60cc8d8aaa7311e4a9c55eb8eba1d7c2d055e788f2108c9a455e1891215aaae4c6410ca21372ae2c2eb2271570e06987a30f62485c3de95c309d60252ae0d12d0e4a1522aa8c72506d30da43884fc18bae11527ddc2a92de9393601e803b1c993cee01f803d1e753ec67dd8fb1049608f47e04fb19f763ec41208fe89f7708fc12682491f753f0e7e1823d1fd54ade26a80a6a55f050491d502d868a4452730cfe7204e1abc816494b8a2a4b622fdc02729d115e625085788a9315041c7401184da4aba004ce610a4e0024008934887071e5439083832aa207063c681c10f1d0e0e4a581470f2a1c843ad81eb0b1e0664032877521c6247431f86410f1a1e3cae08747256e0e0c1c485fb0a92167aae0d0dd07063db2860ce7b09be401a4a5c1810f2a252c39085910332438c860494b8f2a1c844a595510f1d49c612282491f19003623c800c92971e54390874b02924ae43ad95c103d606640cb80dd0eea4f8431f86410c8a191c3c6808f1eda14fc2a1843323f112c64a59271096157063ca872103821e34aa8c63f2aa1568e2cd9896a8c309b4a3046378c5e18daacec66f04ce1d4c252869b2b3a2344450890723b21ba499c559d8dea1b9ca63558589361382ac0c8e330b955fe34b866d07ba09a4481876b0dde35844835573917a52aa29cc5170a7261eaab7c0e53239559e33188b710ce12ecc2a86b0a3af1e648eb555b8e4a16f4a13555584e216ec33f865a8a5b1c34296539baaaa145447e936b122223fc3c0919927355556201840526d623fc8cc91631f46053454993ad16614ee69a991332771353e1348d4eaaa71c94bd9554d8cde648aaa4c75709ea128435b88e122e6610c85455418e5e1dfaa9fc1f5042d54d6126802d026250eaa98c133026e04e475947cd8b26148cb60819d0856137222ec4df2bf21f3422e487b8baa58e4ace4097892a025a27cc47910f613e236ac0ed0daa3b0a248c1f305d212442ea91110556439487c551da24a53229f0c1490ad54c963a993248bc316ec2f09751004607dc9f0551b8046007414155178aaa4344c03504d8aaa62b4c034f9fa0ba3e7c2e3904caa2b16a47944a6f89ea29baa88c5a91de553fe06f806ca9fb3bcc75f85a91ded210639688409f4b080c21e8fa4a9cf053cbc5935aa9c7095403652a1a1a2633a705c1f70439177619b83d90bb93826c37843d2541381e7048e0693cb1a3c346868915650a4ea7189e5051a0a4c70b49e593ca382aa29d453211d536e56584ed155d29be2768a6ea9b340dc77085272085461e1498f318b8e297a5a4c35916922dc21acc359168e13c45a24e239e1e3ca43578f309c0f3e5c1478e22929f0d5c4a74967806200bc0158e068bef18542fb496192c262e44b345c98e3a0cdc3349187087a22d42e490d30c760ee2a6bc06b00ce15aa9e9c5c708fa4f4aa6ac2f324a2196aa61c62b0dd215c2a5ec9170f4e432a9e4c4f5279152dea1a9111290d5296201814f258d0d061a08218a94336c444f549f8a3243c2a4bc725074e1d22a4ac249243d496e256925a920316bc480876aa913103cad95487867a0e9c1be546f8bfe4e0aa26c14d2899518634788d2a8af21a425d528b887a4a2c9d954518eae5b3aa26c6650eae099c34783090d6e23848b99827215118e638f83370c71508e352827b081608d49d696bf010a0c12a10c94723ba65543a454199bf212dc7794f639c0a3d8c25b8f72a813096c130837ca807198c27a985aa7eb1fdc5f053efac422f8a9dec1a927fd4eee27a8b86a7630a3cab053a5885611429cec0c72abd4e4e01580d1224d4d5e06995caa15716d422c90aaa69f06b43fe4bf987b62fe26f9c68d09e237ca317c6330c5e5ffa9a4d5cd096e5142919c16b24654d1e5c7830915214d062dd87230e214b6696c8772a63b5ebc3b9530f8ee61dfc3c088a327394b764f792dd253d4c2619e8378a5f700b409780d50f454bc60a295cea4331514611c1bd2d3d20fe06392191b591dce97d8c2325e21dcc3b883d7122e463441f86f332da4c1639086172262533c90087470926052c02d52f19846245cc67891d25e1308e48b98cf1212308c8cb877f0f021b943138765260a3092611c9170f02245c484862718464e4c3bf4c23922e463434b8c22a60b22f4c0e52fb922e633c978d19717414ba61f88592a55f5c74b7452a7894a00dcb74862d2cdd4a6e1279736a51b020c053515384be094449b4ec3892a143a10ac3e72d4209d419f934f0cfe0854b784df38b565dac35849af86125b6a4d2c75730ed26860769335089614324cdc67d0ec2196c8a982812e2e00a2441c02b005e00c40168df309b23b0a2e6c9a1251a26a42e689a50f362474015802d03424aba2e6d29b131e4a344d489950b9a1dcc3b8859112f22614bfb88830e3e25322e6c721135e438c3ba899b0d0217344bc49af8f2a26bc8df891510ce4a9c974529ba51a163c4d4528da5364a342c68978a51b19b49468867120e4bc2946d28d12fd4bc6336947d13094a6e4c792f1134a4a6c4c252f1931e4bc44d7872d25be2612978c79923ae266c2e788b5233225fc7d189848b9b1734a4f92a6a5d316444bc52a7805600c495345cf805e00c433385cea5371c5c94d92d130214b2e30c8e948a1312342844883805600c425086631106) (ReplayFast.packedGroup 6 0x4374355994f0f2a1cd41b0875d0ade4aec978911d0f061a142c684dd0f9a0da4b82456f8f2a1d0c39f90dd0f120d8448685930ade567c0d1456f8d0a565463a84dd189a15bcb82490d8afe1664ae381a28adf4e647f243618e7e06844cb836107c65a0c328870b0c821aac86e96b9329e481a1b0c19f0e86535c86e8789132e0f8cb4186510e1616ec32086ff050a1d7435592090282567c26e83f3121a460c19882c52c8a164c2cc93272cbe0d842b78af318de366466c934f19250d86328864109ba002c2dd967315e62c74b3d950b0b8e0d82b39cc6f0ffa324ab2fccf704d62bcab22c1bd23b5554e24796d69fab00fc01e8fd4932f0684a6b87350e861cfc86e875d0d56265c31f864f0d4e1e1c19882bd26e231d4aa9870f072a58b60f98ffcabc717348dc49978e6a265c5238792932f4dc43c192090d564374342962d07e61cfc63a94d70e6a1d7426e859f2c8a3d0419895e3132e4392b22d5532baa008cb60562d8952653c26e47838f2a1cd43ae85930b325692157c2af0f05390eb398e431f06091c7f45553aaa6460a9b8c48f18ad11160a08f9087930f2438686492ec20f1c3c943c98eba1c4422283c926e156ee12f94fea7cb28642ff8a169d6b0ddc7628eb5160a2b7c5718ae50e2a1b8a98fc135225148f6acf80af22053fe6320865305813f9612b942522460e527cdc2a10562196a7cbc6410ca60afa7c8c75d2b793e16bc1812a989b191498f4a4b8c7e5faa524c48908d50ad615182b4948f0504b164a458b6616d4626415b948e292c524815b14892a2654497749d9b0f7c5294bef95e60d647668bef1d8d3b3691b83d914c93b1e7c28fe506aa3b32164c2c90d6d081610296451d8d2a262a19454950b2a245438a8302b62a1215bd23727c90a9615b82a49e831914b9f4f0b95be13c45734edf8cc2197c5ef4edb967a17fc59d4ed795260c2452a4bef8d5e2fba75acbdb17762e740ad8bc6999f04bc75a456f999e06a42b74eb5826a3b6a759c12f026a3b5a757d23d17450b2e14482cb0ff926ee4dd8eaf1d660d4475a4ec59d8a3e4476f83551f2d25a675889691e813b167c8835306a23b125f7c2051f352cae7fc8f4703523c2a58ecbef17a12c5e5c884f517ad2c165828b2b163a056c58b4d2d825e34b26e5c5bd19562bcc68c8d811ad2597c6e55019826a56ea7c8cf911dae0d5c80c4e67807e00f401d8e66aceb007cb3a566f854e0caaa74c67b29d137d60168031005637d28c1d5d5284a59ba700c3850e22194c8c14ded9bda3802b3dca2114452bce3558af709e22bcab3bd43f2d8559ce72196729bdb03546f64e019bda03640688e009aa70084b7d4d0794020c244ff49499a0a252452f4c6180160ae46308d431aa6461c68351838602460a141c2832ceb008c0bd560d80f202c275ec0db00fa58349fd4e7381aa39ca75bcebd1d6d11163ae83c30e21026e23e85c7088a026a721c24b048609247218f928faf1f5c419839ea7fb4ff40a856739c863e2ab38d63d0051382e705821d2cdf17043884e438472390c7d84f8b848a09347c54ebd9d621abc75e4edb9d961abc76d4115848a0452b2fc3512caf2bac2ff8ae8aca348dc577564d82ce00a208ac35502293cde8778208937726ec1a983551e6d59167c983531f35489e913921e888b11143de56438b524042b20ca21142911164298444ac77191c13c8271267d320ea988c82ac73034c06b8e0488bb179c22e53dda7ba3ef2b1ac0c500d931de7878e1918ee40029eec4813191424641f84f109ea5002729ce53212211dc83e4e53890211cc8434e138e4a0eb43a64ded9bda033c06b8e129bdb37fc0698f469bd737ac72780c71bfd37a66f68de91ca5288627a84f1144137a606980cd1bd1394e70080c71ca537b606780d7019237b2739d3dd27b639caa6dc48d29b537ae06780c91bd5569e5d18aa316822f3416d8a1ca9b7039cad343a191be1ac208ac131022a0e82755ceb71d5606a47734aa989ea13b45cd4aa78d562a9ca6d8aa8ac6758cc537ca6f14a558ce3558309268e13b4549508188e64202b16c75d224a51e20e5c1cb3145026e147809aac57032c0688de8ac3b0b443fe560daeda02fa9eaca5f06122a72058d3d50161569ead39606abff1704320870d267e0df2afec5c72be30a3c52f53e990024f5a27fc03f09fd377e52e83091535362eaf1812a8a1f039c2874943a456250a65fc13d32e931d633f88558e4643123ddc12f2b4234b43ea800710aa10fa384cc750e121eec6e485a91baa122462b4c758e121eec6e485a90a8e3752384c70919f9315e0a0856a8f77315c32587091bc61d7c3ae875b19fa37246dc80d72bfa1d0c6b781350e7e17d46ef824d0b2612cc63a87bb19331aac3ce4c75805a00ac65f819d18e91eee239803f0f5e1eec45384df0c1e32642f395591a6d315e3848cfd1b9216a46ea47099bc61c246e495f12b2a4fa46ea84b308fe06040c981970332337c65f8c5718ea362c079813301a601cc04a87bd24261f4cab88d6f0e82377cc64838d1a6d57c63af86550c861d6ccb78592ab2b0524ae747098e1257c29f4c75f0eb6164a384c13d1bc6064cb0695ff07ae1d7438486570c96190c3ad879d0dba1d04311910f2b2a0afc9f4560d827a04a48ed55ff8eba192c321875b2bfe1b743ce55ff8e0e125c2458550abfb)))) (q (q (ReplayFast.packedGroup 6 0x5a15bc721031a1dd2102c57f2fdd06d62158522802f1aac86e994f002e16342cf807f2c5e1e0ca9d859921ba535c00b86ab06620d9c102874502961cf42b5923b08de123c20d8591014a58bc3ae878f0c7e193489298ff271e525c1c6941d0a46108471186ab036a117493286af246e412a102c0170f06029420d86ab00fe58bc86e94d706621e3c31f864d028215ac24b848f257217643a498ff0e4a269c9db821f040a0ada22ed0071ffe405c7de8e7b08ba403a3c1c01708361e0a5fecbd717362f145f7ce9317551e0e03f87830f1d24366e58ecb06a23b02222c0d52c550d8634282be806b1c849c4401780fe1aaca6b90dd088a2fbc00b858f0b3d005e5f7969f17de1aac86e959329ae00d439c8016806b2fbc86e95c7006a164c48693fb0d56564c03f855317fa1c94391873d06c2262c8208ef320520d4c5034bfd97de4374355959329ae005a5f7c59900fe00d42c987210eea18fcbc94b0594ba0f7c57341b59d3a3ca4820905f201e0ecc0da4aa984b24b4a553c1a71d2100d60cf8034950b09248dc4a6f8e420fdc95d49bb8e42265e072805c93170c0471181a71d3915be71181a71cf500d686e94d700fe1aac01a844591d60cc201ac0350332167c2bd86ab0a0a437403f81a10b1e11142b7807f29ae0d9c2cf856d1bda01fc3ae958301e251d49c78da50602388c74e83fb034e0a149ff8e36888b00d40cc86ab0a0a167c2c7807f29ae0d9c2bd84448adf23ac0604445ac821aac282807f0eba560c222947511d64e3c6d287230602388c553835915e62ff40d4968b162d0d9e35585bd0b76654c512401780fe560c0a08445002e125c51241d3a1ba571a01ac07f0d5658bca6b90dd06624374a6b86ab00fe14142cc962f006a074c05f878f0042007c31f97071ffa164c97483f70e420fe4b6c821728420e5c3a28367201e377cca0926927aa3e7c1668a9511822a421b3c35915e62c74b198e7914dd00d61b385990836535c355807f0a0a58bc2a9878f23ba18fc52481410ad6125c24785d9060239cc2c981a107ee4ae41fc8df5043e0e3401a93d524d258cc7cf82cd150a2a545488fa5147d00d635585051daa04bc01a90031f0e3edcc44900c806b2a9c58e98f700690d9e2cc83830b250d0e06f805c865f2aa45c084f117110c0687a8f4c854b0d9c9694191805a487a03fc30129ae437403f8145225a03e4b4f8f8528f25db4a1a962d1ffa4d9400f8191030a61b203fc32f02b601fc19786ab21ba653ca6b83010f2618fc326814100da123cbd1407f865e01fc0adc1c52b2d01fe15290dd065e01fc35594d706661e5439a87430e7e0c042a9879328aa18fc0a095970ad6123c86294b7043e057c0b083fb02b501fe03f80a6865f0a9486e86ab29ae0ccc3ca87350e861cfcca78301068615bc3c3832f148e4abc2e086412d06551caa7884707264cfcae480b31f6232f449e81a1025e35b48938cab2ac50d06323898a865f437435594d70666653caca95c72e660cbc0cc8341043e081481f8ec52ca115be1a190dd0d561cd4ca783010f2619242b789971d7a075422249978d564374ca7834306021e4c3c1d37128d515beaca8425832e51aa1a1c2a521ba0c0421287870ade0d0c0d193e3014e00746cc4343854a0c0439a8795084a164c3c183fb06865d843858a468f070c04b95456fa1ba265a212c7350e7e0c043c9863f0f2a164c326858b0a3e5c1c8629233054a437435594d706661d0cca7856f0682087c5f78ec50f062b72180d59f06010ade1fd8ec515de2b7c5718ae1192e2b9a102cf0b07f60adc357820486ef15fc2c943018e6a1cfc35590dd329e1e24152875d06ee0c040a292f10ad60da495d94352c96067c9b24369833a5722180c377054a437435594d706661e5439a87430e7e653c3c287890aa610942c6859f0282073c957856b2eea123c22594b7043e0c044dd81a106d126ee15290dd0d56535c19987890f0a1cfc3a187350f2a0ddc212858d0b3e073c9ed81410ad6112c247846f255e5dd40d2994f0aa6087c9ec8e43060206849da8f0b1dbe26ec15b8ccf23721abc4cc8df313050c063ca874303460c041fd991112b115bea5b83fa884b43740de95c686030c04731898a856f0adc76343778f2a3f941bb4361963a2c5c1b08715171262645c04377854a1e2439f87430e6a1e541bb94d721ba164c2cc81412b063e4400e81032d0657fc053842518f90dde86e8f972b8d0d061a0910e86d33b7c75a434186820dda0adc6ab0a0a2fbc762815b160a381c91a8fee854b0da40528369054a05140c1818f240e3af407c856ea40f0a943ca8fe5ad3e3e5e2cc85929b973b1c1ab83531f050d8658b84f517722eac9808bd0854b0da40c5873f0eba0da439a809d054a0d843a186ab21ba564c0cb8f970f0e3f9463a94d7028251e452380231b4e57546e54fe5aee6554ca034f978f2a164c1b487930c9a3af447d80231b3305042b74c6f995654aa152d3710e7e31d43c283690d564374ac994d70f2a1cd43a183610eba164c2be85990af60a948c18dcb2b4915be095947903a90a9688783770e1a0a921b4d0dd06d21aaca6b856f2dfa0cc22b7c6ab06c20da486e94d70ade1e4c39a8f97148d265e0a4978303d51e0e56f8aef15c2456c574456f8d4e0cc4525436986c21d0c1b4870d0ec6443c6d3923c86d3) (q (ReplayFast.packedGroup 6 0x569a2a4c6ab0f3a0b9639a915485c3291c1708545251d0b86523809f02520b84ae280df1aad0b862c681290b46067c0d08a47058a06644308dbd18da027c523858d0252168c6f182ed05c20b942a487031bd20a9c9af81fb1bdb049c8724de98e4a102c1fd4dbd8b463dec8478ea51c7a3adc77c45498b46378c2a44a478b1a06840cf818d013e0664259812910c21aac195913907da291c6de85450f2136f643081290966027c89c8a470d560cac142966f0a8a257c3ae8de909664bac3c6946b0bde39cc7c3947b07263df47298f0504823ad46f989bf1c79291e2d1841f0a8e291a6abc5690ace017418d87030e4a4d1269dc5192d71333e0d49066998b19848d74a4798da64ec760495985c20bb432d48c98ad2016a430c6ab013e124c85246ed8cc21bb44e9439b8e060e5204fc6ab013e190438586512d060e6c3b8879d10c2136c2ca96b890c306343558ecb013e1aac2b3944b024e440a092c125039a440a26dd8ff0b250e6e04f84db144a066435584932896002c01896830a6a04b40cf85050966355c6f28d01198636f406a839b1c8604bc43044db831a1aac04f9501092e65dca7185bb0c92136c3a2819f034235cc69d8d2119c6330ccbe88c8813f066404f467d9f9e0b341688e6c8cab4bdc3b546258c86195426e409f8252027a2e6c42308e2117a04fc18d0b9a1cfc39c85450a82027c3a286ab034218942c9875b0a9214146f6867d065e3dcc79481a920bd19f633e96411ee63b14814467dac82403a312cec72cd9129e5c38b9317062cbc05ac14f1295027e04f86ab0b9a125ca2584b30e721cfc2b4819f031a129c33e409f816a173439c873f0ad2125c35581a10b22129c312854500da03bc6f185470a824e1c388955b213a0feca12809f0185187e88883f32245129e2e681a100c6151439f87390a82095412d8591031a067c25984a70f62378c05e8549270e027ca1a83fa88bb053c22e40b58b9a187c25987390e7e15a40cf81a1031a02d433ed1fb0a8a1ec4253ca471ef502d60d0867d0b9a185430f87390e7e15a424b86ab0a8215142a3806d094e03bc4ac8de30a823d9472e80b5010e1aa44c049598a8a2562523cef91c7a291c7974959a2aa1e423d8c5451bc647ca2e6c1990b9a15143d88f7a90c300fc3d6805710a221844ac4c99848e09347d891231f051ec635587b10a0a1aac2b387b12896151c2a285cd033e14d425984cd210a331484a90151c863262662c12f1be633147c34c998496035401f8df50f461eb442d885112b241ca523c93324261fa4ca54959884650f422f47b1a36217360cc812919321d744ac81a11bda06340cf87350e861dc466785410a8a151c2a493871ea2506cbba992b07f6164c14284b3148e372c2e687b0948f3ec46f68eab005a291c7598e2b283e37ea667cc990eba063439a877107ae1524c958f708f633ec46678f271faa1ec43f581e509ee44ac7304f278d5e12047f3912b007e00f47da47b1905e1ec41cf847320493b1e0b491f69c573b1c79d81a91e4d37ee6fd81a91c553ceea1d9078948f3cec523495999321aac282943f1d96134426284cd24063d44544818d0e861dc490383fb32225e7c4ac52078e6a1d74b0a85410a8e10cc7b252038e6a455464c4f979f2e33f264cc771193147ce2a48c6ca37b0a141fd51b18a8a34f28aac75d0a9143d679281a920b50036069800c927f5a0c49f49ed88e627b2641c12f190543163ab9766a12319d498249af8cca26ba82ec66130b9414e0e198a483f3021c0fc4f8b84923e2a43dc25b10f5407e11d9658894f129cbf0500d849e58b26d7c5991b5d400e334972280b7124c02d4ffd805e61627f7c0692bf5044e01681129fcb105c8d845e98d2617a24f6c0d313d93ede34291f29f4b19648de4f9f9b3a33740d48cfa9f2f367c0d48cde9f231cb496f4f87870e622a7c2c127220615227b8ca0f141a287450989d78a2a275a220c441079a0ffc5a14f658a8248e27a8c5411b493bce2cd878c9dcf1c8c30f87489dbb15140ea4ecb81c2653a763d0531dce407ca9a905c9d8b092480c460581a6181269ed08f1a7a4052760cea5280238f2759cccf1d6507e617881f89d6f04bc8484eb59dfe3d5475d8f3911923cf2711d05b291e3fea703d4ed25a60e526e5cf791e961abc7b74d999b32035c06a900a9b333d2c06c8f6e86370c7418d806c98fb035c0648e9a948f3d947a88eb71ee211dc0169202931703acac9456fa2aa1ada210c65f0cca297a180c1fd0aed056e267850880ff125c2b540178842050403f80171b321e44a3c8103020a056c475953b0d56398c9758a490eba154c3c693410c9251d4523872118fa0c0419580a51b950c0673983011c46262c2b786af1c0d372ec9d8dcb17013a8e39087749ce764ec5064e6389a614126f5d4d524dd372e5d18b9d172a4c045cb445d8a2a272a210c6ab00fe005c3c68dcb08ba193431f842109b9117600b807f08ba1e42222c4451bd511763ae814128f20094082810308b9372e6e5807f002e056c3c84e4388fa11dc8364e07834e3a8a6f9c12f026a3b726e5c07f002e372c390878d0c9a1c042c585929b9701fc00b8791071601fc3a4849718ad366600b807f0f22437420d95c698fb005c03f9896921b2434763478391d608da22ed3412db9108686e994e86cf15fc2cf4017ab3e) (ReplayFast.packedGroup 6 0x286c5d08aa1029e0042172c7952b45003e261809f05ca003c5d889cb8a8a46aa172c4c30b2a34ec326979505ca52fa007ce7309861d742b483d70aa63e1c34f8799128e46ac1fe853f13961b7c00784e91c55272e8d5853f0cf236941fd400f94de56fc36d86df0bfa51cc19a800f182230ec93098e70a062fd2007c51508ba272c5148a3924c22464281800e94df56fc2a98e5314dd3e1e739809f07ae3b9e59f8a1b17d22f2c0a78515328539ce261809f0b3646ac5d88ee71ce53e0e0b0925e9dcf130c76cc51902c262fa739c4c3013e0f5c430c59b235639cc5f444c390c2163c26188610aa63b645d585191b5216345d98b9515c23b9c5c14ed989862eac094886109862ed42a983d7141e2ccc66488a90b1a2e548588b829d6719b42758900898721842c78ed910c214643af81291d660f5c5ec8bd7142a1c5c7d88b890cda2e6c3b3849d120e23fc43390a109862ce41a29801268251cc39a8bd1304a1b82261c403098660dc8c68a9b117a2f4a76ccf8310c214640948eb307ae154c7c38fb1228e46bc9b58e2b11fe13a48508ed926fa46fc0b58d3b0a86358c9d68a9ea35f36a45778b9117460fb45328e0917be1c8c9c35147a28e4dac48388ff121221c48508cc90f4e2cc497e8b2ea28f2d045d18b9109d616ac66488a89f6316344304f8787ae154c50e936b12121e9c7c38a0b216228327c3d36b11fe42842a986771c5646fc2748f8714313e0e4308e431d653b66322864d1f61390e1eb8bed0e2e16345c98ba50cda13ac3b3890710ce3b64721986090c33acc4308f83228e0fc47a8c3d71ea1451e43083f11d6604a44308f83228e45de1eb8a13179a4dac47f90a126fa46fc54c94231791451e759812910c23e0c1eb9097a28e4e6c84b8fa31146245c3b984051546508c8df8be4a28f287479d90969f072ed41eb83f1179e154c5f68ba50e2e3a4c7c186671c8710d49fa486182523acc4308e4321e240a433a879b22620f5c420ca0f166621045d750f19752283c59994a51765390e43081291d660f5c66586750f36390c5e29131214b285459c8bd310831a444204e439d6604a44308ccb1c8640a633a879b2262284c59b8bc908064634488883907ee0fe4572949114b5390e759812910c2332c2b485670f360f5c2a98e43141a16441fc8df32fda3df6597929f1675390e3cd8675094a3e8c45088a51146474c3b99029113a11043508e4331fa56fc2fe8f7ca0530ff443886970cea1e6c8988a09143210042da8a010d4256a472189ff2dde282a665c3d72052284c59b8ccb179940a61eb9029212f2e8c9cd8a0ca0533e8c45189090ee64dac7b2ca1d15fb100c5a04861976a04a475985690ace21845d2879b0cea44c41eb8a1f16862f645e78be72e4e22948e98afd154a1a8472195bf1eca2f82430c129174a0f5c50f8b4317da2f3c43083f3029e2bc419b92a6a04b1daca61876897fb2ff452e866f17ad21865f68bcf10c2299a7eac7550e5a4af48df4fcf8d4202dc9b04e438f3619d47214fb5898a1b7a7d8d5f90dbd3e1e34e86170db93a9e8a386671d4e241a1d6c3ad00d93e0e28a91d11f453df659798e716753dc693086da9ecb2ed45c9843d0cd216d43ac869309d6639c86d8f650bfa09b40ff8aa49ecb2e4c3ac8bb514ce37cc13498d317c13d465d98ba9172a3cee8ba91770ed13c9e348990c9e0b46fc5e44ecb8c2a31d2759c09f0aa63acc76583f11cb93b9e38c92cc9d972644759809f0aa639742c78d749d832cfc5e58a1b171e3ade201931c9aeb027c5d8809f07ee0fe45f58721013e0f5c59f8bcb328e298c5768ba1171e145496e867104d20cdc38f8d5717ba35d49f78e6c9cbb2ec45f48bd517422e3c38b92cc94f72cfc85b8a1a946b2ec45f58e5d146a30dc53d8b232d2a4ee4565814d275939769b588ff23322f2c72e9353239e06a450d4eb38b1a3aca75acbe917962fac59f94a514353ace2c88eab813e0f5c5f48bb11ce72f2c28a8b2d965a2e82736cb3f08022a8272ec8fd12224c3a596d4c526d52b5e5968d3115ad394e33b8e43b0e21b7c281926092071a4439689029c5749f49b54dfb8cce25b26f9c3810e4619cc152956b1dcd37a63338a5e8bbb19ac2ee4533920e14cc9f94dbd8a2a35d26abc6970ce209a4a48877d23a61bbc93a4a6fb15e2db2152c0590e461fdc15292ee947b26dc85949bbb24e4632430c66f1d250b865bf8a3d07fe2b5a04fca6f0ee2027c17086510c822184005843531fe65944dd4a6f813e0b84cb288610ca21904005843531fe29bc0c681790b2529be355879d1377373c00584350b7616f4355856723da347c58e47b1a496563a170c2e10ee21ec23e3d6030f8e36b23d8c6ab013e0b841fc87210ace425c1a186ab013e0b841fc832b02522a2409486ab013e0b841fc85670e4231b484b89bb0eb629bc19582c510c24a3c2c787b11b7931b684b80e900b92a262c788eb0b45239e949913906360fec1a288e6948f0bbc89c42e18d56291c28c82e10e6a1e74878859502d234ec25691f885c3151443082e1065e423a523c2e10b2515260a491da85c30b842a486ab0f3a1a9c39a91550a8a1e4a2a4c6ab05c2163404f832b07e60fb4355809f0e7e04a43ce830707ae152454489e51ee2291c6368f0b1536569c4b98b3898db13c45498f0b174625cc5984a478dda))) (q (ReplayFast.packedGroup 6 0x2fea723ca4b2c91390e323864f0db938ae7dd82a9003e59a270bcf011cb206b47af4e0b807e00ec72843658e6e04fcade40fd86ca03f4a6f4df38dae1e72514c1a7145137be0728f9b251937a6a6e85049b7701e40398dee9aeb35d478b81a71d1935d60d481ab1c8d35b65038a1d07b628226a9c74f0e961c8ca4e4d3388aa114c035957a99f708f41218f808edb1c6419b876c99970934a1d4ca186a6630a636c137237130ee24690f8987331d410d44a9895214124d0c9a10a0930ae3998710982b3284c674bfd88ee41da03bc07700ea23425fac725284d02c606480b0961b1c5c38a871916192dfe3378de896f72f445d5843d17112dbe52b8a5f087a294a5a6cae524f62b7256bd9711d852a2652b83dd166529ee107805894df4dbc57343ad875e0eb2521c7010e8d28ee93087469473140c280806c946f01a4a024a018d7e280251ac03b1463091c9e94a2d84e600a2515d41d0e9928a6064960c94031b2c4e5c0e7251925c68ba94cc92b72b941ef8a5a928f2f5c59c83db15cd130e35f84c28823104439449218c8a193436f48e78a0603ba464d00b1fb20b3482d486186aa0a3c52146378a2a18da420c0e112e1152634f96a689871b2c32d44a781ce4ada1a1d085212a179c7f04323acea354c080967086371a4434b93f7213a3052172c49709261b72152c0d5019e385a0b6c49709261b82092c00b08fa11c46dd401187fe34c2007c0110b1e003a02ecbb117ba10f45c7400f80221dc42c8812500ba272c0cf819900221dc40c685910342049402e800f0e160f8c2dd87050dfe0fdc70583f10c9219042b485670aa6130c0b6834311921b642a28f850e8a34746398cbd1ada33ec7cf895a82db01ec2dd85bd07ae154c81484a710810176007801107e2192404f816d00ba01ea0b6cec1176104960d0818d00221dc40cc800f0c92190437f85690ace0a940928343242205b2092c1251db90a960088771001e1924779859107e235d2008c00f0ca200442a28d3a82db0d0c8fd86de80230044172816d054a1e64007807b07ae3d4484b917682db003c0b682e5802204a41528799001e01ec66590f0854b00442b3800f2a32192432886410dfe15a42c984db0a0623247b8405d8a8a1e32008c31b1d55003e02e858f06460fb40088bab002201741728519064636a42b3800f0b1a1d7c1528bd70a7f29745738b890f8a2f42152c05904ae0a921e1c59523550c8e2b38569001e0b94170805d18ba0fea02ec05d07e20f0a02ec54500b90b6e8e9961e80bb004417291ab001e0c1c2b4856707861c843cd867510c204a402e832307ae14fc51b8b751872306c16d8ace8a7f42945e243c3801e0b9400885670ad20f5c1708bfc85cb027c5ea801185ca0fc400842e587861514008816b0a320b943b085671a76459c322864d2cda51cc39a892087870b9400887610ace152434f8799128e46ac1e183c50a7e51cc3b092e90cee248432d45498022152439a8541270d152600892e9096606840c6819f001e0fa42b385690252168c473854907623cbc7528f7b1c7a3be40d380792c06259e07993fc90c315a48a98fa7299d0b9600883f105c90eee3ca918885cb0b9418dc09f0aa6163472e42e580220fb418d8011001e027c1dd832b233e29ac1728a2a87770c6c008809f07ae154c5f483e914690c6e008800f07760fb418d43bb80220fb4007879d0022218420885690ace057cb55870318da0eea430c32b001d0eee1a18edc802300444e5801107761e5400783f906560c6c544928e877700443ae83bb0a32165469d81690c9a12b4bca873524710eee1dd809f07ae3b9c5d843bb8022027c76c83d710c22ec218dd6a50655004618d83f90636163c1dd8011063604a400785670f3619d41eb83f70b220684ab98df32ee649144b38a01108321045d44a018aa6130c2538a5b1426264c5e48bc715ca26ee20189ba894f2804201931d094d2806505929f142d130e5998f7d166d0eee008831b0252159c2a9879b07ae0fdc5da85911be60eec50f8a6715e22f3c5c98269066e053cb8743bb96de2d3494f8b7a8637004400785690ace0b8400881290776003c1fd8c5d21e2159c2b484c307ae4dac47f831b19920c944ff954d14010c6e1eb831a89870f5c2618a2d185642dc5b044c396822f3450e8f6501690eee0948011001e15a42b383bb1c862ed21ddcbb507ae287c5e78bed16860b840a793b914cd0c9e40c930e864b0c84191806c86372d0459b8f3b16610b86192832700d90046008858f0252027c5f583d714f62f2a008c09f1762027c00781290ad2159c75a801118ba0c6c1fd40118252027c1eb8be900224dac59f8e6d11fe428486986f28023003c195809f16fe0b841f98ad6801f130c4e5800f013e2f52007c00f07e2003c261875d00221a7c3cc894723565e541e1853f28e661c42c94011801e130c04f83bb00222ec21ddc5190b2a5edc39a83c88023027c5f48bcb00222e82172ca3b1462289c008cfa3226634ca007c4c30eba0f5c00787950e420044172894729f62374bda83fd1eda0cd45998a0f17522e540a783bb23be5c6a172c011013e2ec2008c00f0b1e130c00787210f2a00448aa89468023130c007875d0e421e5404f82e500223db419a8b3f17960f5c50d845d07fa0ffc3c786a7154100463ca83d7251e1e441fe8b3f1796) (q (ReplayFast.packedGroup 6 0x348c6828d6518592dee059800b006210d46a28db50f5a26fc9158d2718aa568462c437b801632f46e98cdd06f631ca0bfc1a102fd25960598ce901a2316a0bfcc9502fd12662cf84150b390dee29389e881431e6428240158b762dea004c009001610d43288641014254dca87857f031613741bb8795002a168a050c009001610d432885bb0c82062c26e8b7a8013028412e85bb0b820024a878c9303464f3c072837b0e1a0dfccc0865307a6543c3a0800b086a16f42df93e712ca00e485e8499024e11b2649c0092a1e1d04050825d32ca1dc40d0838d1a1e324c8fe8c958ca61c341c583d4992704fc4f195370f8216f42df828532b221140058031086a12646a296350f5a484c4f9c00b2abe55d466c49e3aa7a316a004c0a104ba194c38685bb0b82002499283d31c02068c9e7837f128e0dee1f1879b3109028697b874113e6002c21a86530e1a16f42df89e32a6e4d141e981a31926096499f83e30142466c3ce8593007216541bd4c938e820e3469c99812a6e4c144f988450f82002c01886490ca6190415d922d0b1e16443ca93e300f6393417f85a3034a07446788e6d2372211a640cc81192616a464a5345aa6e27cc329870d03421dc43ce878907aa05fe1d3817e93c74bdc3a0930513e621141c689e31a72376299fc00b086a19042e08259267d4c9e2dd8b7b00154c9600584350ca216ec32098ff16f54c160598cf701b233a297bd50f0013194c386864100120f4c7008ea3074e251a004d50f001105fe3298641067205fa6dacdb500154bbe0c592bd89ba54aa957c3a722594a9e67781371b0948b6386837f0ca6190415d93e69c03002c6c28caf2a5e334a6ecc7c1001600c4893921f112a33e4691922c9a130e2470045b1a54e16c41218d0892634abc4988cf8991f00fc01d8c8e9b8716ec2e0951f07e6644a422c00b08f211ec6e147c1908a1f02004c1a10016376423d800b1bb2373c661800918f1348e00584351a454ae60658c80a56f096c1bc437389a60dca957c139026e33aa953c5b11a7d488e15494ae9ffb0a3c7fe4d1f9a3e65f452f4fc383a25a7a735c54b17e939a682f85a920c5393601e803b1c9a39a42d48e6a9f6b19dc7da865a9efb28e46df482ba7d220aa796c249062e488c1cc4e4b9efa3f0a70bce17035606a47254d079a0e286a780cf011e594a3e36082aea40719b479946bd8d7a1b24b1e4db588e211ec6da444da29a4a5410b8027089942061aa8ffca0db120423f9080813f027c00b4e659e2e53b257cce6515f1414609981371d613fb6ca697e689ff090427f4fc58a4e414271dc02d00623bb233ec67d1ffe3ef416a8e7a9c6f38dc71d4dbf8c8e36fa7c7c47508f641b27a9c24d048e3e3a4e8c5f113a13cc68238f99206e0a4c7984e65859a3992741cfc51fda0b3c7414eb9a406410a641cc832a623d4c09881351d714a362b4856700d949d630a8854a4d31124a354e6585a23992737c3e31cdd3db613991369cfb3db41978bd495ef00fc01d8e7c95e72bcc57b4fb3882a56ca737c2750d06292c626865a95f33ecc7374af395e62be2925c14b0ad52fce5f984eb181d0a6e101866b0535433e9df90cf11e54916a5e9272a46f46fc5f14c7f8e6231fa91ad1490c565602908d3c9300d481e2789516a1231e6c8485203a07e16a47ab51f7a9423e8a8f9c40105b661325ffc4eb17fd47be8df9273173d34c66988a98a3db65045e551e1881a482a8e8c7230c3a112a8e7c7230c3a31d4247874ca37b10bc23651b18a2e14545d351af86122a528bbc5b50d2a2692234c02708d1178639185e0a2eb19bc88951558cda294a84ac459212a24128a9c17522ce47828a3c309152d450625284a116893f562da8fd4a1f716ccc7150f1820a5b0286ad0d511f542de1109434a14b1c8c3a350978e2e1c6457048b391661832753c5b31d4d4256445853ca10b12948a0987aa0ef1c644e7502f8c32016476e874ea05312bc25680289fef1a94494c66312513b3e7fb85271d9d17a622c85e887830cdc1e04fe99a622c9a7f0c51328553eee38c93249f631c8ca4d472b84f61caa7cfc4c509853e6e350831f2d4d377e6ef8bd4985f1cbc6174f95871607520b7c70b0e1a05bcbb04f9396722f642008a9a9f17191432686d89f0f1c043a44e219c423fb27c2ce4323dd32667c58c991f26090c7f44f8180e20b3c77e4f7d847e09247de4f718056449c3d687d524265cc4aaf834f23793db61978ba109d62e3a64cc24b19313d6e00584352b913b7612c82168a1b3d6c2788edc850701a4030850c8117022c1414f65ad86349412f874c9eb72ec42aa8bbe9ea32f0459a83db15c52a265448bb28bf727fc50e83df140d17862fd85e09e0354547804e379c0a16a471b4f17aaaa09c4a834efd849252b2779d4531ef538868178f952be238824bdc0d1049225ea773c1f532c53956000800302a535d66ba8e551eb5333e6678f7a9dbb2e542aa8b969cab35d477e81ad1ca937c603980791be13b6692886cf0d8658a2761cf75035241824bdc29121f625ea760c6450c9a1b7275ac07d2ad208c40144eab81d643aa74bc03f00763a5a74fc61713a13a3e52582b92cf219e4c0b84c7224607ccbf991849d1b100c5974e7392b2107a72ed5ed1ca70084aef4e519d3e069c7954e499c9206a47474e499e3206ac7244bfb8cc2) (ReplayFast.packedGroup 6 0x116a300c5c10b7e164c0b281a28b630024002800b0e1a16ec3a2910f2a3e31ba22dc2bf06f74cfc02a41c98392289432486410dbe0dea0e4c009000a002c38685bb0e8a443c0e48c6e879344b4ad6943486e7485cacc4009833e0014004800f0167124c62b4009801610d432886410166001437f80090e920dcc00780170f3263fc1bdc00b0b7601721b9c00906e61bfc0598749000a003c3b8800b086a194438586410f3a06340d083c906f6116a1e4c70d2f420df432983d507f6386c1ca437b83a216921b9c6ff001202cc3a48771001610d4328870b0b7619040c6837306f6187c1e4845b8b16136a1e4c70d0f120e521bdc6ff001202cc3a48373001610d432886410342063432486dd0ee21c2c329870d06fa0af41fd87c10792136a1b9c6410c9202cc36e86ff001226443a442639ad234fc3578d7081670024002873f0392063405941c98c9216ec32085bd2f42096c36f995281670024002873f016616f42df800f315205fe1358113801634046e78d211986338c6b98245021f250cac540b3800a1cfc24b86490c821b7ca80809b801e15aa004c18d001101563298641057a002c21a85bb1a3d0026002800909260056007924a801300143a2809b0e8616f42df800f315235140d0838d1a1e002c0188d011b9e330c6718c79025e54e2002c009030e0012004c009002a3354386910f2a3e32ac37f874b0b7616f402a826314da0dcc56b833b0b22194c32082bb245a235452040558012005466a870d221e547c6558005001610d432885bb0c824bba00ac18d000b002466a86ff0e96194c38685bb0c8216f408783d3000a33cc1318a6d06e6095412d8ad7057e07241bc859127cd00160878005001233542fe86ff0e9605fc12f86d30c02122c00a81132a0609ac4f1800b086a194432084dd108a24c414283e31ff207f40598cf919ee331c67a80d3096e55d40398423137e1ef402a9349109e172c2aa8bff08b502ce3b1828513c624c405987f513e6484c3f48117220607740d4954519e109ae64787d112790056002819d002905fe329870d021e00140048cd50b7619042e08113057e644c08ac3792259044e0ce8004821f067c002c00919aa1bfc3a5826b000a0dcc0d1400580123354386910f2a3e32ac00584350ca216ec320800502264af2002c00919aa1bfc3a595030dfe00243a58cd50da60c1c386910f2a3e32ac2fe8931050a0f8c1bd80051946348c675811519c90016422800b006202cca9987f502fe03cc08787d524561fec00282451631001600287ac86f716ec2de8b1f16422c2c5918b250e36366a089c84500123354386910f2a3e32ac3298641260a0aec2d8811306f625746ec411399f2328c6638d2302250dee98280090e0a54cc3fa84b301e656dc9f181a7190109ae0048cd50dfe1d2c005870d0ee21eec6798a6d06e608e412d940912ca0dec67c8ca3198e348c135847b0227255c089437b99aa16f42dd826315ae12cc329864119e6096c53682bd0e1a502437f874b06f61f06329870d07f65e3c3ce47bb8dfe00243a5877119aa002c21a86510e161c3432084db0ada5d840d084dd1b860df43e086d32a061eec1428789264e278c678889319ee09ac5794893816654cc3fa80f327791f06004870d06fa24c400586530c824c1415e85b10f82278c4498cf71a460032449c00b086a1c14a9987f502fe549425b958b1a961f543df93b08f834c1400584350ca2190426e88450b7637644e3893913ce27744da87c512b91eee369879c8e0b16c4422800b2a661fd40bf87bb0a4e35ac1f2d58b28ca042215bcb3914ba0f745eb41c9801600c46c28cd3254e319c6868d431a5611ec147803d0391005600584350ca2190426e801480134abc004417f9a3616a468c409b801610d438587050b761bfc12c836b2305002604d82b702fe00240c586ff0dae3d940c683e481370adc3a0809b02fe062c00584350ca616ec320818d057e4cfc4a4409b82fe00240c5800b0e1a16ec2de82b70e82026c1f187710f364cfc692837f18c21644935843b00ba54ac9e68edb07b22dba21dc00b0b76319c68695fd1b1d026e15b817f0012062c37f818d01361b5c7b283e587ca3fe204dc17f056e06343a0818b0ca6190415f933f031616ec63080b30f8212cc21d809a8f8317042df81650b25026e0058d85195e319c6868d8f0a4e026a15bc17f0c820adc2dd86ff0e8e0024536817f0316194c32085c1031a0afcc898d9108770cec916417f80161c342dd86410dfe05fc1f188930eea1d0499f837f087633e46518cff19de253c672443b82fe0f8c32086ff11261dd43a0933f0e0a002448e8f650e1619242c881a327c6512c035870d1a12343c32982ff090e35143ca807b001610d4aa583d30f8200c405987ad24560e2c5bd8ca9087656846664b7b8166002c2dd85bd2bc601741e693d51a22171c6d0489382fe1dc46f0817f00121dc42c78649112628d61c5878e91271c2c5a588930b3905fe004817f0346134c2c98a3514da49340508df2946b1c3437f870b2ec200240738b7b0e8202843ce86ab146a02ccafa92b919d128d6329870d07a60f943e0800b0062194c32082bb245a4f8c6868c8b146a363a5bdc6ff0012602c3a3417f80121f0400584350b7616f437f81a102fe29b4cb2838d249a343c36b8f65050a14142598b4b16f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b94c0846518c8e193c36c46498d42612a320c021004e12b447d46319d8e5d82317d72130f5187e47b8ac28c0319cc36e45c19ca23dd22dfc6970d222aca2dec911094260a22ddcbe3154258845ee45b197264c4c5f0450fa272116e00280df0f6110ee12592ac87c70014515438f8726608420f437f9de2149c837437ba28e29621b4d1572e210cee19d8e491dfe06b472b433b9c923d7219cc005071d0c46381874a860b122c8f5429d88062cca135c3fd1c2d098e1ed876c84a71a648f941c98e1e3b1a0bfc31f1f9d05ce14e8ee682df00ecae141478e36400a096c2531a110496331954881ff03fc3e64117826e26c208ac02d2a71044e0178a30821f18c431740978e2e236203dc48b1921017606a8ec480b719bc6a740558e364a2a005c7310df50026076849323450016002805501d61bfc03d81490012016c36b994e8013002c002819300121704386910f0b76065c3b1821d067601ec02a805d0e7e318421d93e7123a16444c5405d801600140c980090e1a443c0cb87630676190437f877500b901ee005800500aa03ac37f874b012e3352005c00500aa03ac00486530c821bfc0a3800b09261d0c03683ad11b61dd412c833b021d002e00280550012075c00586491d560cec0c08193037606f45a587931b6a01ec6e98d891b3a32f46db8cdd076604cc29380f328222d745a792452885043e15d805c80ab002419d800500aa052432486530e1a1bfc0c981971eb6043c089910f0ec6476c0dd81bd02de164c48e932f065609440dc83048227001400486410dfe1d0c9f68775037a05bc2c9410f800a065c7ad81930ca61c342dd86410b820afc089910f043a043c28793e68227194c32082bf0e861d1499f811480ab00243868055000a064c88781971eb6002c66a951f0391043e386910f0ec63d6c00584351a8632bc6868c6713b221846af4055800a051c00486ff032e3d6c02a825d23b606f40b7859307c624749974055800a01540cb80090676064c3a086490ca61c342dd86410dba0afc99f8c6106fe10ec9f383830b1e044c0de800b0b76043a089cf5b0b4639f46e3410f9bba31cc8c38d1c80ab1bfc3a3800502e6019400486410eea1c2c3868181032e3d6c2c99761037a43aa004c199000b0014087811300aa00243868187033a045c1bc8da704ae440c3e880df251a0f2208bd12d021f045c02a810f000a0c442c8811300aa001408b873f0012043c18884d30dae0cecbd08ff919561c341be8262821f04942c88125022601540048005022e1cfc00584350ca2190426e97a10e1a0df4329833b119a062c9f3812d19a633bc6578d5f1a1a363c6c08f5304d6043a092c0550e1a002400581132f42116a08bc0550dfe044c3a48005092e544c00481170e1a443c1bc81451281045e02a86ff02261d24a8980090c821dd4002800b086a194408b94e1028251da08bc0552aba1bfc089874914da00243208775000a16f42e085bf022e15a40a28593315205940bf411780aa1bfc0898749000a125c00486410eea265c89686008227044c00280090e861d14aa1819d1ff20452089c3a700aa00140a587430dfe044c08b805b000a015412e800b086a194432094e10e8a1d0c32486d90665045e02a81132aba00240528ff8822b002c2dd8d911bca31e48c38d2082270154002955d00121d0c00585bb2a56364466183571a41015602a8009000a194c320811309a6259415f8117022a1cfc19c834f271a34e45a58125127a0da449e81251a72259400580310b7a16c498f8d3f1ae2318c4dc837a8b6316f46748c5b1aca0dee1488a6086d3002c0188cef263e357a19cc0550b22015408984d30012001408a873f0b82194c32082bf0b760874630843b06764f9a08ac009022e194c32080550226134c15f870d0b76170437f87750e92644c1bc8339030e045219cc70d06f2190432982bf195612c452041178012194c32080550226134c15f80050e861d141bd411380aa002400584350e1a044c08b8369221d045e08980551eb600143a28117014a4cfa08bc009001610d4386836906fd044e02a8f5b0b76170408980a50439044e08b86410012015432982bb067232ac2c881128673002c21a836882270014089873f0c82192436e800900aa3d6c329870d03160f4c131c5bb0b7a2bb49f396571b1d044e004811700aa3d6c00584350dfe1d24a8f8369195625440c58112822f194c320800906720aec00287430dfe1dd402a8f5b0e1a062c08ac3d300bb4f9c6c8405580aa002408b891d0a090156002805500121d0c39f800b006210d432485bb0c82170498286dd2a9e045c1f1850f00ba211c08a821d22220d3c69c8263263e26244cf843d12f9045638681148a1f0f8c005870d0b761704887821d18dd045e00280550e7e00243a1870b0ca61c342dd86410b821bfc2878187033a164c15f97610b62087408b923c8b631c343298641057e0f4c2dd837918c24f9c21d450f80121c3400280550e86443c38585bb0b8216fc37f85930a1e086ca6b81650a8a5d82287c00500aa00243a1800b0e1a116e88781c98b7631ba02ac1c90dfe116c3a49543033a015222dc1c90012190437f8775000a1d1400586530e1a16ec32085c1030e0f4c0ce82bf32260de49f38d0d1a86319c1478b6e839316c400286ff0e92072424986410c921b6c00486530a1e) (q (ReplayFast.packedGroup 6 0x30fe0808f0f034e39ec00e81a50186049c61f4d21834a4054acf95830a8a3c3c00e81a71cf6030c61fc8eb0b49256606280bc919b3c3cacf90148dfb356c09b8135025e404c7f58ed501f25a7c1c386fd0a821c423f2c1a527f51dd673f902709be408a176d5111ded06c64ac801f04ea0fb4a34815f069a1a1417687750b1a53ac24d83fd029a2334107967d0362284c2ba88a30ee6287a0d8c591187e0ff40a683ed1a4206c45e78ba9178e2b945e691970d2e1c7c2d98667122a41a446841b18aea229445187e512121dcc0d88bed176a02b4c5d8aa52f122faa690cba5172a252c5cc4d1f9de20d4c8134d1b8b5240aa4d0ca17143a28345098ed1141d031e06780c71cad0bb61f68959233a53ac13a88cd041e009c12b80a5134251aca14957d2dba0bb419886c107161d3a4d0d19d05da0fb413a88cd04ae03b4361833092b325641a6c34d02c64ad24accd09014a0fb413a93f11f4a452c466919d04ae1a143b081671a3600a4bc4895908924aa426e87031341346e0b181671a3600a436192689a373e949d78331023603a4a7081a30892593268ccaf11a32346c56c8d1d84ea5d3268dc699080209b43c0891512221e942c68add250e1b9c6b34d1995ce2bc4503937d122a21c499098449a2319b4687ce8115c1343639283eb22c20ff46784cab976a32ac5e74c9f8cda2c343b341e183c23904293961296d303949114b47801e1d32554c6d7065502c603880cf0162447ca7c87e90fd61a6c909882f2c06024c1cc849d04ce19c411f917e951f06ac16894f894f31504515478d8c9a15f43c64a69a482278a409c75322e90a5e337929910260a5a517d3410e46177c64f974506e22aa2511c69f29a517865d58a23142a1e54b17875d0b2228bc2cd859914d2438c33d83f707f2178421a91d708365e4c8ee868714ba29e45478b51168e2da45b18b71167a099c3ab90aa94f3377c19585050eb209a45cd8e7d17122fd46a490da94d328bc5348baa94671c849c48a3294d31e5439085910b322f145c492dd17a128ce3908a7919ee4b745344a2f8f2a625a511c7210f2a34341f8858f0b22438c5178a2325ba28ca686c415263134261a292b49a0b139443898d89a031a0caeb4cffa92e4e649b7862128fd25561ec895499f30fe448e437d833e0df249bc6632e21184e309893729da582a67bd0e32712297a67ac0c901ae1392679c51924b6457a63fcb850e5e33cc5978c7f171e247484883f70b1e2e3456e8b83170e16d419b91f7170131fe5c18b2f0e5e33d42008a91171246b42aa89131116436422b909d170231fc5c64cf597121cbcc67891719ca163c5c34cf3970a1cbc2c7977b2f522e1c5488a0b171210143b98b8319cb15546724cf1829a252a677c40307b633245fc88ff122242e2616d2f3185a030a03fd36f292e047403f4c55841a3152675c269066e0f64a734ce98b6a1cc47f088f699cb223c8d94b1389e22c4a371c6610dc52fce9dd8bf299c71b0432d4cdda3ba07449754225859e08943e58dac99b31cbc8ae85172279335634688d2945b09dc5164cd38cde4552667d90316853336b4f81a2998f333c7974cc3a86a4a6c9b24cbd8e4a278a657d2ed268114e622c8538980b46fc6024cab9726379c5f04ca98cf21ec2651c311221d3256830904f0a4e3ba2649cf9b192324f492891f0991f2e1c52d8ae50f8a2f1a645c1870b0d321e1ec8d5699034afc9a04c7988022a62639c5fd2e2131be0568e9a98cf5ca40c6972a98c70fa46d54c618e46543262ec40515313166c088717175118ee62c90de806f053c38b833707b61d9c01b88ff0c765f1262dc405152131664518917319d315e4ce874a98ab44dc4984c2d8112196a615c75b0cf617825fac6630ce2298a4fec8eb13f92dee2da86950f6d2dbeb0d8aa08bd31cc42f44b5d84924c441cf4b4fa5060be44df4b0181c24a42448cb01112100160028e6a96970014a2d46bd800a1af2592c0051f692c8e0028f9e964300149474b1f800a37ba58cc0051bd12c2e00295dc95e700147394ad7800a3b621b2c00506c92b0e002955094db0014c5e4a31800a30aa4e5c0051395130e00284c2945700145fa4a25800a537a07ec00501f92806002993693e700145004323800a0c8a4acc00512b1129e00284a693c70014ade49dd800a37aa157c005055d0ad600282b493b30014ae049c7800a362a4dfc00529a926e6002951c936b0014a4f4491800a12424d8c0052575266e002899a93570014643499d800a26724cfc005135502060028080930300144c04997800a62da155c00505552106002884093230014a0e498b800a31724b2c00524712576002966c92af00147f7494f800a5e9a4a4c00521fd250e002963c9283001487e493d800a5a6a49cc00524d924c60028da88107001404148f1800a563a46cc0052b49041e002810686e300141b848d5800a56aa449c00529b921ae00294f290c30014a0d484f800a4d7a423c0051b492116002947490330014a3d47f5800a5172265c00509951f46002947289ab001426a47cd800a49ba3e0c00522391eee00291248f6300148834775800a442a32dc0050cb51c4600287108edb44bc6ba4763b1da2eca386c8ff2142241c4619757231a23c41fe90b68e172064c6747058cee533a37fc005270d1bee24e801b09da218c43584e48ca7) (ReplayFast.packedGroup 6 0x4a042fe915b00362ba421a8c74929b2b7c4a68adf1ada2b6457793e707ae12946508d1115ba5e248e2935d1501253656c8aef27ce0f5c4a6987522ca45ec34b8aed15ba5e245408401312a2b824a6caef129a2b8cad1879919432bbc6878aec929b2b644a6895127ce0a14252894712e2235c57888a11146466443888b7121222a497a8ae923ae2bb4330868d1e16417465084e50d6e16ac2d7848304da03242ac843a9a1f19846874cb7b0de2ba2652c3d7006a251a651c83d122a1bca64dc8a1122a326c2b84ca18cc21d5c84286e70dc527664ec969e98ef04d406a949498733a345c94aa78e4a161c81683e9074a58943b08cbc92b339a47af48cd9ebe2a9c78d40e381c607aa44ccf431ce2069c783457984d2100c1ec857890f7228448a90c28fbb2f1459c97ed17b117663dd85412d9500563cd891d0cea186492485d9002a4802231c75d2b66525c40c936e8467472c11a86a5046609f409384628f9f30e476e46fd8baa32dc5614561a4ca01ba29bc00f21b914a601e92aa8323269c0d1406f80de21ec7a640b181c6571a037c06f202602c4466415193b2565a058c15100de404c0588d5b0ac105460a8819d1daa06847f58529032232847fa41519ab602c40379013021e3b5429b814d00de404c0eb80b11ab605042b08feb02a214a40a6806f2026124c24b8489201e405c8038c772a6a1ef22b0c73d14d215044c84537829a01bc80981d70162356c2478141021e05462b5800f0345043eb4f8a79225901be29b8ed50ac23c3c37e90150a52043c7fa819103ae02c46ad806f03c654bc0d1834f06ae40047c684d91a661c8c4ce406f8ac214dc08781d70b52403c03795f7034501be2b08f0f0a6e3b54079855301624004c43847b282214d40a8806f00f257b473d45618316158437ec5371daa043c7fa8553032202c47f583531946281a2b0ce190dfa158480746fd832202c42fdc5a91429158680a96531cf601c405886fd03220e2c1c68fff1f7a0b54a7c45379a4e154c2b087250e960e2c29b4561833a3864294810f1fea02c437e8191029a07743f492132ac212c41428a070bf60f648718a0928d2087229bc14d021e3fd40c880b11ffe0ecc504934b215a0f442fd86471d4514a60678e190162032473d807d12b1043e0d0810e82a340540c880b101e656843e787db02a615b42cf410f9c3206347878073202a0644058819f1daa03cc08785a9201e0544ad087cf0fb21f6c44c81530ada641c80a80b10dfa348c2b041518aa6621c266978124921412087ced501e601cc067855301621bf40c88d591aaa44840f181df2a4e54a43ee85290a4a1f9c3f58671200e1f6c90d847502a2054c2b18269066e128429b810f29451f7676a80f301621bf40c880cf2a4e448425995d1310d02c60588ca51cf502c60588d211e1d17c63ee95b4816317c443d8f4d016204d469540b18be20e2c6a2819d1c3244b41a785f107fa21ec7a681a51ab235540588fea8be3069443d8f4d0192053405481d50be23ffc16a8fbd1a7e1f9c42487db1a9205542b681290b3a1ddc2034d499a8a3ffc1d9819f1fe934fe43d8d3f1e99351643d8f4d0192069476a8d4524561fa4ca44d459daa21ec7a6812f145221ec7a68ed501920694ca485f10d363b5443d8f4d2b4205340798079015206946aa87e70fd21f6c909815102a615b428a8d4507fa07546a490c1201e4824c4395f723b2386445089332dde55826a4c54f0b3a4b3c66e8a49310d35167ff81d1202917c62f8887b1e9a374490b87e7019234fe0d2838d1fd604d40ee45f19f7a21ec7a68dd1242e1f9c06481a503ba21ec7a68dd10f9220146eb8f8d025e04d476a8feb06de44b2234c48b13a217c42344d21838e4052652c1cf202921ee43d81811e1d21ee09e8cbf1a8a06ec65280652916403c0c98ed51ab60e2c7f581311cf6038c70c8071018a00b407990152af234843de93572b9a4e742599001050a06647fa84b12ae221ec7e0922b202e21849ee4d2183263b546a287d31a7e34826a2ccbf1cf606046a24c4d8572292c6268f169a8b3ffc78781ad1a9235141a28199079d35267878fff076634826a2ca09037a40526a1c49529c515962b287ea9a7f376c695c38b1fd5349e0c38f0e9a4306647fa4cb3a852009cb274191a02a34fc69090130322153c8038475007e32cc78781871daa34ac2d4900f2ca639ec0d58fff071606347f58ff506a6349c016931e9a57069469090130322153c8038cb31e1e061c76a802d1a7e11d401f86fd1a56487a69fc0cf01923864afa8e7a9a5706442a58d5b1a563fac725824d24e2405c69cc4c710c134ae0c8854b1ab60e341c38fbd04822c2c80b4cb39a4206442a790070a9614d46ad81a91ffe0e2c6938cb31daa269c19c4cb3834e39ec8098475007e06946ad810b1966076c2d48d2b1a5932ce809847501e6042c37e8d5b245e32cc695d887187e403a693c3931c9532ce06b802d196530fe2468840832330fc0d28d5b025601a40c8900f108234848098191201e348c0d2969f187e04ac09f8feb1daa00b437e895f1cf603240d381ab1e1e3ffc1c98e4b22520d4c0c68ff49a4711ec23a9001200e109ca0a4191834a30fc095806103223ffc0d481ab1e1e598473d41919a42404c23f85a9034a30fc095813f2d3e1bf41c98fbd1c9600f406b81911da9))) (q (ReplayFast.packedGroup 6 0x17f418393630122433425e843518ea30326c7c8e9176d2d1620198ce91d32e646398129142521ee2c883ef170e21ec27a8bc490f731e41f7868b0eaa2e6454c98cf093a09b448a9567121e2f1a1acc58f166e2ccc2c883ef0d161ddc28a88e922820d645a285710a1621ec451872d10e2245c59e84e1232e115c84e84fc91d316441f781a50a2a1a2c8a083590ae2228c8b98b45114223a4436850b09ca1bbc59786632132469c16589a4968b0d648a0868b168a2d4464d88c12ace2d4a67cc591165d0fbe67c83ee9b1744dc51544fd888213f450f4d89827a476a6c2ca37291536060c58d089a37443494d82c08747346c7aa42138746084c9844d758b1e2f3a6b9c58f173135c62c88b829ad72ccc2008a949ad331fc5c94d65887a26dc43393b3219212f21f7d3c107de2ec41fc8683006a16445c7851509422fac98e92791cda228445182c504e2245c93b91bf0b750fbe5d897790b222e3c5f5931d07fa0fba01ac7950069357e09e948a93bb03844ee4cb9a25e3a72193c32725e9150e6b186170e4a32e43a4854329ae43741d7923a9ab74dfc37c84032659356625084f52acd10a613884289aaf1e54b174d55865601ba152c2a51e9603447014d4f88fe120c83d4d4b801e271e0a089c68f83439442741438f82050a511c83714461e24498857b1a925dc42cf4d4987d23cd26a3d6432015346e68d90269a8b41842d4905a913749ec27a889a8adf1a2c2b74d3fb00e48da695d0d10ef5349e184806e9a47417c26f90569a4355b468fd40b1bad343e19b82529943163c2d14c738806465a4b2c96520092ffe93e876a963319b4c31947c94f71a34c2049f98f2a4dca4dfc795274d26c628c875f2681259673b84df2015219619593c500dd20eeb7f930a8df74bd45ee467f8e4a469438845498d0a196c13b8f6c86fb0df41bc437f8c8211b20ecc9470b1a152428281d910762fa45d1868d162e2e449f3875f176621946b6867f12ca0dfc4d884350df65bf4c8249b197662bbc837843d17be1c8c63a89b10e8a347a1bfd4bb21125744896837e92cb005c9608f508cff20ec2a489f917d22c5c28281d917662e8c3468b910cc61d642ca857f002e3d442aa92c91b823c8c5ef83b50cfe10d486d4865907627e45d985490a0a07645f48ba30d1a2e443318b170eb21664c708aa304da43ec5ef89650cff4f9c33f854910762e8c4fc8be91722198c58b875910ca31cc63a4965907627e45c88759086a371486d4865893a198c47088df10ca588cb138be5086a49d243ac6992ec5152643a854927ce19e41eb875f12ca09c464886a12cf20c7c15d89bf2bee60843fb912292cb152443a883b13f216345c88d6d17461d64551826d07fe1a6c056932105ba21c45ef891523ae2a8c34d8d6d161e107cbb1918d1a8e3d445f2854f303121d641d989d161e21d42cb8f51174616346878b9090eb15249f383d70b1a21d43af809d04ee12bc58c97da90eb20ec4fc989d161e4f9c5d18bb30d2e0f5c0b0858d172219043ac81c910ea4d445ef8aa304da634a43ac75f14f64d043d4c521005115260ec869f2f3a20ec9f389f90b1a2e445d184eb03b21a7c33c83d70ebe35b4bdd8aa3185a09b4056932107fe3a6c74588750f121ea4995854883b320ec4fc858d174607645ff816112ca1e74794908f0766074482f4965a7ce20ec4fc858d17462ffc4b283d70ebe348469192211941348e32686590cf23e6c18f82bb0dba096c30c94251461328641d858d194207640948b0f17461a5c7a89873122a21c4a5c84571ac63aba690c83b0b1a32845d181d902c22c3c8af8f511a1f406c5d949659a1e25940ec4d0f8a32147c41d8b0f0b1a5c1c5d18b911ea22ecc964920717be1fdc5f449658a32144441d89f902c22c3c5d18f51176625942aa83b31e4525963ac8aef1ea22ecc19b872f30e6155438f89131b8223ba0ecc83b0b1a2e8c5ff8b0f1ada2bf44b281d90a3e14642d2905b083e5a5c8198eaf20f125966b6883b161e16345d18ca10aa62bf48cb89170f4e42c20eccd6d10762c3c57e93e70b1a2e8c5ff81d912c92ffe2758ca092cb41644b2879d211907666b6883b161e2bf45d1869727ce16341428d0f17fe1e748cb905f279626a44d68b9117d2245420f81db03b2198c60a88b7058a1adc241843a9a1f35b441d8b0f17464f9c2c68ca115fa13ac24e875f12ca416c2be893d1a0a2a8a650c83b172125963af841f1f3624f418f84af095a3b04399896493f32d0441dc83b07b62ccc41d83db1a1e27e46508b3f128e2cc42c6928123ae0f0c59d92c91ea13286650883b07b62cc4330883b0e320f6c9f383d7128e4a1c4838867116e433400d9711234e024421a8307149624a42fe8c751db53466346849d09da1392687c83b07b64f9c14287191662163494082d3128d341634b80ad1a090b4e33686970ea64a1c48388ff1212219c43890a10f4e4334921919725fa1dec3fe82d30dde5fc2650c58d250120ee4a3894d15ca611456f8d0f15e232844a68ae515de1d4c56c91d723562ba42cc8d6d1a222a04136883a9a231e644754d0f95be32844a68ae50ebe2bbc9f383d70eee1a5c4a38d191502252449e96792502126c048866d09d612fc43188672142241c3bd86e5250d32864a38aed15de19844a68ae527ce2b84a3e890710ce22dc56f858d20ba) (q (ReplayFast.packedGroup 6 0xe346ae8131132f064c6564053892635fa024c049008601442dc85b70b6a265c644805301e2040407c8cd1195a01e409887a11aba200c1c682291a51014e029805118a216e42db85b5299251b429a85411afa28ac22f885f101208a4500499780a6014462885b70b6a03744f794c928da14d42a08d7d1456117c42f8809132e2806694838d1aba44b40988cac93df007405e49978b7216d4114445b95ae141494184d108b522165358b7090c72f64202840315364eb459c47fd8112162a3d8c129172d1e26345868d17491c9e13694ac8def34ac37292cc8ca7241c48a865323590da6331836925850b2e24e868d0cc6219c43888b711a212fc92182cb14f51a0e19f8d0c8d03556ca19909d025210bcae944ef87fe12940a784ef0dea1b9c37786f731b51806201805a8a630294c1691230979080610085910a61171601a8a668a632ed4c7d92f517d914ae0af9214897b0c7c13897e689570c7c13884172fce448cc16410d821a157429743f58eae0fd2220c757094a3352209c79d10c90d5e4cb8db304f64eb4350840b0956058cbef802884032ed430084130a2a2e4c2508035040209d41f6844106ae5b8c0a68d0886af10f4450835710ce49dc00d8679189d11063008201006a2e4c28a8413068a4ad40a696e306ae309a100c20116850d5e21e871d0b86228444f88a3136e220448493b30a620d5c64f42018c0212f4209871d0d02171439388ff040200d4a408c0084031c9c47f887f10c612f434085c7082608042e2802f066e1804142871d0b8612843418bb50a2a4eac70784410a5612ec069835709061e243d692132abe024c03a970e8f1300d44fd4727976a2e4c8cc90de8d070f6c64f4681972662ac5da46018c022e4a0a3c20318a6379c45d814d10d222140a34601976a104c5338571840662aa25ecbb513de2e4a220c515087a383c099852a88272bec5888b2712322c1a164c2c912a62ec2164c03517521104164841317560b6c52b8a9504ce104c54a868f0b2204945c142c987e2110416484bd175a1644633867b0e4e1e24a7596bb29d24bb437f44bda3120faa220c2c9175a2ea45da8bab1ae20fe634584a11ab2326a1f7c3fd25b10fae355832b00de0b6e8d78a5685930b245da8a570d561e541dd832b1a4e2a52164cbab0592295cbd485ff175e2ea4345865f0b660fac48a8867116e0b6c5c184f509422694c1f8289097d0fae507937d28462a5216dc6810bfa1a2c3ad8871116e0b6c18486af152a09ec35292d50cb6115cac28b9485b729ec5ca42c98cbe44fc47188df10b24284c67980707fa0b241f58ba68593295c9c18ae08583600c20182da84ef1864300425791d61e545a08257166a5efc59b93071665095e59c88eb0f322cfc5998c971661084e2aa8b32841f17f44df409d867655e44c840358b2200d412b8b93041e1d6c1f786ab0d0600d451583a704ae0fe41099367067a0b040ce8359030e5a840c9858f0b220a1463f913704ee0274a4c808f09360c1c28883a70e4a110416281290a82152c3a687fd0bfa30e4c678911190a45cc16444418252107c2d1833b14150b262b88a2084af083c01a83f926ce095c160810b0eb62ed425e8be084af0fbc34587550cc61a0c1fc820f058206741ac858f0eb6095c5d48bab094213d49628c9b116e1adc1838d01013a09944878d8b1851095e1f7820f0582061cb5080350b1e1ec45008b1d178e13d4a8b868b0eaa198c250916b263a095c64d86ef088222dc46881290592280a58ecd8f18692806107875b145614443d883ef0d16198c34183f9058206742c7859126c62c7418386b711c245cc93c8bc68f63083c160810b07f21d6c25ec43d0e364d9451581fd0a224a221acc2732dd50b0610783f927310276010801d013a45a212bc8c11775084e10783f90425086e46d81a2841f0d64bbc820f1b020d62107cc7b06b206c413a834d07de1aac1fc86830eb639bc1609437275e095c08d806d01d2068c10d820f097a2802291d3530aea12845c144bda1ee4bb425e421b87f21c841ac834d07de1aac63d875b1cde4ebc08d943704ea1a0c160825700da03a40d1814d060e1ec40d8858f284a086c97f802707fa28042918cab190a15045f84cab8cc628844a58b82990b1a2c64288df21421e025f8c5fd07161d32510c6630cbe2fc23fec6ab0a0a28545108e350ffa3a6a63dd77b06b11ec61ac83f90d060d143d881fd18f51ec61ac8d09029a1ec40d8858f19551ec61ac834d07de1aac1fc868314025dec1a28d0918f6059c107802921ee10ac25ec7b11d961aa21acc359006a35d401a8359176a00d41ac859117262f6425e8be112322e9225ec3f917b20fbc5c986831aca2a9425e8ba49acb2f641f78b930d1e356445098f8806b0fe401a487b8b6610f4a2b87b6897b13d4250868d1f4635944504247848e34b21acc87b0b1e0d6425e859107de651c6c88b83152214542008c0c9b2336443458bab152a326c6ac9839175936463458d91263a326c6ac88c108022a726c8c7771b1f3e4c31d487b8b1e0d6425e83f90d0616441f7868b10f6651c6c78d651935363e63f8b830a2a4dfc0948a0a9acb22dc4338663097e1adc048830726c53036879877290f7164419783ee897b16445c3887b04e22ea41fc868307de1a2c3318bc509ea545c6c7891510ce22dc6b29493307e) (ReplayFast.packedGroup 6 0x3f2c0498285096253b41a78398845311ec241847501ca40e4825903d099a113c18186d52fe61412108c18b1e2905f6ac3817d1bad082680e8d93047e09241268fcb1fea412caf2849083e700fc967903c83671a8447886da8213064c77240fb871a3f2a072c47508f640f4213903880f7131c6c987ba80af1814a0b4053884611c421f405183ea0a8cc894049807e11d463b403984ba00e2017c04900a2360c0178d2900ae04fc1c58d7700a635e403d8239048208f46c68d412302438407480df01ca35fc6768c8918ca16a406cc1ab05aa20fa03dc07b195a00b40298d7900ae00bc694803d00a2360c02485b90b6a08a4400880901b2096407d8d41007235fc23f945f0f5e319406b80cd19da32240dc93fa80731234076803881f7015c06c82590b7216d40178d29045220043f3807b195a00b40298d79071635dc01e80511b060124b338d7f091a475401c8ced01ce03846328c890356652a06cc5b90b6a00bc6948229100643bc0298d7900ae04fc0288d830b66342c80f828501b211fc2418d7f1b1a43841308d4129b60a3c63240d98b7216d40178d29045216cc02b807b1016233c4048cad005a014c6bc813f007a01243d780c51a2618346c6407b80ae00bc69485b90b6a16cc07c912d28b20d3c685823b281d014e02b802f1a52014c65680f900f608eca2c8d0a80a701446c1847b00ae0e2c6bb802f1a5201242dc85b50a4e014c42b884d10121f64114822d047a0b1416a8d411912037c11581b280af00bc69480511b0616e42da8d5d047e08a4401885101b232b402b8d7908f6014a02bcd5d005e34a411f85b90b6a08a440190ef01b232b407d8d0b26ee01446c1880b119e015c6598d8c81f716e42d98355041103660288d831aba16e42da802f1a5208fc114880b119e015c6c68c5100f635e489686fd261101ee2dc85b5005e34a41148801007a01446c18049006211ec3d18193033a33b40678c6480af16d42d9824d09061832017c38d1aba01446c180490b6a16cc0178d8d049a120c41a40538b6e16cc2938442805f0e346ae839118a216e42d9805302120e44628870101f607cc03d8d4100a609541c68d5d00a2360c024803f08ea08446bf80d900ae35e421594292612342c896802f195a0d54bea421180a2360c23a803f009212548ea8ced01aa015c6bc9701085650a425984cf1a1647fc63240fb80f635040298255071a35740288d83009216dc2da85350a9a35f401f847508be217c42d883322020d3c8968cad005a4becb338ced1afe12548ea407b81f6049c094812121c235fc108854d0a3635f403d80cd01a6322475a8c648423014c1c68d5d072231442dc85b3021103ee029838d1aba0e4462885b90b6603ec084c7111456131c8968d0b195a0d5410490ef105a042207dc39118a21c0408280fb00f607ce6be848b24c503ee62880fb1afe035c0668ced191206e44dc40fb818a095424a91d51a8633b408e80cf0192319464482e72ad101ee0288d8308ea00fc029838d1aba012462885b90b66015c6bc84912612342c896802f195a1eb41aa8f3680af01446c18475007e01242db85b30062555c02b8831109a110c293839d01f632b2029c255071a35741c9839100a2360c628804d0f9609141248701020a342c6a081f309220ba46bc831d00f60b0c6be88f91c0e086409d85d100a6019430d832d05be260432d821124ad0c762a58d8685870aac68b96c080a716dc2d990e12b7601b46bf8c8901d2039426f8ced18ca16a425b84f880a331440a0805100a60b0c694838d1aba4ddc3e5824d048a092438081051b1a342c6a0849729c6448ca7681f309220c742e8927523090b0e029823f048235743a28d8c80a70144656802d028201242dc85b500a634a401e822910020b0c676899708f2322406487a308de15aa23cc997058616e42da80531a5208a44008803007a0144656802d0b6e56bc66880f30f4201cc6328479039e361a23ccced195a00b40a080492d960094a168d790c0635fc06b84790f450b0e4cb85b90b6a014c6948229100600f40288cad005a16dc4658cd101e61e84039819718c9014e0288cad071a0e446ae9377140233b4029959511963344079802d18a216e42db87d10e0226e40dc83e51912342c01d807929da07cc12795d50f3e0a1416187b9273a31923e8c04918a216d42d993e10fa211bc1cf8d8d116620c2029ca0119da0e346ae839100a232b401680490b6e16d429a81290a8e35f401f80531af211c422f885b0f460314ae340538a82314424780530fa23632029c02d0282014c501885f018a20cc0368109049e342a501c5471afa00fc024805308ee57ca500c14114020e346ae83931aee265c80c81a503524e7c6684a0181ae03546bf8d4113df09447d349978a8a361a3e5cc51047e09341228d291b1a34e468541b3a82e3342029c5b70b6a14d42a38d7d08ee117a028c05300a2064c6764053a55e35740a08c51047209341228d8d1a1644b424b8ac300da150486e4051a25a4abc6ae8141009231441a78a2b0a820e64087882f034a1fac0ee80d700a615aa024c5b90b6a01440248ced025e04d46568d5d071a44b4694940d0b7216cc0d940498092360c099899683670d3c1b782091a15012602580510b7216d402481a5036606ec0dc8cd11aee322403c89ef1a5208a43e5959a93df)))) (q (q (ReplayFast.packedGroup 6 0x3b94bd2958b2e623e741a793eb1a6653b482585c31f96179c306405380624074822813908ea00ac01f800d224e1f5401c8f150012505c084400d80723c540398031203a002409e81bd0492093411680911fea412c00690e1208100c61c68fcb071640d40188e8900723c5400481bd1b26267402981971c51014e16a81ad0e4a4d3c6d682850f9220146eb8f9d29a23b742e981ed20960904a38403983020022018ccbf0011003681c97a52bcd00267ac80c900a60034004904524ba08a4057992907163c5481a8071027e04dc7448079151e3fd401c90e12072412c0188117100e1f2429480fa815f3d640049045026e003492e80bb1e2a02bc0e881cf206a3a2403c8a8f1fea4cd43a740af81763c54057901d1eb20034004925d208a08a409b805301925a7c77281a3005a57d4269895f150a3fd40e586d50aaa412c1268d2c8177014c0e38366815f014c0d2836700a60694b4f8f591e2a069c05d8e888013567c00480af0177073c9fd81a28013567c78a8f5901923a240d38079017640f407c8ee5005a04bc06c838b206a2a3c7fa8009208211ccacc87c90e8a0e3482585291f9503667ac80bb207a03e4772812f005a567c78a8e89034e257c0a080530192407408f9035139200941c981a31f9650b411f9039241211c482083730f4502ee0a080532bc100360298f59017640f4006992907163c5481a80d902063a2409d812f255e3b9209dc7f9022f0b5407d40d99eb2014c00699291e2a03641c590350192411409b81df0fce485c0388e8900f2566c07d4071839e4fec666400d817640f40298f590192407409a8117208a039409d81cf259e39749fd969f20725e948208e2900e20114006413b817640f408b904501ca3d6480e813500a603244af8e8900e204ecb4f8fc32b1a069481a8f1503be1fe43f582c505aa20bc7e5968708d2412a08bcf59203a04d405d903d00a60504acf8f1502063a243fc82c5149256c4012946d1392464c66e8f932069040e24481cf2c12560a05dcf591b2600fc08b81412b3e3c5407c8ee5005a079480e81e3034a069c0d495832af23a2481a8023003a040c38880bb00de31dc1038477216a365482541e383ca407408b959f1e2a03e47728f59025e00b40a0803f0192078c0ef90b50fce1fac90b95352412412c820849704b611ccacc806d150a3a2406f8ff483cb045cacf8f1501f23b947ac812f005a032406c81df0fda1d1482584ff01f503e6acf8f150282014c6c980f92d3e3f0c05781a5206a3a2408f838d225a24fc7e5834f06de40e416a87451f3a412c2e38d20823f01e47ac901d026a28a4a7c8a8f09be0b547fa904113de3f2a08bc0531eb203248228137022e04ecb4f8fc32b1a06940e790351e2a077c74487e70fd61fe490b882f05a20b546708ff51f9641041c690e1203a5a1c8254117a08a11d47ac803f00a60324772807132523c5407980d907164484bd28f590192411409b805332523c5406c81df0fce485c81a8117039e3a246708d03208200e47fa41179eb2014cc948f15142a03660d4811680e33b940168f59208a04dc03897a5243e024680e8245041101c67ac81370aca0792029cf59019214d42a2854f208a40f409b803f08ea08ec772802d00e2407408f80d91c52014c63b8ff50122489c6a997a4841308247ce40919dca411423a8d9309660244bd284cd09ae132482089ed1d1223c489c4091826e22442af4053a08a11d401f8f59026e364c92e809108b6072c74484b3099a580c81c97a50f7a214c02940919eb2411492e901d1dca04dc6c9806f012209249c98c3f2ca61f54bd294171e29072e80e8ee5005a411436a80ed209609343d793a9114e5e94bc085090b861aac30840d980e208ec7728545208a153c81e84750a6a036492e818b1e2a03cca0895f72f490366772904508ea14d406c97a509b2354a08fc07104763b940168f590192047c11540d9a45e03cc108407180e2084406c8d9302522674038823b1dca1514822854f207a11d401f8f59026e14d406480f3245e5e9426c87250ac6225439d8723209634cc20e8f9c81b3364c094899d0e4a01c411d8545208a153c81e8475007e3d6409b80c924ba57d474484d303163c5403c80d900de2a3c08bc38b2069036609f80e712de412c77280391c565e941238f9c80e308ec7728545208a153c81e84751eb204dc29a80c900e206940e381d1039e3c5481a8e891be2045c0798a8f24ba3fd401c97a5282101c671485451b26267406c925d032204fc11d8ee5005a1514822854f207a11d47ac813701920e2cb299035071a3a247e581ab00e2566c54787c91fea14a4870904a81b33d642a29045047638a409b81a3071604040e59035071a3a2406c8fca839715fc0e580852c36030a064c0cf019238a4afa8e888477152c6c98239945644b2116c13b1b2608fc12682451f96412c7ce84c7135508ae80e8545208a153c81e8475007e3d6409b8535034a045c542925d1fea43848dc824d2095039623f80e5282a4102048ce8912be3d6480e806f1b26024411581a5034e412478a81012b0641141168fcb1f020a142588239207a583c2a78067047601a4232423b804e10bc5158216847300ac124813501aa11d4895422d9eb201bc09a8071151e0e4c81a422b80e202440378249026a03540ee94f90fd21fac1679213105e) (q (ReplayFast.packedGroup 6 0xc64b2d87ff21de233c30585e33272119c40d8d9906290c6614784df1c050c5612183151eae0a3418c43159e7a090c27c8315059a0e2c7ae44f9851e068470144df858a0b3ca9d8e56819f137c0678f6f01a6380a067c0d7019e38d226fc4df2a76033663e8f6f019a395a26fcd9909f213fc18f84de89ff13e406b8d99019a395c1738f3d01a6380c162825d069e5ad4b35828509fe3ce227cc2c51b323dbc63e80cf05ce38d47ec84f904ba0d3cb5a966b050a3eac27fcd1f27a113e67b78c7d019e38d403e8d9905c60bbc6e480c5063e132c05344df9b320974062833301ae03340698e571c0601f405380d7019a395c0698e0319fa1a846cc82e309950de61bc813a89af351c7a541258d1e0492263c0eb301512c640889b70b6609a41ec90b32706491c14d86ad096a60d224cd0c5122a46fa24bc50b0dde0fd2123c4a1048d124685984b50535122e814858a891312bc014447faafe0b4a1e9caa5232e2a4a1bcd0f51edd081e35c86c50cb50576036815d256d05ce5e88b8931562f1208bc17326de04646df9119067e0f4c37087610e8a045c6d5417382324e6419f93590e4a1d840b98187079e0f4ca3488d50c8e1964140902d040e03fa0b9d39902e6061cb504173a7320cfc999811926b20cfc1bc847f04f619440b98b692df217541a0859313161034108447fa732061c99843afa4a203844a780c0828b0a040144119828a0ebc08c8daa88f71c949b786d10e9911e654e8a3f154a2a8c54f866b2709051623c81450c465d5223cc91d067e1c9451c847912ba164a23cc3a708f228e448e8dab2d3e454c2c944798e4a11dc2bd86fe88ef167424c95b2828b4e64645833f028a1c9488a860288eb0fac5d84473a4c21b82234c26b119908f6125823d1fc5117e0a683fd258d0f0e39690ae8277118450a813b1416283c506845f23ae285c48c92c914260f0c508445f88d2286422f8a1d0276282c5078a1f08e3608c961446988c2285422f8a1d0276282c5078d632ba21fdc50b843d08e1118650a845f143a04ec5058a0f143662ec483886708c211a450b446188e6283c50a84750aaa28442a9845f143a286cc5d88ff233204ec39186150e8e1e74506875d2eea3e8cae88461142647ac5174475941e117c50e8a15143662ec48487a7027660bc50544739436283450a813b1416283c22f8a1d3176241c45b8a190d1260fca0193e50bfa219c336875316321274866971f086a0a2463a89fe88e32c64506445f942a117c50f84730276282c01a89ff0ce2283c3ca91d721c6286c2c783f1013e284c50490a504d2185450c85b50d1211c222fc4771436117c23a4477802a11ce50a8477140e0fdc2c78a1308e6287c22f891d143511ce3ca847288ef285c01a89ff0276282c5078203315611d62c78a1288e7285450b803513fe04ec5058a0f08e622ec6298a07322e163c50d88c1142511ce09d8a0b141e21a4234d86f1419117e09d8a0b141e0fe44608a16827716345068a0f0276117c5098fa3114624242c88a1d3176286c34f8a23140e42ec08489fe88bf284c50f8a0d08d23e8c451877307fa242438b8f3b26720f5cb4e89fe827716442c6845f143604ec8eb89a08277117c50d8a0f143e164450e858d14264b7c47e872d1222286498788bd027511c61fa8a0c88d3164450e445f941e164450e98bb11fe46642c68a130a2a4764506445b8d1a0fd222ac51311e611642aa886e889f241448992e4887f21fc44090a1120a4b92217cdf906aa38321a3c3472fc910ae657845488473aa478685271e11107613882bf0c86313220ac393294d0e760b59204847f092411f8fb8873319dc26e43739a8a3d721b7c46d2f910d9e12e9664865b5874743431d824600a2174c6d90cf2651216fcd231d210b0e5f08bcf176a4a7c5c942a39f0e162a130c079026e53e212ac8df0d69091e8e291df26b5091613483dd029e439c3f183bf11461bac4848ada8477439c47f91990fc508b6987891110721dcc4518d5a84571cbc28b92e111fe1dac313862b258908a62aa872f21b23364444863330cd0896195856084235a7c9cf81a284130fec9f38008840f15ec47d41f3893a17a20f2cf8f20e211c484141e38bfa25d20efc51f0865074624e875904da4c8434d91b4839700fc01e8fd6838f1c0c3a4410d8e3e04320e2c75928c106debc6853082df0dec5df4151847a0892057c415015d04ee3bb84fc823f1c1c2a44117838a054208ac4751a9d04267db81b082070ae479840fb8e62425207cc2b91c4103c6015816e81cb1d5c31b40d9a1ca266a064d8eb053902ee13684010ef902c6a7691cf224502be3c881b7276d0246173913880f7003c3a54071892e468a029c377034500e69b7912c80634eb4432400d8e7a2642004d049001206f4018901d00723c5400685452432560c7728131285e40f401f9209208201c402980b11c5101c680e823f049a09147e5904b00f63e72029c1152b2a40e2006c009037a00340298e2901a6357c820400d801a38a4029c19700110036018901d208a04e401c8f15001204f40de800d207a153c072960f184600940788ee5282a41040298057096e40e40f980910f65014e96797a4801b00e478a8073005600c480e90450272002409e81bd2af2364c01f8475001a323489387af0f7a1f54453955f012a0a1425980530472) (ReplayFast.packedGroup 6 0x20bc0098c691172092416e4013866e0f6413490d3077e069407981530fbe20bc10180131cf2093416ec131073d0a6e101866b0e3a0d7c89a8829096a28f2009c1a5005a03cc0a987df0fc220149eb87b50026163c4c940cb840619ac45a880d104a22a49c190b30536491cbee892f049612dc80c85ae8177080c335871d0b660f6413483370eaa1a5cc8c82dd09d65bbc24e8c87017621cc41488e52a5a234c270892f06be032c40388b5005a04c43e48ccb270505ce01a8999132a29745e8820302e62ce4c9384cf17a642440948bd5300e2ee2267c03514ba26644ca8cba82e7163c2c88173059112c62c8844c894f129c59c83f9167d129e348872d22d60b22233c4670ada16740948ca0892b19942dd446788ce163cc2b44858c2a17e4a76914c88cf0d3c2598467089b00d448e879b0c321fdc924800f29ae123c2264467994204949e0858f178a2ea4826831382522eda092c03514ce2f64650858f179e0c4c5a183f102be5d2c2c88953154a4f145c98beb04ce0492189c58f179e0c4c180cba5006a299c1ec8bb5094a3e8c450881106022f9c2da8693306a00545f5430194ce424430a962117d645341808aa487c32f645c98bcf21be22846ac86870d1217dc5f343c18b6a1a444d243518b1e2cda19cc6a32f390cc601a8a5686331d5485093150fe10c5663c8b368627163c5e7834f04010c3e2c78a5a85f344b448642438d2e090a179c72125b908061008be085df053c44e91df0a450b8e5e78bc715ca2cdc52d8bcb170e600c258883c85670cac8f6806e85632f6c7fb8b9c855b508c5d742a9871629a48fa8338820f008c00e810711f50a863988538851b19843b289090f4e241c45b84f114f66174c4c85af0496120c2ac983084bf0d1c3dd898104fa00a2121c269094a1d54a48975923a6244431e420b8806053c1e041ef8ea612748be876e8337099c1368a4e80bf1da43b586e90dd618b402f83be831305bc037417d84ae2a320adcba7172e3a045db40d396662e542778ba8819f2be474140cd8c9e4034aac82bc80e306ac0d48e44809f3c4473f81a71ea9013616d8bb08097034c02580cd00fa031405f804b019a034c6cc82e305de33f402684cb27c5013602580cd1b320bac17380d31ede60b40528e7c8097034c731815b1e7a034c0628cfd02fa3d2c0658e5700fa012c06780be8097034c0be8f4b0196395c03e80c5017e090c79c804f01a6029433c828502fa3d2c0658e5702b63cf40388f790096013467e82f1127a0aec0f7819b0312082c75d8eff0ff61f54b984243809e05f47a580cb1cae034c14286ab02b63cf402680c52a760acc16282f51eae3d74189881b10860f841d996611dfd013e0be8f4b0196395c06982850d56056c79e80711ef2013c026834f0486448ca9d85c3058a0c4c40e885d0c21090e069815b1e7a0e3412f41ef8b86171c61d8f6082b707bc72b80cb1e96090c0ad8aa91ef5056e0f78e5701963d2c069824302b60b547ae828d2d123d5c67e807116d23ce406294471eaa0d4414282a11c7e178cc9c91171ef613543c386a882b7090c0f78e5701963d2c06980c5051a056c154938082b70a3412181ef1cae032c7a580d300e23de479c8dd7100643bc0ad8f610b8e596cab682852ade097a0adc15b051b07bc72b80cb02fa3d2a0adc0d3018a056a121c1ef1cae032c7a58cfd01a6090c14686cf063e134c4e5428d9cc6034a121c2f301a507be0f780713272034c03e963f04861a8426984848487034c03e807103de64e4b1f85e32d0233f4156884f127a12120f7c0d32a7607bc17c80d300fa33f41218f4b05c6129c14282a91e72097c71f4243858a07bc7aa804b009a0ac20f7c2f901a633f412181ef2a76089e03e82e3063e129a0f7c24304ba034c0388f79009a0314692966b06620a140528f39058a07bc28482271ec2200c877965a8487034c7a582431eba54ec17c80d300e23de40268cfd058a0a34142830f1e7207bc1138803062a43bcb2d8f60861f33f403e91052a76105c4ee42439e96034c03e822100e20ff418786ab04863ce412c953b305a46a4b03963a861f0be4069807d2c7e3d2c1fe822100e20bf4138943317c60c3c53042f981a654ec179c6a11cc50ac6415839e81a7380c0698f6f054a0bcc15880c70a0a1a1467e85052872131447842f39c06034c7b782a502fa380c0698f6f2cee0a92158c2a51c06034c7b7817d8dae3dea067c07d05ee0bc4253407182fa01c40678f4b054a032c72b82ad89a64f8a146c07d05f20bcc253425f9e723d541a8922903363d5a0bec07102fa395c06593351e9505f606782a52a76033c1528071018a33f4138849509a6062c3fa81a124a250c412d8fe4819f4cd4038c04b19fa3dbc6cc80cd01a6380c18c82c505ce3cf412f82a9055a3ce47ab80711eaa0d440be40719b32033415682b1018a033c0388035051a251c3a08ef2851b5d24287425f819a366412f828d2d690c667b780d31c06366412f91431b320a363698f7a84873cf40f780cb1cae0c1c152804d1ef2090c7b08315051a0b14a9d4315860e0a946cc80cb1cae01f4b038285099e12340628cfd100643bc80f85c321f254ec49e8508851b518c1138f690bc617ba121cf3d060e0a941218315051a06847ab43159ef2347cb2d42439ef2171c23e8f3d04860c1c16282cf1cae))) (q (ReplayFast.packedGroup 6 0x19c409d8d57173a2a747d188a1114a45dc8e98bdb124a5242092c0e5066e1d6405d872100261e542c880350b66651c0a3826907b219ac10185dd217e0ff4a6088d281cb032c05d8591006a04940728a5f028f294c52b891914a90496009858f0f2a04940378035166e0eec4a991ec824b00d42c78b370776254c19540e580261e542c880e5024a2cba072c0cb00261e54072812587e24e42072cb3b0ae22cca065c0bb00261e542c88035069e12c408890e30b1e0fc40658b3f166e293c5978b3d0cca13d404f8757094205f434489bf04ce0c242fe962304a9032e1a780350b22044405d80cb14ae298401a834f0962298c34485b500261e54871809f0b22294c5fa858f14b606341f8838314aa14144f083f51e023bcc52c819b029e166c4fe40cb8b1e0d3c01a8591022212c413480cb17062e1c5c78b8d0cca16d434483f51701032e134833700261e5487183d7069e00d42c8811109620394123813b1aae11d4009859107ae0cdc13482470276141473e8d57094219c438f80cb17c62a845d085b50d2a0fd2065c3d700261e5404f89e513f226fc1cb85fd1b9a032a072c0130f2a438c1eb858f069e00d42c88111096202ec5e48ba9179616d4344871f09ea027c4fc89bf072e17f409280cb8ce209a419b8759306a42a43db882911c221a41ad86b5051e12fa05dc0130f2a164401a834f0bc229745c48bab0ce2163c5e280bb17a212c408890e317aa2f4c1f885b50d122ce413496f28177163c5e280130b222e2401a8a5d0706080c0a38de707e2053c59c40138b1e16440a980e5049a004c5c48bd1040662ac5d54013817604ec065824d04921a2c0a980e5058205cc0658249017604ec126868b02a619940728013069e0a1c48a891110ce22dc8b98295094213d493c983f097e1bd414489a4852b0d3c00980bb0276032c072815304920934143891122e661ac164428787e200d48d698cf0de21bbc1fe94eb043a0a1cbbd8c5a850f1a2c3328755094213d484c8c9b052a22dc4d28f99050e60fa126c2490d56039406580bb027600d41a78b8705c6093448a98cf2ef63172126c0e5178e00d4a9189b727662ea2124c15301ca032c05d813b0492264c4c78bcb178e254c8488b3713762f22124c15301ca09245ee8b8f040662ac5d84249817604ec065815301ca254c48e83d705de05ce59981731675054e072803514be163c52d815314c61e6c2c8824c82a700d452f8a57006a2974460815281cb032c01a834f09620394531830f006a29741fc81538b22294a072c59101ca5fd4072834f019612c49e0868b006a163c5c384f502222f248df89152ace049624e8b98822319ec08840e5817604ec065856d069e12c433d803501ca2e245d585150af2129c5e98111890a574493a40e5817604ec065856d069e12c42e180e517622e3c675931d094e10142dd40e5817604ec06587210d160fe41608c7f17062cbc1f8977b068a316c6789160819700d41a7858f179e2ed410084b117d616441f040bb817635d405d8035061e04941ec801301765fd42c78591170e032c35584f50a0a40fc3b8908e819719c41ec83370e4200d41a78bcb21221e6c25880cb1792548c50240bb82a6049419b80350176295c38f8110817709240a98125066e0f6405d829b0e3e0a6c13480e517ba2e74332868b092d039614d851504d23f5412980e50dde0ac434b849507e90ac65499621173d0a6e1348bad17622e54332849904a62ebcb108a94817709a42d9866b017616445c18b8f17021a2c1fa424982a6049419b90910f361644124871d049a09a4335994701762e0c6de8b8c817715c45d580bb1729093601a8a5305e6295a124c591069e12c40658b8a848743b45a34153869e08041808125824a5ea45a1412584865ea41a781250492054c2588b3f07f233e2092c12504935ea41a84243af522ce2092c1252f522ccc0b9c203315633e2092c56d006a2974527859112a60922009c0351942049423381730026054c1218a4f0b1e16444a98a5b04930b2452988c114c5090e65084670026054c10197a90b1e2cdc2c88b3331562cba0a9d7a91675004e2c8801282230394397811080273284092846702e600d40098a5f14a6054c531879b0b1e295c1798a5a82a719a42d984f50d1600d40a9891510ce22dcc1f94930496090c137826d295a5cf41874243806a26941874153b00e04460948a5880270cdc650812508ce09a41ec80131716032c5ee8253153a04440948b9d0562428c5dd41118ce246fc48a83c101ef163c5e340cba122163c5ed8bad178e16d43968db1113e437a009c3d904d20cdc092871d0406004c3968955019652cc4068825125e0d7c098824881971cb4a3791c32359004e33585b307b209a4650812508ce05cc3aa80131ad22e342c79091170e2e045c799470486110434b88e507fa237c11993468027080c38e85b307b209a419b875500261a2c34c81530ef2032c41487f3125e0d7c07b81310492203c42c9383276609343eb81108493080c33592472fba4892065c2030cd626dc40880cb2705054e101866b07b209a41ae9491107a26dc40880cba166491cbee843904960c5c411860e802719ac2d983d904d21d540099491107a26dc408849111a1004e33585b307b209a419b8755034a100406590d311a60efc25184a1093e0a6c07981530fbe) (q (ReplayFast.packedGroup 6 0x4c39b879d0ebe12343fb806b0e82020ca6887cf230609cc2c084c2810712340ce85010e821fdc041419d80261d7c24684870dae1cdc0d081df07f648cc0b583450dfe45b41c484c303f606720efc75f1e825f9c08381df1459020e3af86cb0d7e1b5c08189f301060aec1399431031623ea081c0130572040c1ce93e684731b7413b867706dd083600982e3041a331c3ce81a5034606447cb8013021e5a7c11c912d0a9a146c28c943526ca0e9cbaa8d630b264a6c36286b904bd0bbe009879c85c71f9419d420d8026515414a833b034a1e4cb7e9729041a330c9f342ab824e14642c5917109150a6e89780c30a321ff214ad0311e2606a47ab420da7f6291c525408f8c8243540cb808e81df0e9c07783f326ed06762188521091103be14a8375041a0e9c3928cff074a064c0ce9679053611ec3a686d324c23a7c1e480ee853706741d3829506ea369c1d28cff041a19e4978873f0c06391c360829b0ebe345c155429b802603fc2c9862514550a561d383f326110a2e0098bd6850f004c5e64257883604ea112c545138d083e36086cd1285082625290bb120e23fcc8f88128407604448388b710e2198427894c7213e1bd468a419b80262a220c4c6a124c20c9436d417d8026333c5f64173802608220a3c01317810446295835681ef0bfcb8a82fc806b1274682403382ce4ad200ac0130f3a0892009c013006600541434033806a1e5401940358e4a00542c883f719ee03dc01a858f028e296a07bc0150b1e28cc5d54033802a0cc40198015006a163c0098a5d14b629042c88c9d14a6298c01a83f91182297a019c5c5002b00cc00a820f00262b845d38bb50f2a05f2019c0150066004c5708c9d176100ce00a80330d1619943aa858f0b222ea45c184a107f213d464d8867116e5cf4c1f8289052900ce5d580158b22005401986750f365fdc2c7801315c900ce00a858f1796005401997f5041e00d42c780f723da2edc5c38b3709ea1d6413481111732634c24e8173178e2f3cab3891511d103de00a80332fea163c08880f7170d04462c7868d173103de282858f17e6199401a819b065635cc24e8013166e2b9413483f70222062407b879521c5066e2c78b990b1e066c1348b36833712742c78bf30cca05cc0c4c58f166e2f3c3ac856f14f61bbcb544173893a19942c782570f2a004c3ac887b15ca03dc33d97f6822319c42768d4d21f500ce4a9801500665ea4bbd80350b1e004c5c38bf5178a2f2c5e78a1315322b9427a829b26f900ce390858f022100562c780150e4200cc088c40f25d2080a019c01512a6044401984a100262f645788beb2ef62a9c27a944d1549044600a8515041e004c390834507e25ea4171817315c50056019818905de005428a9279114219c401a801315b20a2c1348ae907820444575401585de00540cd42ef83120054019803505de2d0c98e83f707fa32749b29435167e0fe488842ef802a00cc3388515041e1d6c13482ef17860fdc98e9279074a10044508cbd152e0f043408bbc85df062400a80330ce20bbc179c12902750bbe25091c51142219c45b8eb7094232745f584f5118212ec5f08435252a17f449b8ba483130054107858f17721f740948a1482fb1d6c17740158066083c3ad879511d6062400a801302fa0bbe51583a723e905f601a817c802b327400a879700262ba20c4c79503120054065879700262c520c4c79511d600d419581888517145493c889f1102228446188670eee1c6c460843d31565cbc14584c112c642444b0403385de2e4c019801315ba2cbc64e8269171e1994345849717010bbe01980130f2a2b745978b81328e0fdc64e8fa321c62e3c4518b8b0d1a6012019c953041e2e1400983f115ba2e3c2798683029a057c5c9813b07760cbc5c0803315210b8e8b0913b029a0fba164c55511350b0e7d8918484ab1084c198a4c845313dc30486b0841f163c1078bc504aa16445c484a107ee24745ea8229313e2f62114c20f04aa0fdc5d5859117121c842c78bc50f2a4b748718bd0841f16442c78013041e2b9457085550a6a2b745a6929f11422ba44338013006a290456e86710b1e2b94250844d15da13d425d84351855083e64e820f0b2214d416187951ad249ec451891704522ec4c038bb4845349ec8cc88a91146245c2aa929f0b5613d45f58bdd0e5e08a48b58d3f0c2a115c34385f485870fdc871820f0eae164439280350b1e0b0c5d882c914ae2eb45c18b3324f6128413488a1121e1a2c3478bb5152a106410142c387ee438c10785910a6a163c2aa82e31ad20b0c94f904d17b90b8e1fb90e3041e164429a82ef05c62f72177c7250a6a4b745c782e3802e4dba107c59107ee14d42c78ba9170e15542898c9d179641345e7801705c6438c5e3820f18d50b8e2c7904d0f2a2f3a16ed43729fd0ac667182be8537245448b88b70f4e60f42d585fd2ebd0a564878bac850f00d4520425580262b9a126ca7514e229dc8678a7e8493144c5d542478b02496a101c7952635066e0098af082fb0cacc28806e82e70fdcc9a4145b22205141ea415389d61a5c37b4125af8205ac2be916681cb1ce446c40cbaf22118a05dc14f126a23fcc0886e90dd64db42b940138176032c00980f70b2200d42c78a5b170e2ea47048b988027039406580130f2a164401a812514be2eb45c5826919d6) (ReplayFast.packedGroup 6 0x11d4ca094bf02de325c76b4475881e0d149cb835b1bbe319c3c2846f1a0e29ac38b927f1dad11be2078345272e0d6c38b8ddf2efa36bcb5991a102de47b4323865907ae23f49b588ab120a431c44084e931aa10d41c2434d84ce3b8c40a433f9316211c2d242b1931603ba0c1c0e92891045e3a6801d0e8d00ce33c833f00660d3413a96a107d21d8439293990dfe4d940c0818318aa045cb6082b088cf1c8c30c874c8487474439186190485118e13d96b32845113607782ee887357ac6f14431868a0f3a210d28105fd104e7fd8f19204225ec71643fb8e3253321fcc35b1aa90fde14583f58aaa2c4a043c341010e57b21f8d12729e21f5475897311df5020e3af87a90cfd00761d3801d01060fc4206916e87e31cdc37f801c8027004c23c40538026014a1f7c01308250f8e0098b0e83b3004c0ec43e1802625321ecc01315f90f260098762856f004c15b43c1802648821ddc0131ea10eae0098f70873f004c6b6439d80264f9a1cbc013128d0e1600984da8707004c757437780260dda1bfc0131dbd0dbe0098b1681ff004c07f435f802660721aec0132d310d6e009926486af004c6254351802624aa19cc01318850cc600989f0864b004c5ef430f802626a2184c01313f50c060098a6485ff004c5c842fd802626b217dc01315890b8e0098ad285bb004c55142bf80262d5a15cc013188d0a5600989e684e7004c5b2425980262db211cc013157d086e0098be48427004c622420f80262dca0fdc013186107be0098b4083db004c60c41df80262b320dfc013174506760098ab682ef004c612415180262b520a1c01317d904b60098be88237004c5be410780263042081c013187903e600983fa81cf004c57740df8026164a06dc01314f9033e0098ad0817f004c60f409d802630ca03ec0131765008e0098b60803b1d0439b8743003a1d7c1f1401d8026007404183fb0b0202740118799067201f40098bab0b1a0f5cbce868715362f545c48bd317ae2e6c59c826d0cc6023e2da81ee80fb004c00e80830af6163401187990a0a0fec2c0809d033214643a1807d08360dca03ec58d0a0a05841fe81d5071a04fc1d482dd00fa39f4464407d80262a4c54b8aa31542325c54a40238026007404183fb0b0202740d081990af6163428f8521145a14643a183d70ebe1d041cb879d098619e4590807d0dba07f4343869d20664a6c1c5808f06e6135c0118d6b017e2a4c54b901b152102fe20082cd017e3f72011cbb50026008c910936b120a209c72f8af0811f2eac7c9808f019e2b3a047c28b26d623fc850808e819f004c5ba8fe91891008e59e8b7516ce008c5ac40bf966a084c59c409d80261d7cc70893d0f39023e8c68c2f229d020e00e80830ebe1cdc0c686310a320d92041c7370ebe267203ecb212fcd008e2aa96cc803b1cdc3af807d003a16644ce401d8ebe1cdc4c8807d07520eac01187370e82020c2ef858d003a1d0c28c851f011e065c04e979d247e1414351836e813b177c8ed8102811f160c28c807d0e6e1d7c0a181a31d7a3e541b240838e821cdc011807d01061d7c0a1808f02c2106c05f408f80fa1d0c2c695d129761d7c1b240838b1a060432097bd2c02176c03291c921d501f6009801d0f39008e3af87370046160c4c840238026096403e81d9003a1d7c39b87430e821e74041809d25a628944ae836504b23b7401194590b0253b4b85953f29a21904c7090330656106c3c9863f10aa504c05f81b9019e48fc237808f1bbe259455740bf83aa3af40d1409d8716004c041801d0f3a1d7c39b992b0f2618fc327864d0d4e041ca2c809d1d7a0d940cb8f94813b0afca1b821a8107004c00e879d0ebe16542cc836480fb0074009873702ee1e7200ec75f0e6e007428f8990803b020c03e86cd0d821d7c39b801d23f2289404e85810cb5027639b807d010600743af91f9144a14840148a2d04f26514b7680bf01be15ec7ca401d8d9a1b043af801d095e083c32d8a2d04fa021cca2819d1f29020e09d801300fa1b3436087990ebe1cdc0d293ed010602740ec80db070e02fe3af8583144902761a286ff294e0f3c28f89cc81071d7c46a85810b0615ec32d916d15e501f600983ab01061e643af87370e82390c760969303b204b403e80bf013a0e2446a841f0d4229b449e82ff27c606fc0ef409d8e6e1d7c04e89a301b7267414a409d87561d7c04e89b9070e257205fc13b00fb1cdc09680830e8201f43a18799037a0ea491f81290c8202fc35088bd047102fe0098ec1032e391c1d5875f020e046c2c683a9247e04a4721969303b202fc7c980db00b2184ca76837f071606e4067920f155d036e723864129a25ef41b793df01f102fe760846f1c86023e0cb81a5017e3fc4712838d03723f1c0478e8503da054205fd03f034a3fcc8238e271dc23c4c125813300e606e40788e8680fb04b439b80830e82390c76083ab03f618c47ca81df00fa036c07380be83f71d7c39b819c825b058400980830e82390cb4981d90e6e1e643a08e432d261d7c2c1857f144a23541c291a903f503f6240848317f9039e3af8a6d127a029a041c013010643b407580e101ce0eac1d48a390d7e1b5c3af873703be1bfc46a812d03b20bec00987990ebe03f40d1805302c207ee27e903083bf14842c1988081071cdc3cc80830ebe06762bd89908107))))) (q (q (q (ReplayFast.packedGroup 6 0x151c7ee8fd90b5204a401e8f3d012e54ec708814d01520a6c0ab81a90275055e01e8d350086251417e898302ae264c34d84a5069903760208043034a07743f49213025200f404b953b1c2200fc7e98001259e3f44ae68fd91ca658fa04bc03d007e3f4c17592cf1fa203740e68fcd03723cf40e18f03034a34d41a8976d0082010c023804505fa260c4c68951091207744d9872f076e0ecc38c87e70fd61f6c72a9337012e591a1a8c0dd03865d1c1a7803d039a3f340dc8f3d1e06069402098c312d63b241d98fc9067a0db41ca42eb82520372148c043008a4f8c142952081bb00f4175829101ba586409e8f0305860aac9d68494852300f479e82eb1f9a4fec70880030082010c1488f03035212241a881dd07661f9c3f48fc90fb6484c72a893319b656e40cf8ec8852300f49fd8e11058a000402292931f7252b4148818d1f910bae205803d05d63ee49fd8e11058a00fc7e98d370002128c1b58f0325220e2c0328fbf23d63bf45158285052203e47e4436b807a0b140229509050a0a441478fc91efe03e41a7836b06ea3efcbe38ec8894700f482984951e05127e48d84010f2624b21f2cf2120463bbc1f28fa8892f00f401f892d0bda249a24ac96b1326053c09d449189fa123602080431ff640847168fa11c460a3c5ae448b807a00fc59e85ed12ed12260208043035217c488d442592d6248c20189b2883b25ac4a2840113650a564ef89eb1e4e0a52209c0410086011c7018f4b24523ff479c420184022f3a1e6cb7f0ec90ea60df98a1050d0ba6337990a832b1d2c630874e8293104c81840af815e03ac24990ec815f052405781d282930e9c057814901c61d0c8ed838b0e7a003c0eb8173032a292c3c741d7a05a529a0cac00902e607641f1839f083a0f342d19066815f02bc2b383a8815f06542128b89032a10945c280af05d2154c0eb43a9875248fa0ebc1d7171e2e4c2d6980688972e3c17f89d5172510960cc91a10e8602bc0cc8009084a0e9c1f1442585d21d0c0cc80092342075c212844b09120adc1d38ca4891348449738bb088970e9c1dd4425825a0eb603e8147209a0a2a174c7450e861b8407491a3075a18fc17496af0cf20e9c0b943c1878207ba1d6c19501be0e2c3a287430dc203a48d1920d2cba478c0cc8333801201fc0ec41958e861d140ca86e10cee03a48d1920d091e10920cac58d0e7a1d0c3a293e1074e0ccc1d68195014a46840b943ad891e0d040cc919b2d6605ca199d3e10896123c86e94d706660294342862509ba0664b8290f1230507065df8459174102be3a1838b23ba005cad981c12c22193c0f48199015e1224212848f11b60eb48cd817289132efc5d08bd517c62f2c4f08b8e890b066400442e985d250da23ac3dd14c509f632c9812842b08540d8408384f209f4041446f85de423a224ca6115d60f7c10d421da1ba08720b7ca1518822b2c60b8c3702de2dc2223c723022e1d2c30c82ee888319b432a443fa2663e8a21bc8a512164092211c1813255032e3cc80ca82331d848d09399021e4dba07fc67702321d845159399030e13cc07f440f8c3a111c42a44078e1662ea08fc51d21ca047a1fdd1730f4a62448ec43f18ed21dac37292e287c3134c0d143b582d6037a1bbc3e115c90d6e75085a91d390be633184368587629c05e4297803e022415a8216831f063c0ca937684ab008492a4225880a4eb416e421da9ae0ca20dac717087e14ba0d6c6e70c5105be33384ee8247242c9e34115a33212948ec85750dea0ed422040fd98e24a1a078cbf912220f6c37991cd217103661f783f905660cac037816f07f66142050c16b1a1102568b987a52049021e1ff814f1d224a8c78d407987fe2cfa01dd3a3007501c683680fd022a422a01dd33d081e0d149cb832b07621d743bb8c670f0a0d6c14b80d9276a4d2c1ea9911225a01c40d2977d1b5e047409181bd039e05140d080df088a12cc0508087089253dc0da84cd043a289451888831906326401d8115012a393c6ff89691df6382c7a3807901e20fc204ad4f7034211148dc901915ed00ee73a8f49201200ec8369322810f111421180871b763b4c70a89670129021e2229051010e3b3c20381dd10961fba050c56b2412123c1a0407181b24ed40cc8070810f3d1475840718276103c06c9911068a0f54323875d18ce089423a887902c64d2c9cb94ed052e44b49da835b06560684535807117a20a2c54d8a5d2d1a2b9a038c13b0f0a1d7403880df297e02843b6850d165501c609d864702c6021c2668b2b09e206b43e6889900e225a456f41ada9ee019403193a526ea08da043c0870846226403881ad1c9d058e39182c281b30a5c1ad8c670f0a103c1a2939706561d740a6816302be05ac2378377031a53ac9cc847504aa1c8c06c4255881e53ac10e82f901ce2b9412a97cc89032c14145446fa25a0014b4f429786b6319c2078345272e0cac23793b526960f545d583d704ca191c14b8daf175211e603e909717622a541018b94852f04ec535807d212e295c54a8ae1052e5a3434781fd175a45642fe956488df1e142078345272e1d740af8187031a11ba23ac737133911be9cc94a7068a11d42a7854b205a4dd4512839b253611ba23ad39906ca47a4a76846f921a2b821adc40f068a4e5c026840f068a4e5c1ad8ddf18ce1e142378d0714d6) (q (ReplayFast.packedGroup 6 0x5c3c786870c9e4c5c8ee80472fde0174278819d155a2acc330806300c22384359976f1dad018603d819c80bb011c0208043002e1e3c343864f262e477402e866100c22ab455980630d62238403dc7a5012a261c1eb91191505018e2fe85ff214a2ac2030cc9700c217f43a387130dc62ea2030c66120ba238c470914907f6187a02ec19d05f60fd411c404782d64e3a021d3172b662a82020c0430eba1e442cd854518ae1c8c020933d2f361e3c343931723ba0024023805d151a033c171819d05f6077c32f85ff09e204541d0405d8f22166c023813b00861d742a28c570e464cf4bcd837f050e06fc27781ee808f010400480430eba1e442cd854518ae1c94389933d2f364c5c3308047073e0ddc0698011166e3a0459840478cc22a341ed981115062a1c08a88fe80871d743c8859b0a8a315c391872500824cf4bcd93172b660024021805d07b6011c545405d96d62d545af8ed116ed011e13683db16062ca47a78b1a808704ec0a8811b02ee040c056808680831e442a7859b0eba151401c933d2f3614d43c7864f0c7e4c5cad983d7008204b402187130e4a1c8c0b78769008e066448487a711fe4664482882701f20a14096805d031a037c0d08f01096638dc03980990f86484c43e87e900c23d9c7b98ebf2c7203cc27d8bcb1eee3e8ca08406185da24ec0d4994880bb0a142748505250650e42d785ab014a111415e806f026e07f45768b3f16ba397a023ceeb20c606640c680df034225647af8f1b096638bc2668fc513d1010e4ce807a80831e442cd80431b120102021c7910a9e166c2a2878f262e56cc0208a472872010c09d818d04d5010e4ac82df173501061eb87910b364cf4bcd93172b6601bc020828507e6010c5d5828b0cc22e6c7408bc480870f5c021862d0cc204ec143835d03de11e419b94e68087010c09d8045850e06fc0f784ef05b9010e021813b173210dc3b591d311fe46643f18b308087010c09d8b3715ca004454c40439d2611e2020c3f905660fac4eb8ed6807f1c949b78a7914d100f6b1f81d4805313445a74007826a04e47ba4003841a04ea000c097007a000414d935525e60e4c1c883d5000e000c1068922800f192c6cf8f97093e247a001c097007a00041c980c3003e0304031823728aa0e44979829b07aa44bc01f80030a9a13f482a4003812e00f400083930186007c0608063046e5154941829b07224bcc1ea912f00ba01042a9809127f6556c2a889d10be60a5c248400180ba01042a98097007a02449fd82c505e20bdc17a82352dfa08c40008127000602f4aec9137005203842a8842d000e010c3b0961b0dfe24c432d83d7030a1c4c732865d08260a541d1855309ae16a46608e3502ae3eaa021c03d01125bf42124007800201042a980970462000c89b855105ea049c0148427007a02f407095d90a6a0224b7e823527f6001c02193ad05560de402284970916100c0a789da808b337c6fe8f1d1dfe218425b85a929ea269c2938eac8007017404b82f50002049c29a80892dfa08d41c88041007a011c022803f0152008404281450556125c245840313860c244fa89db094a1a4c0a784e71e2221b46fb88968003025c11a822f05ea0b1402e803d01224fec0018001008a00fcb4f80610042021423690051dde38cc8118efd28ce0f94142834f1c0d018601e8089012e08d4020803f017a5764032806101c211ac9cf8f2120f23da40d485fa8113025c11a82f5007a00fc82a808908d611b403296bc8113025c11a803f05ea41542f78d9f07220bdc02e803d01224fec29a854d145621ac0498021011259541818e650919024e827803d27f638b40208553000e010caec95ed20b60dcc25b94f5134e325202ec38d012d010601e809701ba0e4c1c8838d00ba44b40208547149247948974041807a00fc6dc8eef204601042ec8710808300fc01e93fb1c66050404b8007000600040208047008a519c1aa8fa9049e53b489191fb050a170c2eb9079012641ac25b944e80bb025c1c8803d007e41fc0dc969f134e01720dcc097071a40ac01e93fb1c720244808839301ba000c0008041008a02a477a946706aa3ebca768285295a024c162921305364d54c7987e91e563b0cca441578082010c023828f21010376392803d012e00fc1c880dd00ba44bc11a91bd1492375451540dd8e4a36e483f87bb14f25b2a02ec5471baa21aa01ec0dd016e025c17382c503720104021803f071a0474094822f046a00f47b48f4b1eaa41d4b318dcb244900f604b80dd05ce0e3411a822f0252047405b82c5007a41d4b3181a50082010c02281dd0fda207c02e90191fcd01760208045062e0174730403d807a025c06e82e705ee0bc416281a5007e36e480284cb052100f60d281c3039a037404b838d02ae08d416282eb1e2200f470e42eb834a01040229018807b00040208043007a00fc88f87e70fd21f6c42492131caa102449980930bda19c44de91790661055e020804505d503760e681a5012e01040228157071a0374175d0192041037604b838d02ae03740d28041008a00fc80c902280bb069402e4157837200fc7b481cd1eba03760e6803f015225144c181292aee2634a2a841d1366482c397888d1325025e04b80dd03724d5206ec03d1e7a037401e809705363c0c9418157225d0a6e0e192a282af00f479e803f1fa6) (ReplayFast.packedGroup 6 0xec02683fd07a624443d282dd0cc251f454a40d98cc213c448040d7869609fc99d40d3837e62ec5ca40cf89e21392066c287037e62cc03e4089829e0222019d73b006502b61f4811881531a841134099880608b200fc279003d025e0ec8376811b16240464093874e11ea048c40510e900060008e968113439c1de862d21d1021e6478286810b14fc145401f803e5f7a026c04d176101ee458937c80630d14be0816b0061018e2aa80f5232a56dc44580d7115901762278753063223bc47f81ac809b01342308085025a2f5438b805d00c62f2c5d08fa31146242456d8a63113e22042aa98d5054210d45f18ecb0df5000e327945500f6000c88481971a3501eea2a8199034203340ea406380c62fac02e8bd5025a1c5c2c68ba108fe2e3a031c06300ba04b4c708aa102c216347c1992b171e2bb41fe97ac80c704b45ea8717177e15545d092cd0b1a2e3a030c5550a26018202ec04d025a1c5c03183d708c22cfc03d8beb010e2f2c8a9859717422efcc06805c810f04b403d8beb009a118438b94cd010b04a45df407b825a2cfc02684611b5e2e845e58e810cde5dbc5314063809a04ec031808500f60134096871731c236bc5468769120e21c44338daf16aa1a6c2cc856d025a2f543a981550b1a1f84597850516921efc3369243093a12fc6e291132739021603d814d009a0bbc0048085167e4eb423083ed00f1021603d814d167e04b438b876911fe42841778009275a013423080890b2e4644a5884a91cfa11ba03dc12d0e2e018c042807b010e0bbc3b4800911fe428459f81751e5e15f48af80898112024434c915d177d02465609273156902261f683ee810f01ec0318daf0b3205842c6850516923c92042c04d0276018c09687170ed223fc8508b3f31c210445f58bbf24e62e8203dc04d08c1018e0318bca80f304a401d962505de0362031c515165a04b2026c12d009a2cfc03193691795018e0268b3f00c62efc096807917d64e2c078898b15d901e60318bbf009a2cfc09685950b1a2e3c336898b2dfa2bb4be18aa0809b2e8403c8aa1025a2f5438b807b171e4a1c48388ff121221c485087a725fa01345f5407b825a16345e58e810cde298c0d8807907ce2dba03cc12d00f22f2c9838b8f17423b44ace8bdd042a298a03ccba117aa04b438b869b015a16345c79253250d018e031812d17d601e45e59307171e00ec59f814f006e0914be68aed14c6199c8db8bdc80f301e42c68bd50aaa04b438b876912121e9c73e85aa80f32f54031812d17d6155438b858d171e4a1c980890517ba2204c6a843500762cfc0ec930b08e9018e5ea85550a2604b4030c7170e5e113c445853a80bb16342254037829e00dc1ed83370c5a18ac1df91df2d890136535919e808f28ac288853c80871e4c353800302524a8c09d80419eae3a1c0d590308007000c0ea94550f261a9c75e8cc32fa5006600c8041172e0064ad98041177e00640209317152e00640208791262e56cc5dc84f1008e166409d8043015a32e2023c1470cc2056a021c283262e04ec941948b040a11a200cc041262e56cc021801900c201e40268087008e116402e90830bfa17fc2aa90a51759011ead993170f1e010c03c936f009a193c31f879123ba018c1d8807b008e4034042838d0329021690e817280f706fc56f8973039e04ea031d33d1661011e03c801900864c5cad9867d2872060c03d895905aa011a026c08500c20104ad981c12b664c5c0208043010e415c00c855500f2010c020878f262e56cc8ee8087009a01bc0c194391ed616a483e404d80c60132043d1dd2aee11b4235802700d650dc3c1867c810b01e4030804300824c5c3c895b323ba418c042808708b2420cabb846b1d420194168944900dd021e60785990afe289c9c783ff16a9021603095b305422e8203cc0792c22010400b855300c256cc5d082a1179501e603c813b0f22010400b95b314d501e609d95b300860184020801723ba292403c81c120ad01ee1ad8e5880c30064ad991dd04362f8c5cf8c97175d011e7ef8fdb0b523cfa00cd1dd17a6010c020878f0d0e4c5cad991dd008e0ae40f6801708b2006482b80610bfa23dc462914910e6238c4d780db00c61acc315865f09ce0ce416a872329de3f5a031c63f059a0b447eb8e992a760332030d087214a17fc19c4019808256cc15c80170f1e18fc98b91dd2aee11b42359445004e103c3a796d3067217fc00c404780c2011c5d54061ab66018c5fd80410bfa018422c807b002e17fc852874717ee1c4ca5a875080f756cc02080610bfa010c3c88085049201ea042c45923ba154c52482a120ae30dc2cc8a1507fe2212031c0412b662eac28980470bfa0184031807b0aa60a842c68c3680f756cc8528c4101f64bd2031d5b300822eac02380610bfa1c5c28980170cc217fc85294c70b1a30d2030c5fd182e005c2ff90a51825011e3c895b30eba2e6c38b875311ee18bc45f87a525ea33a4c088335186e31042bd93408087010498b91dd0086005c02381df15922abc330806111ee22fc3d2947d175501862fe85ff214a2b1a023c0410086005c98b91dd008e018402e85fd0bfe42940678c97157501861718c971579017627885e9246a23da023d317008e2a340208043002e4774559805d26de2a0a02ec7310b6a06743308fbb0a262aaa023c0410086))) (q (ReplayFast.packedGroup 6 0x12481d40058b3e1d74002401f803e5bf20d6c4f10d1a21c445b84e125b66172082c66107f613c4c2f40e58d1216d40a78663094213d48e388a110ce22dc4d298352e7a60fc358826d04de181ca56409787b6025a01fc12d304100e615e857f03ba0ae40ee81770f1e0af42ca858d007e04145d5835b01ca1d3c102874b0e4a07642fe82ed07fa05dc01c81ad063e13a40f98a6f171217245e841ad82ee1d740d6832901f21e3415743298eba068c3c68b1e863f0c7c042410586b603943a5872503b2121201fc35b01ca16343a7874b0e4a076401f848503b20af42cc80e502ee1d741948105070500fe15e85990eba361401f832887574c848e0928686b705dc0ee8a3486530af42ca80e502ee1d740ee832926de0c6420981d90b1a1e341c182ed2f02092413f81dd00720e2c3a7814506b50e0e92e80f9055e0c7a1add4450eba28dc1d0980b0daa5414a3c80c52a360a146fa8e6719060d560f2806f1c9646ea1a4c3030e9d0ca61c9827e81cb07742c688eb01c90b6e5d38b85177627040a340e582ee5e5486e986901ca050421640e582ee5e5420e90dd057a535c3ae832902de039407a42d7828e086c0df88f305fd07ce5978b5116c607cc59e41058c8a143c08241b982821c9453c89e2821306e41d740578266015a082d2510695038e1c582d70f2204f407180af025604141a488cb074e10e4585810885af04f407180af0716232c09582d7074e1d0408442d78eba267a084c13d02560d24012969f1b12522c0f58cbf00ca03140848437042a34f2084c465000201c4084939709fa3fec7118f1920ca3ba4716906106b6092c09983aa821304241aa83d509fa09d607c839d2061042610a993b1dae01ba05ac0b50076085205ac3ed04ea042405a4195a51a565a084c16b032a042406f427d825a102417582772245095e166812d04fa4944213422387da586a0d5d47d120a220416b413583b20022098cf9501ab058406f40d181a2035470240b583160dd2026c135000e04c467e89d91d75011e20f8393009900fe0d58b4e802b0fe447581430d1600540b993ad029a118c0b5821b050e1cb43bd891122e64d4c03e401587f200fc09d96af002900fe1fc88eb02861a2c0d2803f0436508c023403f87f223ac0a181a5016a00fc9a683d8807f368c01f40b587f223ac0a183fd016a21dc2fe9496816b0fe4475814307fa102c0f7807d016a0a1c4c585e30705011e475807d213a011c3af82870a2a088a023c457028607bc2018a2b0a22088c4c581472ec61cbc489888b008d088e0f7814326fe0a1a00ac30103de09a433283f911d6050c09d8015037e095c143849904361a0435282350cae088c6f142578276262c03f401584ae04ec16d841700290b6e09d825708da11bc1fe8417080e0b6a237c41732f111b612b813b042a01bc20b813888d7198453d88e10f4a0fec62c44678cc23b5c16d8e81328107fe1d982e7098e07fa230c71731764b449e1401f909e007c6f6859e88531a9c214444f82d62a9a026d30d0099112e7d9804c80771aac01d40318d5600c203cc6ab00f1005635580148197032c026424384860132222c467009910de7c2804c885b11cc02640338066013207fc0ff00990ac6158804c87f31aac1fc40ef81de0132088c1110099109e324804c8313062402640a981520132159c6ab0565109623b804c883b62740264207840e01321ccc39900990ebe1d7804c8127024c02641b383660132209cd1100991046328804c84ef09dc02643ef8d560fba207c543009906de0db804c881312f402643f5895601321f3cca900990f96309804c87a7324c02643bd992201321dbc70500990ece7cd804c87432d2c026439f9efa01321c8c6bd00990e06592804c86f32c8c02643779fda01321bad7db00990db67c5804c86d740bc026435d9d1e01321adce4700990d56721804c86a3239c026434d94da01321a5c92100990ce6261804c866b28ec026433194720132195d817009905fe0bf804c85cb0b940264321a5960132170c2e1009905b60b6804c863f5a9c0264319a912013218bd81f0099016602c804c861365340264303a4c2013217dcd6300990bde3558f8885e361c402642efb1fa01320ffc1ff00990bb68eb804c85d760b402642e792920132171cce700990b7ebc4804c85ab5e3402642d192820132166c93d00990af68d5804c857320dc02642abab7e0132150c89300990a6ea67804c852f52ac0264295917a0132148d24900990a3e918804c85071fdc026427fab660132135d1310099093e46e804c8493396c026423187020132116d1f10099089e30c804c842b1aac17742058c2e01320eec79900990736369804c83831b3c02641b98d9601320d6c6c9009906ae363804c833b1b0c02641958d8201320c2c6bb0099060e350804c82ef1a7c02641758d3a01320b7c6790099055e33b804c82ab19cc02641518c4601320a2c621009904e6355832a825b0c7c02641278dae013208dc50300990466190804c822b140402641038dbe013207dc6dd009903d636c804c81bb1b8402640dbac4a0b7406d8fb315021c6406e83fd07a624443d29339250e28fc0d88a9081bb0b748f18a3f217623fc85080dd01b63ecc55292731525036e06d976500762a9402682dd1502057c06d90ad147e42ec47f90a1300e03760948a9681b7) (q (ReplayFast.packedGroup 6 0x16bc185830d18d906a60d482ed00b22d0c5788a6729da19bc13490bb0492241c5f390c5174906a62b68413040105f60ee8087003204ec0648107120e219c100812d03060a0c13b843509d258c42668002820f4bd45f08227020e3a541f1932915e1041e0be93c714cd0326064891122a206a404a88fd00060b540cd40c983ba46fc14a8b3d0192025c79d8b9e819304a42268bbd14c20f741154019820e00640d48295019106a64889151012a000c1eb82df0739041e5a1824514ce04b40a7805f07ae0f8cbc383210b61017e0a7823b00bd0326a529266816b02d41fe80c9275a05348b188a312120fc41eb961a819324444588095029a0f5cb7340b584f6060c9ca930f0006244445881570a5a02540a698ca8033006413d934d08be161a00cd4a5016a293c14a8019167a1cb496f819a816b0fcc096978700064c1c0649394810f07745e78287020e04ec05a8b37010e06aa05ac1dd179e041c09d81a912221e940d68ae5050e09ec2c380b514b619bca3e8ba8835b0a1c38c8cef166e42ec9438a5b00060fb416f41ab852a2f22083c287179e5abc0838b37012e2b9414a8bc9237e0a1c48887a52651041e1438b37020e0b5452d81ab12221e94be88ba883572f3c0d4c2951e09041e5e28b37179e000c0838bc70642296cabf8b98820f2cdc5e7871508fe2e62043c69108061804677918d14b62b9448883210f4a612203dc7612c365abc08893ad2f560f5c1f68003029a05ac6a58445161a273c0438ba880c70a5403194a902224eb40118287000605342de4063852a086c14581ef00c646fc14a8915122221c441c9803027604a42c682d680c707bc19b829504361cb42da8023050e244c6d8807c806f46fc5ed4023a37e086a00ccb3d120607ba00bc1a9260500460a1828b03de008c18f80190022000c00b95ef006e0b140a381bf093a01ec45793bf00f900de09d8663037e00dc16e4017863e04ec00b80030cc6106416e95ef037e07440728dc08047000c008828b050e051c164807c80330a2c001801106de57bc0118599050e000c008836f2bde008c0df81470b32018c33189e124f6228400c83828047106c3c996fd0d0e06fca2a8017020e06ac1398b3d0046278412c41ab802e051c17b85551b8a416c11c8759093a198c13682c70f6e21cc68c4107893a198c10781fb03be084c3ac826d0b6a11645bd9719215221cc46f88bf09c6469c16791448047166415f80230aaa0bda072c1470aaa01f203dc8710006198c16e81bf05ae1a9c0d64063893a1284083401180c61064af7807b0b2a14640b4831f002204ec06181bf18de0b7203dc0630006198c008813b08320112031c0110276000c331836f2bde07bc0df828b006e127416e86a72d460a1c8e280e5114224a410d403787fe365c0e8401188365df4326993101bd000e17f8011027600dc031897912fa2e2456e871900f62e0400196a5051a2e12001c037002204ec03d8b810cc22e24031803b08422b7438c8767120e22dc53d88ff21a62cbc19b8a9130a6645410197d707fa2e1c0a68599312e47240e4979d003a000c1ca407b970200dc01c8b8700c6004409d844b05da0774b178b2f08422e2c7538a9080c7004409d803700c62e147c180de80c700dc0658281170500de0318b92802301ec5978063172606ac01b8a53170600445c498bb048a24245c387a7063e262c1fd4037836a004656e81ab00c62e4c03d8b2f170600dc5c38b89063e585c008890915221e9cbdf83fba18e2e12140cb81192e2e220dac725035601ec0da870f17060fcc597939902160a045c3814f064f1984be642819706018c5c989b5170a11845c441b580c6211c5c941ab80c62e4c03d8b2f00722e1c1228a5303562a44be78935084223fc42392f510762e2a0d5c06308262e4a03dc06300f62e4c01d81dd231101ee03d806317262e1c01d803880f72a44031807b1726294c1f6967c80f756745c0406385fe06d409d807b00c6334c548937d12221e94a3e8b8280c706ac03193ad052a05340b5807b05fe334c5c387ab171901ee03183ed2c36018c0da80a102760bfc684814d170e01ec54841b580c6103417f806302be42b49a583fb2d5e036c34c8add19a604a438c990b170906ae17f806303560ff40da813b18b64d3456e87192c36118c1eb8b8d0e5a32c20dac06303560ff417f868b23c65d941fd8b830e2e646c47f90a1025245745c241ab9706101c17f4063965e06ac201813b05fe2e0c140834f02522e14397851317121554973805d00c606d2140cb83165e06ac201813b05fe2b7419b805d02522e1202ec7170e5e144c02e41ab85022e14193840b05fe2e0c203833d074e4a743918283044e111421a8b470aa64e640858cd303550c9e1408b8505fe102c4c58b8b064e2e1a205c2ff165e03c456e428185fe2e0cc68872f0efe24443d28b2f01e20a042058af503b24daa205cb830a6a0bfc4ea80ee85030bfc5c1872f0efe24443d28cd328f9059e0b3828129c90fee56e8ecd05fd0fe654082dd07be28fa1edc157098a196a103c74b040e1d320b6c16d0ad50f563ae86a7109d00663c2878b00310e0e0d6821a85470db4151435b94f2565a197c00f29c90ca65d281bf172a62d48f7431f8b1a0cbc01c4305855e107a15cc1bf05fe00d416e42af830604b41c7822c84df56c418292b083e7) (ReplayFast.packedGroup 6 0xbc01d80d2805f00bc00f8b30805f004400f866101a63a0401d8b32803f00443308031006a017c3b5890711fe21c48cc801f0d1a129427891d901b2041427286e90aea080c130401f80620044330876b00be04ec017801f002a2b7c19b8043003e00d4008803100be04ec0178adf0e32260c4bf86610ed62414440801503be2a4c0e88b9504da098c28a810d0f6219843b589090f4e24144408907102e635497c90c708fa28a4357932304820b62021c71911fe466448287532d4a2e5c28b88d72e1a126c5cf83d52c4250cc52a81e3173900d65cd8011006200d2017c011006200bc5cd80358cc22fba017c035005e00c400889d3120e22dc0218a5504d22e5448487a71022017c09d801f069e1984b528b9727720a6423098c3256500d601780310022274c48388b7008629544088a930aee07f419e83a706f900be00f80110062005433080a50d0a46dc1f9802f006a017c4e9813b120e23fc45b9199008601d454981d1038a126c0ef80310022274c48388b700862e744c1805f003e00542fe85ff173e5dd4a7b84dd09d206aa03ac3d52d4a07ea021c01109e206d482e403597de2e6a018c0110762025c00a86610062066c8db8bad0e2a00d44838764806b0ec40088097006200540cd91b7175a0f5c5ca84a50d1a15b43a9890f04ca466c183846b175500c600886610a2a51f447f919923b223fc8cc80310936429a018c01107ba29541eb83b1012e005400f83d515262e6c05d813b02524e645cb810b08c1007e00880d31736084c008401b8022034c5ec4017802e524200ac0df002a007c00d8015174a006c5ca801b006207640088b9b0cc251f418f898b006900c600d8b310036000c008876f063e00c41fe8b9b006a14642ca992b0846010c2c296b88063006c00180110ede0c7c5cd80350062053462f898b15bd00d648487a7218e2e5a018c0110ede23fc8698907116e219c330925f02f22b7c24d8c5f1e665a2ca4884bf0c6a1bb4358824b2a11006e00a80030036007e01d82150061006e3af803500220da4330947d120e22dc8d3824b10ce006c21a84ed093a12fc2fe915b00ea2f645e88b390e4631d400f8117056e027c017407580220da4330947d120e22dc8d3824b10ce006c21a84ed093a12fc17c88710bfa456c3468c9700ea359c00f8289167631d4527407584961a342da860d118e216c2e694b8806b127434680110cc21d4c5d58bb500762ccc01a80fd20ba1b9c38a909711be234c0e28bad04d22a542148a56806b2ccc00886610bfa01d448388b7006a469a03ad287196a1dac84b8bad1d2a066a01ac24b09da1274008866110ce006c25f847d003e16cc2da85b708865d4c42b401f893a1a343308753306a359c03b8726802b000c00886610ea61ddc3458215002a127427695ef1b9a007c5d586530596219c45b8d67006a12fc8d3893700ea0a24c27401f89da1274008868b0cc21c5c961915b06d2241c2fe8867116e359c00d84bf234e0a2421a82d317a231d452e4015972a00540088003258623fc850801f15264df4179401fa7462cc45a282f2802b00444ea8b96802300440a18015027216341438015028e00440a1828b300e245c3978ce500f9005600f8011042a00520d6c22507b1007e00f82f2823f06fc10d872d0a1601f2066c77311460f2200fc0110286007c143828b019a000c1b78663035a047c03e41ad87fa64bc1ec411f8022050c142868b061e0bf4c6792a12796305448a8553090615740ed85fd116e045c35b87030e4a10ecbe080e703b2343c0f740cd803e1634143404583de039c0ec92a4803f007c00881430132088c0f7401f8022050c16e840500fa252c00f8099029a13cc0f7401f8022050c31d8099000606c40f7401180220a2c2a9807d035a0a1c58981be802308a417981ad0516007c073807d050e00ec0f7814f26a6228445b801106021994baa85fd30ba06fa008c1ad00761ddc008875d014a1a141f991b706b20dfc02286a72eee1f0408f83711b4d007e114820f007607bc19b807d0e3e04a40d68287051606fc34684f1094a01f47d188a110e2138422b88a523a622dc3bb803b0022029428a81ef027603340a782dd04e2007c22e88f52e120f5c3168361060e1ad42fe85e52eea086a00fc6a70eba0ff400f4229837e051c03e81ad07ee0a1a107c07d069e06b4143803b03de0c0407c839d0cca09a4017845b037d06b63bb803b0b1a00420adc58d000504e61d6800280af13a48498ef30aaa065c0c981811c7a3be402b8f2e81a719842b680d3041e056a069c7890cc2084c0698b95174a241c38b84070a2a0f0c45b83fd173e08cc09c8a93080206b2109c66122f23a045da420f841e25c464b8bb4841f2e54c688ba483bf274c48388b70cc223fc8cc985d03a21ac427486b321a6241444081390ada2cc45ca84670fc61c5c05286850276077c21a946b09ba5dfc0fdc49b11ae2e5a0efd8d50f6107463478a92836b274c47f9199120e22dc43886610d1a03642528a7b1f4604142728cf5026e15d412589851312120cbfe4139807608542b681d102720fbc1f5806f198a63440a6837b09e601e40da41d1807607420dac13b007606d40e8cd09029a33141938bb4836b08541f59893042a0fbc1f5937d07f24e6a0d6ca8d04062cc20d5c66104524bd448389b70b9e24243d386b717fe)))) (q (q (ReplayFast.packedGroup 6 0x1b601c813b178a2ce4201814f1772082cc158ae7113a017e07782b680772eac01c828b027600ec036801b0902017a036c13b072e017e9cd8bc4807704ec01d8bc50a2a4dfc59c403b803624c42798511029a2f1438b8a5d2fb215ca01ccbd9006b001401a8535007500d6036805f006a001401c80730276006c17e8287061e07bc1768413064a06fc0d782dc80e700d400281772efe051a036c06d000a00d41808319027600d40028039050e01f40f78ceb0196039a036c005057a166c01d405f851600d600280cb000a0bb403981dd0076093c09d827f07fa01d401a806d00be2cc203ac005082501b604b8088806b001401c803500d901ce002831880e32e545d48ae114ae082454a406d800a00e459b405f96663b4459d40538cda2c349a1404b8e8600ba024c28b08aa051a017c02f000a1d14118804b0822037486e924b0092014c052965d09950126057814b000a00bc3a2804b0822037486e807104ba48ec1b680490e7a0e6400180df194e01b402f407186ce5ce2036c19f0ada08c41d38173050a0a9c7b1893b13c60e340d281cb00ce506409781131c1a12dc7d640679e3e3bb4a208e3080bf00149258231015e068c1d3895680a7037c0d0805306ce0f42029c009074e0762025c14b0c0500be0a5860300920014057874506da061c0c5818d0732014c0178002807700ec13f40498296573a021c20505f60a6c24382ee8077001401c841b0b3e0af201ac2871a622b92016c005084a00a4071802c805303a4014401381d6004a016c005084a0af40c9960518c6006c0cc8181032e51a410b829314ce295452c98a114b500a6002801f001643acb02872b005a0734ba28028805b0c44014c19932bd004e005813d03d5002e06f803b099a00a400282bd003e002c06f803b259e00045d580350222004cb4f81570276006c3b0961313ee390401684c909b2010c19d81a307160fa41e284450eea196c024812b004a576c22880712cba31dc4b24049805a04dc03396f9043e25940248a5103e23ea2021c0052d3e3904016801f2c26006c0c691e7273e03fc3ba96f9090207cc7f9403b80162eac0028029057a007c06f8035068a004cb4f81570276006c01d81e100864cec19d818b0681010eb4f80051756007c00d839307160924631909b09020e14a6c403bad3e04ec3b080050126046c08a848121da5364019818d078a0cea01acc091816306cc6881ec8027001406f8157075e4fec3b083450222030c0608c2d00420954032946b26821142005c00501be04440028029003e0af400980df02ae04ec00d816701860d1407f800b01ae0f3c02091e9029a479c01883f902c646c4100840525b1002e014801f000a004c0b380df01865a7c09d8393006a0e2c124804f088a002a009c02907d2004a014c00506321682009c005057a04ec00f83b107ae004c84b80290076012c06f818d033e06842598eff1d76380c09980f300e6572c3de87b90fa61f6ca0b81590aaa4e6c5e1403b87ae1da447f91990b5204ec3b0800501be063401d8f2f1e4a04241bc83c51c9100ee00281570342067c0c6813b0ec2069c01d83af098a392475283c5067100ee25985a9198238d44f485550a4a2e5c8ec8bb6805304ec3b08f7501be06347958e511d8600a4779836500f644ba009c14702860a1c0728517031a06b43b9888f1af5002e63183fd000a0af400f801b0402002c1eb801326f2244401d828715ca5a5452d403ba2e602541e4400b87c2330475c8353089200c456f800b15c500d600f969f0716320c631800500361d841e383cb273e586c222806701be062cb7c821f00660a9414984d716ba0e8a019c3db06f206143a7403192b60a1a00fc01f02760014018827f0b4e43740e9959702820b0c19d40318062007c00294d721ba06540a0966502d900c600f8761138d00be8398e3d096e423a00fd6af0036087400296b329ae437408e86470c9e0b94036401b800a00cc1a281b1076a4ad200acc810505004628a8c0c800b00542c68005003e0044b5780788023001401d8215002a1634017801f000a00ec00d8011179e296c57282b3217623fc85094231e0900be00d8005007600542c683e9003e586c10a82b2803f001401d8015036208540564005802a16340028215000a006c008801f005e24443d28c58805f006cc678bce803f001400d8bcf0d16007c008866107fa100c63c813b005e601c189402f922a244446187a529062b94a1a94970252088411a85fd176e17ac5e44005805e007c018801b17522e6401a813b00220b1438b898f132600540028a5b07aa126c5e287173022241c45b88710d1a11ac82e9899019e092c2ad855d01564ab201ac01b00225a945e28c97176d001600883dd302223fc869801b173204ecb7e8bc5000a036400b8ae48063006c017801117521c5c4c78993006204ec5e28b99051a0c4a018c01f003600bc54c801117521c5c33097c315ca2f14018855331322e62018c01b17522f1401884f1173100c600898bb120e22dc00d8a990d1e1984bab86b0805f163400a401f802a5a4400dc02f003e2ce401882f3006a004400a81b100361a2c33080432736625466283d707fa05342184043834a425c5708a5707be5a54a658a950e5a0ab201ac011003600c4279814d198900c6008801b005e2ee4c688baa803700ec00d402f8022) (q (ReplayFast.packedGroup 6 0x1d2c1c3895d01bd013e00287010e4a1544027864504d6493a027c0df1a76162c1da813480670094002811b022a04848768348804b02cc0028d5f004a04ec0328069028a0b0c9cf874f07160cea012c0352d3e357c059813b000a08c44208025027e562451b874f0b1a00cc1138185266a002c19183e1067601441c7948701f100966af800504622104059802d2bd238f4063802b2d3e04ec095939f04220a44012833b07ae11941c9838b00021d3c641804f0bfa054499a823f066244ac16d85570b8102261188155044e1c8c00a83870e910216381833480f33e1c0578a4280b7597407a404d806a04ec002830508d100e63af87010a32278a003c005000e0fa42c680fe800f163401a8005034a00b42d18007286a013427e8039045e1c2419881410125013602d8007806a06942d183a7000a0d3c016841f058a001c38482311ade024c093948d1aa233f402681db1e59001e01a81a50b4600b401a8005034a107c16283a70e4a06e415497550126073403c8199069e0e8c0038d991e5a135a03cd755028a073404983a7067a443c1d2815d018a064c1d18007244a135a02dc035034a168c19e80050e4a419c6cf803900b60fcc2268cc310d60bea02dc035000a06942d18d9f00720e9c392805b0116335c1ad820680b7367c0d2802d00b6083419d8d4b25060dca02dc3a7000a62c40c78199029100e65159435074e055c39281a503060b541a3825f0646260428d81f913720cea00cc0350031005e01a803907be00b4002805b000642ec47f90a121a64e8c03c80831d66005c5a14083806a2e9203dd423173d01b601a802d000600145d29861086a0a0c5f098651769016e0028039217623fc850805b00da01e667791bf052a2cf2036c03500720d3c142805b000a06a4c3e405b800a044201cc719005a00e4002805b00be04440014039869e01b400282eb007206c403c807b046101e61a781b104e20d34096818302fa0e02036c035000a0d3c0d2806d045a00e40d882ae80db00d40d2802d27f60bd403c875f0b461c245808cbf00d901e60028183077a09f2036c035034a1d7c2d18f96807300141a7802d00061c64036812d02de060c1c9803900f2040c19580e1301501e6002812d00f206942048393007205bc0c1807b059a2d3c12b827704b61ccca1287110b02037a03dc75f02f901e6002812d0306069413893fb01ee08b41c481a1000a05bc096818304e20aec891827701625412036c01b00bf00d452a82d314cd016e01a8a4f19de299a01fc1a7248500ee01a8aa48073060c01f402d806a00e4002806d005a5abc59c803b17b2016c52e829517a6463402f891080b700d401c800500da00b4b578b3900762f64145805b0d2e2e6a01dc03500da2f145ec828b0072001403c8b39052a2f4c01d8a5d0cde09a424c8b9a807700d401d800517b201e459c840302760ff40368bc5051600e45cd807b22f6000a03dc03505d608bc0bf82df036e090c8e8859d247e3f9201dc035000a2f6403c8b39080604ec1fe8039030600ec09681c326c100ee03c8b3914ba09a415b814d051601ec01d83be80f700d40368bc500f22ce4002803917b20a545e985b50d2205341458a5d0cde09a437c9451094a2e6a03cc03507fa01b45e2828b0072001400d96af269a120409d8ae710c605340889077000501b601a8bd900f204ec036840310c605ac59c406d806a0a2c0368ae70e322f6401c8bab010601ec050858d19a60214b10918f17a5020e01a8bd900720014396829517a501ee01a806d15ce2ce419b839705161c6496b8bd880f301b45738039000a5abc59c83370b1a000c1cb828b052a2eac0948bd30ede5d6c5dc406d806a1d7c5ec828b00720014bb48b3900da05842c68cf3000619b451582b1074e0a545d5851f14ba0adc1378bd3173609a418d808e80db00d45d580392ed22ce45ec813b08061d7c1458005030628ac15882950a3e0adc5e98083231a0b44488807b000500e601a806d15ce2a6c5ec828b0072001422782b100f22ce2036c03515362f64036813b01122ee404889110f4a20e4202828b00724dec59c80a121762972044c039131600d45ec8a9b00da04ec202828b00722b9c0448b3904da16349018002811300d4573803917b22a6c036813b05160284b4a8a5c80db022403680390ebe47841a28d1d0af616345d5934101090226b12806d806a0a2c5ec8a9b167201e401a8a9b167209b45ec806d17a616d434c828b00722e6c0448ae71a5e20f46b3815a81130014158803880db00d4002803915362f64145806d1f262ce413680890b1a000c5cd866d27f20ac40ec4089806a01b459c8a9b17b20a2c03cd54d14b901b60028175051600e40368a5d00f22f442d98715006a0a2c3378a9b04ce00e40b08bd90d321d4c044890711fe2344850849b0ef6457c3978bb881134ce41454079ac4a01e203dc7a50edd01e639183e480ef06342bf8181008101d61138723052226c4039c04b0e9101b609283e680bf0a2c00287a517f22b9c19092f517a100e601c8005025200b201cc005005a00e40368b390036297201cc039006a0ec47c9800505162ee454d872f0d32453c48888391a5e2b9c02f87a5107209b4145800507721bac0778adb14b901b61428b3900da5894240406d978a2ee4145822b007100ee8e98122805b00ec036802d0015) (ReplayFast.packedGroup 6 0x6942b6802d001e3c0471b94fd288224ecb1c8f72801f00140b98043007a163400193a1120e219c336875f000215f41668009034206640b78285001a165c01684e912022ffcb9a8291026e5e04007806f04d60ddc068966325363e3c11e81cb1042073c33e400f800a0a7c150400d8002023c01e8519067e0014000808f005a010c01e858d001a0024007829100064e8448388670276005400b8074802b000c0168043274224243d388ff2142241c43888670cda01b497e937d1525003600181d9001a006c00a407595be32dc570400d961a4a1c48487a711fe428448388710276076400d805f001a0f7c97e8ade809b04ec01588ff21424df45408a9d152a1f1451f4011a12e4de448887a50ed21d9404b862b166e0044599403d807a04a402640438086013403a8088811b01dc0668286811304a40a34075808614d401e4073813207ba026c089000101260028723044e01cc1484043800a01f42c680030086039c03b8001037e103c10d872d13160122021c043050a0d3c0b98005008600b42c6834500fa000c03a83251c1206fa021c005069e01dc180816f009a00040df85970d2e051c8ae891510e2010c04681b100fa07640f780ad0c710236002802d01160b5a021c00502de00b40c182e700860b5a026c00502de0d3c3af8077014207640f7833704a60b741d981ff07a60b341738b4f095a01340468000811705d40214023804602940028077044e013c97a808191fe46640258fa30105008e0028205044e1cfc0118081023e0cf43a08005040a089c0458bdb1f222eb2045c5fd0b9607f41be4081850e2f1c5e4870d25e9008e0028205044e17f404580810036024c1ab832501ce086c01181ef0e3a1cb4488833711da01f2049c005003605f404991bf12221e9404a92f5012e2cea049cbdb15d62cf46fd8a9e810302045bf8b0d0eca23fc85091bf17b62bac4ba8a60811700140438287178e2b9454c866712da2cdc00d897514b50206192830101ce2de401140798b1a0292020c04b00ee19b4a3e8905110201e494b804e802b001411882270e4601640aa80150e9207dc1b1956b042d00f6045800080732c2455c896d16b500ce3c093790b7d00ae58683cc804b0c54052400d8106012c027805b1c12015a000c00d025200b401280331de60034000815f2d5e05c4206803c800300b401280331de600340028041005602040008039028a57a2015c00502360454876874f023a0c0a000c005006600b4012804105223bcc049800d010200e41029445301603840168001054a38f40158ef3000a0354bc08f9503aa0e4c8968c83034603e4142835480730c5c01c4081805a00940198ef3000a003411881c1033a24e499a81310e9d0106016802500663bcc00681a5000a08c41628041025a04640548ea5010238f43e384b3016502062698080815300cc01680251de600141188041266a04b40e0800d036602a426280b3805a3bcc002809301f20354be94035806a041a058c035065102be01a8446815b00d41e040ab806a1132052c035179d028e01a824c813f00d427e4091806a2912047c0350b49022e01a859c811300d42d14085806a2d0a03cc035178501de01a814280d300d4583405b806a2bc202bc03514cd014601a8c20809f00d45f0404b806a2ed2023c035180d0106002802d004a00cc779800d00820544023811d0661011e016802500663bcc0028041028a57a40a8800d301602dc71e800503060aac77981a50126105c1fa80f9073a087c8338293065a3fca020c005030600cc006831705e200e6521968f01bd00ce0068005006616340b0803930d204a402582a302820c0a019c00d006600e609490dc8067003409480050066050418180df0c0615ac0ab80a500b610b2019c0b3000a0504181836d00710096006800503ce07a40cb830300f200cc1b6968f004a04a401cc0df0ad6055c24784dc804b0094019802d03020664002800d03ce07a4181841107a201e41b6968f03264e6409480df0966423c0048057077500ce0128005001a079c0f4830300f206040cc8039010a1d3c1e780330a0e037c24390d7066500ce002803280730034249923f0252535a019c11521d900960dd800d806a009409d8005046200b400681570b1a0edc0198ef30072037420880f50a1e060c020833b083e0cbc0054041800a104406e8ef3028208c4080818d2b2e0d6ca3690490ace0b841ce841500a100e60a0813b028a0c0c39c8819108a026c2b580a303ae0834c518351072205ea019c035000a055cb028199032606046c48197027a0e7c08183750306539427e841f273209d2006c025000a00340c08d89027a0d2c06f80390b15003606f802d004a3bcc0a0813b000a08c401c8169001a48cc019833b041a14dc05e40339de606341ad81d9209100360168ef3000a08c40a08039001a2064151818d2b2e013c8244025806a04ec0028231004a00cc249948d001e57a4420810f0a82151c53c81a3008261a406f83b5011203b42c281d92ee610cc03b8165083e09e402340418066124caf48025001e523400282310a8e0bec2a0800d14f221042b4813b02ae046c198818906060a3c0e3806907360104128835d073a0c2499d4069806a0e4c20f801b001201461a18448809f037c1da851914560762019c033004a01443808551090e141c076804e80a3))) (q (ReplayFast.packedGroup 6 0x1c4c1a289b1131652a42c68003003600ac02f805320d2241c47f86ef1ac242849be8ab115061f145554007801a002c4c5800701bd00460018009005a06fc27582b8800f002c00382f2801b003409d800f8252002a006c00d0022003c0ec8b36801f0014008800f00122ccc9b588ff214246fc9be8b3d052a2a32008c00f001a0024201809701e2332447f93a1308d003e006800f03b20a1a007c00d050e0014016800903de0f646518871001e039c0df83370d2e31cc12982c112220b74180883905ce011401f8002801f07bc2c681bf000600b40048cc91152432a006c0050ada00240d2800d0032529404f801115190036039800880170014004800b0006005c00691b122a24c1c94290af237e1c4c38a8baf05c62eb2006c005001a005c0058003001200045d48bb7010e2a64961872f2909002e0068009002a003c005800d000a002400080870032032409d400f80160034004800f1ad602b438b8025299a63c459a400f801a0024007800d001200b40098ba900c22eda009c0090ee64c3c8d888a31222476447e8b94801f0d7c3c0891122e60f24143400b800a055c000800d0046003c0c196af001600a400980fa801f0034000801f00465d5400d800f002e0034004801d173263445cb401d8e2e00340048697003a2edc52d803105d10076c6891790cde296200bc00d001200561d48146801f003400d807100f900360ad8005002e00540078009001a04ec14e801d03b203bc0cd401da74223fc8508cc92a822d6a006c017002a003c000801d0012008400680ab067a066c1be93a1222223fca1a90a107fa55048cb8c02804300140008017002a19b4007801d0ebe07649d088ff2142008420b8347004e08b416680b9095a0c72013c0050002003c00a866d002e07649d088ff2142008414a801d0012009c02c844529ae381a013c8ff21422c3401389c518522c24539853316b5009ec068c048043002401c8d6b2a81005e00a866d0966003c000801d001205ac22794a9068a4ad400b8b0d0042464c06d83d70d32642c5d34021809a002200bc75f0065005603e800f8b1a000c0078015001200b480d81be802b0024030802c801f00140078001003a005414180af091e050404d4015802a2eea007c58d0006003c0168009002e1cbc94b887f110e465200bc58d0006003c00ac43d005a051c58c8b96801f00140168009002a005c141858d0006003c010808f23260c945dd901b00ba2d4c19b8afe8043001401680150002005c1418021001e1d7c0e49205005e07648218555177500860028015002e0a0c2c68003001e15ec90281d9004210f481b4021800a147c000801d001209bc19282fb26d623fc8508036802f1634000801d0042005cac840218002007400a8021004e4dc40574027aee65274ba24021800a574417d8001003a00d43af842b0e224d04032806b2dbe114c0108027011e496411b82cd014e06f40c840358ebe0724320858d08a600ce00b9340802b00140078009005a05ac0ec80330b1a000cae882fb002a406c0584033831a15fc0028283005a003c0b581d90b1a40dc001843d030e062ca6c8e270aa612dc25c8bff064900be39a8710801f1d7c5158005000200bc3878511005a00342c680030e4a00743af800901560df412381fd222208640fa8249286a081c1fe855300aa003c0a9901b0139003e05f800f183900be002815129ae384a00bc005044e0a0c28f9707256100560a384711779003e38b918a801b00140008283003a1d7c51584450a3e1634b834009800a0034001800900ee012c041858d014a10fc01a400d800a01dc016804b2586241c4338083163261bc21a800e801300b40048003002a241c0068082802b002400180772586012a006c00500ee19b400a400980f20024b1280092d5e036c00d805704ce01dc337805b07be42ec48399250105002600480a5001a01dc00b801b00ae020499c4017800a0024052813b00ee00640428035007624d447f40098276020c004805b001a005c0038002802f001403b802d0cda4a1c483801590ce61840258435087a003e141804e801b01dc38b804a8013020c016813b00ee1c6400b803b0756056a000c009000200f4006859700fd002601e815b000a000401e800d0b2e002400781730092105c0b781d9008600b42598015000a022a00ad3a111fe42841fe80330081003e004840d0019002601e800d02c200241eb919303b100260028001007a00342cb8161008600b4004992f2d5e036cc88858d00064e8447f802f001e0a5c32396ac801f42840078015014500be0028001007a00342cb805906d6535c10b401584ce19b43a980912fe2014403487c5008d003e8df91ef177900260028009000200f400685970ebe010c0168173050a15f42c68199033e0684001866d001e089c0a88205028a5114a4e8e3b002a13a4c058185266a0e84c4d963712022ffc06282b500de44340f2895f0cfa04dc67d8820802b001401e8227293a000c0068161034a15b40168f631276019ca0c80151e02510471b4015800a0514000803d001a165c39c92410ad5003e0028173008600f42c680032742241c433866d001206840cf8285000200342cb8161034a15b4016800f0aa600bcc4d844117fe037449d82a700b25dcc03384b71c3e10bc03a400f801205cc0d0819f03320a1401e800d02c2) (q (ReplayFast.packedGroup 3 0xc011800b000e1d840028a792ea9001600280090006004400080871532003c003801b14b6003457290bb11fe42849bc4011801e00340058007003600249878911116223f404a814d14ae0f7c2798ae0801f0034001808c801b002c17980050012001c005801b001a0c041fe8d4901ce101403182dc801b0014000800b000e0ff46a480090006006c007813b080a003405a83f927362a52006c005010e3172001c00700160024016898b0b1a05ac001800d07fa1ca409d81ad080a425c943890711fe242443890a10f4e46fc97e807b1525003600580070b1a52a4094813b002200b40048007001604a409d85190dfe) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40405 : (runProg 6 (evenMask 217) (s40405,get4 s40405 0) p40405).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5960 := (m.poolC false [5, 9] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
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
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [48] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h47 h64 h75 h78 h91 h96 h103 h106 h110 h112 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u11 := (R u75 Z493 75)
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u67 := (R u75 (R u68 (R u65 Z116 65) 68) 75)
  have good : Claims4 f s40405 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3498,(R Z7666 u64 64),(R u1 Z8 1)⟩,⟨Z879,(R (R Z4924 u32 32) u96 96),Z879,Z879⟩,⟨Z1568,Z5707,Z1568,Z1568⟩,⟨Z2669,Z6787,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z207 65),Z3710,Z7825,(R u65 Z207 65)⟩,⟨(R u117 Z1069 117),(R (R Z5195 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1837 4),Z6042,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2787 117),(R Z6991 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z3874,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1179,(R Z5368 u103 103),Z1179,Z1179⟩,⟨Z2068,(R Z6346 u64 64),Z2068,Z2068⟩,⟨(R u121 Z2933 121),(R Z7306 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1340,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1340,Z1340⟩,⟨(R u110 Z2326 110),Z6546,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7500 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,(R Z7702 u47 47),(R u65 Z30 65)⟩,⟨Z917,(R Z4991 u103 103),Z917,Z917⟩,⟨Z1659,(R Z5742 u103 103),Z1659,Z1659⟩,⟨(R u124 Z2709 124),Z6839,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u78 Z268 78),Z3738,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1105,(R (R Z5243 u32 32) u96 96),Z1105,Z1105⟩,⟨(R u53 Z1879 53),Z6106,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2836 117),(R Z7030 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u91 (R u75 Z529 75) 91),(R (R Z4070 u32 32) u96 96),(R u91 (R u75 Z529 75) 91),(R u91 (R u75 Z529 75) 91)⟩,⟨Z1215,(R Z5398 u112 112),Z1215,Z1215⟩,⟨(R u121 Z2128 121),(R Z6398 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7380 u47 47),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R Z4449 u32 32) u96 96),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R (R Z5604 u32 32) u96 96) u103 103),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R Z2450 u112 112),Z6594,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3319,(R Z7536 u47 47),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3596,(R Z7758 u64 64),(R u4 Z144 4)⟩,⟨(R u4 Z980 4),(R (R Z5075 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1735,(R Z5839 u112 112),Z1735,Z1735⟩,⟨(R u117 Z2738 117),(R Z6898 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z332 u67 67) u103 103),Z3787,(R (R Z332 u67 67) u103 103),(R (R Z332 u67 67) u103 103)⟩,⟨Z1127,Z5281,Z1127,Z1127⟩,⟨(R Z1949 u46 46),Z6162,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2894,Z7083,Z2894,Z2894⟩⟩,⟨⟨(R u75 (R u68 Z581 68) 75),Z4186,(R u75 (R u68 Z581 68) 75),(R u75 (R u68 Z581 68) 75)⟩,⟨(R u121 Z1270 121),(R (R Z5519 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u75 Z2219 75),Z6453,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u124 Z3096 124),Z7423,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z741,(R Z4550 u103 103),Z741,Z741⟩,⟨Z1473,(R (R Z5623 u32 32) u96 96),Z1473,Z1473⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6653,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3378,Z7586,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3651,(R Z7788 u47 47),(R u68 Z168 68)⟩,⟨(R u68 Z1016 68),(R (R Z5122 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1799,Z5982,Z1799,Z1799⟩,⟨(R u53 Z2755 53),Z6957,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3827,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1157,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1157,Z1157⟩,⟨(R Z1998 u47 47),Z6286,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2910,(R Z7134 u47 47),Z2910,Z2910⟩⟩,⟨⟨(R u78 Z629 78),Z4295,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1314,(R Z5549 u106 106),Z1314,Z1314⟩,⟨(R Z2266 u60 60),Z6498,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7465 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z781 u14 14) u32 32),(R Z4658 u112 112),(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5642 u32 32) u96 96),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2611,(R (R Z6706 u47 47) u64 64),Z2611,Z2611⟩,⟨Z3446,(R (R Z7631 u47 47) u64 64),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,Z7673,(R u1 Z12 1)⟩,⟨Z888,(R (R Z4966 u32 32) u96 96),Z888,Z888⟩,⟨(R (R Z1578 u27 27) u32 32),(R (R Z5718 u103 103) u112 112),(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨Z2678,Z6800,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z214 65),Z3718,(R Z7834 u47 47),(R u65 Z214 65)⟩,⟨Z1079,Z5203,Z1079,Z1079⟩,⟨(R u68 Z1853 68),Z6061,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2807 53),(R Z7000 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3878,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1186,(R Z5373 u106 106),Z1186,Z1186⟩,⟨(R Z2079 u103 103),Z6358,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2941 121),Z7335,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z686 78),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u91 Z1372 91),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2336,(R Z6558 u47 47),Z2336,Z2336⟩,⟨Z3247,(R Z7509 u47 47),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3568,(R Z7722 u64 64),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z941 u27 27),(R Z5010 u103 103),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u65 Z1692 65),(R Z5755 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2722 53),(R Z6847 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z281,Z3758,Z281,Z281⟩,⟨Z1114,(R Z5251 u112 112),Z1114,Z1114⟩,⟨(R u117 Z1905 117),Z6122,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2857 u103 103),Z7056,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u91 (R u75 Z538 75) 91),Z4106,(R u91 (R u75 Z538 75) 91),(R u91 (R u75 Z538 75) 91)⟩,⟨(R Z1229 u96 96),Z5404,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2152,Z6409,Z2152,Z2152⟩,⟨(R u121 Z2979 121),(R Z7387 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z708,(R (R Z4461 u32 32) u96 96),Z708,Z708⟩,⟨(R u124 (R u91 Z1429 91) 124),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨Z2472,Z6610,Z2472,Z2472⟩,⟨Z3339,(R Z7549 u47 47),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3606,(R (R Z7767 u47 47) u64 64),(R u4 Z149 4)⟩,⟨(R u4 Z987 4),Z5080,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1744,(R Z5852 u112 112),Z1744,Z1744⟩,⟨(R u117 Z2742 117),(R Z6929 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3794,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1131,(R Z5293 u112 112),Z1131,Z1131⟩,⟨(R u110 Z1955 110),Z6238,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2898,(R Z7104 u47 47),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z590 68),Z4250,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5528,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2226,Z6469,Z2226,Z2226⟩,⟨(R u124 (R Z3100 u123 123) 124),Z7429,(R u124 (R Z3100 u123 123) 124),(R u124 (R Z3100 u123 123) 124)⟩⟩,⟨⟨Z745,(R Z4566 u106 106),Z745,Z745⟩,⟨Z1479,(R (R Z5627 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2581,(R Z6664 u47 47),Z2581,Z2581⟩,⟨Z3385,(R Z7594 u47 47),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3677,(R Z7796 u64 64),(R u68 Z172 68)⟩,⟨(R u53 Z1032 53),(R Z5131 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1815 u67 67),Z5994,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u53 Z2759 53),Z6965,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3831,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1162,(R (R Z5346 u32 32) u96 96),Z1162,Z1162⟩,⟨Z2030,Z6302,Z2030,Z2030⟩,⟨(R u57 Z2917 57),(R Z7142 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4370 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1322,(R Z5559 u112 112),Z1322,Z1322⟩,⟨(R u124 Z2278 124),Z6510,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7471 u47 47),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z786 78),(R Z4670 u112 112),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u78 Z1532 78),(R (R Z5648 u32 32) u96 96),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2634,Z6716,Z2634,Z2634⟩,⟨Z3470,Z7641,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3531,(R Z7679 u47 47),(R u1 Z16 1)⟩,⟨Z899,(R (R Z4982 u32 32) u96 96),Z899,Z899⟩,⟨Z1593,(R Z5730 u103 103),Z1593,Z1593⟩,⟨(R Z2692 u60 60),(R Z6815 u47 47),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z228,Z3726,(R Z7842 u64 64),Z228⟩,⟨Z1090,(R (R Z5235 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u68 Z1860 68),Z6077,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2817 53),(R Z7008 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3882,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1203 u32 32),(R Z5381 u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2083,Z6366,Z2083,Z2083⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7350 u47 47),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4438 u32 32) u96 96),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u91 (R u75 Z1381 75) 91),(R (R Z5596 u32 32) u96 96),(R u91 (R u75 Z1381 75) 91),(R u91 (R u75 Z1381 75) 91)⟩,⟨(R u110 (R u78 Z2394 78) 110),(R Z6566 u64 64),(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,⟨(R Z3260 u123 123),Z7516,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3585,(R Z7738 u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z954 91),Z5032,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u65 Z1703 65),(R Z5800 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2727 53),(R Z6862 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z303,Z3762,Z303,Z303⟩,⟨Z1118,(R Z5262 u103 103),Z1118,Z1118⟩,⟨(R Z1919 u103 103),Z6134,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R Z2880 u64 64),Z7070,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4127,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1233 u96 96),(R (R (R Z5510 u32 32) u96 96) u103 103),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2161 u46 46),Z6425,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3013 57),(R Z7397 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z731 u11 11) u47 47),(R (R Z4466 u32 32) u96 96),(R (R Z731 u11 11) u47 47),(R (R Z731 u11 11) u47 47)⟩,⟨Z1447,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1447,Z1447⟩,⟨Z2507,(R Z6628 u64 64),Z2507,Z2507⟩,⟨Z3353,Z7567,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3633,(R Z7775 u64 64),(R u4 Z155 4)⟩,⟨(R u68 Z1002 68),(R Z5104 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1762 u106 106),Z5914,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2747 117),Z6939,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3800,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1137,Z5301,Z1137,Z1137⟩,⟨(R u110 Z1964 110),Z6253,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨Z2902,Z7112,Z2902,Z2902⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4263 u32 32) u96 96),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1299,(R (R Z5535 u103 103) u112 112),Z1299,Z1299⟩,⟨(R Z2236 u123 123),(R Z6484 u47 47),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3105,Z7438,Z3105,Z3105⟩⟩,⟨⟨(R u75 Z750 75),Z4618,(R u75 Z750 75),(R u75 Z750 75)⟩,⟨Z1497,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1497,Z1497⟩,⟨Z2599,(R Z6672 u64 64),Z2599,Z2599⟩,⟨Z3413,(R Z7609 u47 47),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3684,(R Z7811 u64 64),(R u1 Z176 1)⟩,⟨(R u117 Z1053 117),(R Z5147 u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1822 4),Z6010,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2763 53),Z6973,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z387,Z3839,Z387,Z387⟩,⟨Z1167,(R (R Z5351 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2038,Z6314,Z2038,Z2038⟩,⟨(R u57 Z2921 57),(R Z7160 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z639,Z4406,Z639,Z639⟩,⟨Z1329,(R Z5568 u112 112),Z1329,Z1329⟩,⟨(R (R Z2316 u46 46) u47 47),Z6526,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u110 Z3200 110),Z7477,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨Z833,Z4703,Z833,Z833⟩,⟨(R u78 Z1536 78),Z5681,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2649,(R Z6730 u64 64),Z2649,Z2649⟩,⟨Z3477,Z7647,Z3477,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3543,Z7691,(R u65 Z22 65)⟩,⟨Z913,(R (R Z4986 u32 32) u96 96),Z913,Z913⟩,⟨(R u91 Z1597 91),(R (R Z5736 u103 103) u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u124 Z2703 124),(R Z6828 u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R Z253 u14 14),Z3732,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1100,(R (R Z5239 u32 32) u96 96),Z1100,Z1100⟩,⟨Z1865,(R Z6092 u47 47),Z1865,Z1865⟩,⟨(R u53 Z2821 53),(R Z7021 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z478 78),Z3886,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1208 u32 32),(R Z5390 u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2121 121),Z6378,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2953 57),(R Z7367 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R (R Z5600 u32 32) u96 96) u103 103),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2443,Z6578,Z2443,Z2443⟩,⟨(R u124 Z3295 124),(R Z7528 u47 47),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3591,(R Z7747 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z970,Z5045,Z970,Z970⟩,⟨Z1724,(R Z5822 u112 112),Z1724,Z1724⟩,⟨(R u53 Z2732 53),(R Z6875 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z321,Z3780,Z321,Z321⟩,⟨Z1123,(R Z5268 u106 106),Z1123,Z1123⟩,⟨Z1943,Z6146,Z1943,Z1943⟩,⟨Z2890,Z7077,Z2890,Z2890⟩⟩,⟨⟨(R u4 Z566 4),(R Z4163 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u57 Z1244 57),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2210 u47 47),Z6442,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 Z3092 124),(R Z7408 u47 47),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u75 Z736 75),Z4510,(R u75 Z736 75),(R u75 Z736 75)⟩,⟨Z1469,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1469,Z1469⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6644 u47 47),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3372,(R Z7575 u47 47),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3641,Z7782,(R u68 Z164 68)⟩,⟨(R u68 Z1010 68),(R (R Z5118 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1782,Z5966,Z1782,Z1782⟩,⟨(R u117 Z2751 117),(R Z6945 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3808,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1152,(R (R Z5327 u32 32) u96 96),Z1152,Z1152⟩,⟨(R u110 Z1968 110),Z6270,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z2906,Z7123,Z2906,Z2906⟩⟩,⟨⟨(R Z624 u14 14),Z4278,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1308,(R Z5541 u103 103),Z1308,Z1308⟩,⟨Z2249,(R Z6491 u64 64),Z2249,Z2249⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7452 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z765,Z4646,Z765,Z765⟩,⟨Z1505,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1505,Z1505⟩,⟨Z2607,(R Z6686 u64 64),Z2607,Z2607⟩,⟨Z3420,(R Z7620 u47 47),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3690,(R Z7820 u47 47),(R u1 Z186 1)⟩,⟨(R u117 Z1062 117),(R Z5165 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1831 4),(R Z6026 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2783 117),Z6980,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z3861,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1175,Z5359,Z1175,Z1175⟩,⟨Z2052,Z6330,Z2052,Z2052⟩,⟨(R u57 Z2928 57),(R (R Z7171 u47 47) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z645,(R (R Z4421 u32 32) u96 96),Z645,Z645⟩,⟨Z1336,Z5575,Z1336,Z1336⟩,⟨(R Z2321 u47 47),Z6537,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3229,(R Z7486 u47 47),Z3229,Z3229⟩⟩,⟨⟨(R u65 Z849 65),Z4730,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u78 Z1546 78),(R Z5688 u112 112),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2663 u123 123),(R Z6747 u64 64),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3491,Z7654,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3500,Z7667,(R u1 Z9 1)⟩,⟨Z882,Z4931,Z882,Z882⟩,⟨Z1569,(R (R Z5708 u103 103) u106 106),Z1569,Z1569⟩,⟨Z2670,(R Z6790 u47 47),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z208 65),Z3712,(R Z7826 u64 64),(R u65 Z208 65)⟩,⟨Z1070,(R Z5197 u103 103),Z1070,Z1070⟩,⟨(R u4 Z1838 4),Z6046,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2788 117),Z6992,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z3875,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1180,(R Z5369 u103 103),Z1180,Z1180⟩,⟨Z2072,(R Z6348 u64 64),Z2072,Z2072⟩,⟨(R u121 Z2934 121),(R Z7329 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z683 78),(R (R (R Z4427 u32 32) u96 96) u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u91 Z1368 91),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u110 Z2328 110),Z6549,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R Z3237 u47 47),Z7501,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3551,(R Z7715 u47 47),(R u65 Z31 65)⟩,⟨Z930,(R Z4995 u112 112),Z930,Z930⟩,⟨(R u1 Z1663 1),(R Z5745 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u124 Z2710 124),Z6842,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u78 Z269 78),Z3739,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1107,(R (R Z5245 u32 32) u96 96),Z1107,Z1107⟩,⟨(R u53 Z1881 53),Z6110,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2843 117),(R Z7034 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u91 (R u75 Z531 75) 91),(R (R Z4071 u32 32) u96 96),(R u91 (R u75 Z531 75) 91),(R u91 (R u75 Z531 75) 91)⟩,⟨Z1218,(R Z5399 u112 112),Z1218,Z1218⟩,⟨(R Z2131 u106 106),(R Z6400 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7383,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4450 u32 32) u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u91 Z1422 91),(R (R (R Z5606 u32 32) u96 96) u103 103),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z6600 u64 64),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3323,(R Z7538 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3599,(R Z7760 u47 47),(R u4 Z145 4)⟩,⟨(R u4 Z982 4),Z5076,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1736,(R Z5841 u112 112),Z1736,Z1736⟩,⟨(R u117 Z2739 117),(R Z6900 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z333 u67 67) u103 103),Z3789,(R (R Z333 u67 67) u103 103),(R (R Z333 u67 67) u103 103)⟩,⟨Z1128,Z5287,Z1128,Z1128⟩,⟨(R Z1950 u46 46),(R Z6166 u64 64),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2895,Z7087,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4202 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u121 Z1271 121),(R (R Z5520 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2220,Z6454,Z2220,Z2220⟩,⟨(R u124 Z3097 124),Z7425,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u75 Z742 75),(R Z4551 u103 103),(R u75 Z742 75),(R u75 Z742 75)⟩,⟨Z1474,(R (R Z5624 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2560,Z6654,Z2560,Z2560⟩,⟨Z3380,(R Z7587 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3671,(R Z7790 u64 64),(R u68 Z169 68)⟩,⟨Z1018,(R (R Z5123 u32 32) u96 96),Z1018,Z1018⟩,⟨Z1805,Z5986,Z1805,Z1805⟩,⟨(R u53 Z2756 53),(R Z6958 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3828,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1158,(R (R Z5343 u32 32) u96 96),Z1158,Z1158⟩,⟨Z2000,(R Z6290 u64 64),Z2000,Z2000⟩,⟨Z2911,Z7135,Z2911,Z2911⟩⟩,⟨⟨(R u78 Z631 78),Z4299,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1316,(R Z5552 u112 112),Z1316,Z1316⟩,⟨(R Z2267 u60 60),Z6502,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3158,(R Z7467 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R Z783 u32 32),(R Z4659 u112 112),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1525 u14 14),(R (R Z5643 u32 32) u96 96),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2613,(R (R Z6708 u47 47) u64 64),Z2613,Z2613⟩,⟨Z3462,(R Z7632 u64 64),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3506,(R Z7675 u47 47),(R u1 Z13 1)⟩,⟨Z890,(R (R Z4979 u32 32) u96 96),Z890,Z890⟩,⟨(R u91 Z1590 91),(R (R Z5725 u103 103) u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2689,(R Z6803 u47 47),Z2689,Z2689⟩⟩,⟨⟨(R u65 Z218 65),Z3719,Z7835,(R u65 Z218 65)⟩,⟨Z1082,Z5204,Z1082,Z1082⟩,⟨(R u68 Z1854 68),Z6062,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2808 53),Z7003,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z440,Z3879,Z440,Z440⟩,⟨Z1189,(R (R Z5375 u106 106) u112 112),Z1189,Z1189⟩,⟨(R (R Z2080 u103 103) u112 112),Z6361,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u121 Z2942 121),Z7337,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R Z4434 u32 32) u96 96),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u91 (R u75 Z1373 75) 91),(R (R Z5592 u32 32) u96 96),(R u91 (R u75 Z1373 75) 91),(R u91 (R u75 Z1373 75) 91)⟩,⟨Z2347,(R Z6560 u47 47),Z2347,Z2347⟩,⟨Z3257,Z7510,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3581,(R Z7724 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z942 u27 27),(R Z5017 u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u65 Z1694 65),(R Z5766 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2724 53),Z6850,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z290,Z3759,Z290,Z290⟩,⟨Z1115,(R (R Z5258 u103 103) u106 106),Z1115,Z1115⟩,⟨(R u117 Z1907 117),Z6126,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2859,Z7062,Z2859,Z2859⟩⟩,⟨⟨(R u75 (R Z541 u67 67) 75),Z4115,(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨(R Z1230 u96 96),Z5410,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2157 u46 46),Z6410,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2981 121),(R Z7389 u47 47),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z713,(R (R Z4462 u32 32) u96 96),Z713,Z713⟩,⟨(R u124 (R u91 Z1430 91) 124),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6618 u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3341,(R Z7554 u47 47),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3611,(R Z7768 u64 64),(R u4 Z152 4)⟩,⟨(R u4 Z989 4),Z5083,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1750,Z5855,Z1750,Z1750⟩,⟨(R u117 Z2743 117),(R Z6931 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3795,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1132,(R Z5294 u112 112),Z1132,Z1132⟩,⟨(R u110 Z1959 110),Z6242,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2899,Z7107,Z2899,Z2899⟩⟩,⟨⟨(R u68 Z592 68),Z4258,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u121 Z1279 121),Z5530,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u75 Z2228 75),Z6470,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u124 (R Z3101 u123 123) 124),(R Z7431 u47 47),(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨Z746,Z4590,Z746,Z746⟩,⟨Z1487,(R (R Z5628 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2582,Z6666,Z2582,Z2582⟩,⟨Z3388,(R Z7596 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3680,(R Z7800 u47 47),(R u68 Z173 68)⟩,⟨(R u53 Z1036 53),Z5134,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R (R Z1816 u67 67) u103 103),Z5998,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u53 Z2760 53),Z6966,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3833,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1163,(R (R Z5347 u32 32) u96 96),Z1163,Z1163⟩,⟨Z2032,Z6306,Z2032,Z2032⟩,⟨(R u57 Z2918 57),(R Z7144 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4371 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1325,Z5562,Z1325,Z1325⟩,⟨(R (R Z2290 u106 106) u112 112),Z6514,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7473 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4671 u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1533,(R (R Z5649 u32 32) u96 96),Z1533,Z1533⟩,⟨Z2635,Z6719,Z2635,Z2635⟩,⟨Z3471,(R Z7642 u64 64),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3534,(R Z7681 u64 64),(R u1 Z18 1)⟩,⟨Z901,(R (R Z4983 u32 32) u96 96),Z901,Z901⟩,⟨Z1594,(R (R Z5732 u103 103) u112 112),Z1594,Z1594⟩,⟨Z2693,Z6823,Z2693,Z2693⟩⟩,⟨⟨(R Z249 u14 14),Z3727,(R (R Z7847 u47 47) u64 64),(R Z249 u14 14)⟩,⟨Z1093,(R (R (R Z5236 u32 32) u96 96) u103 103),Z1093,Z1093⟩,⟨(R u68 Z1862 68),Z6078,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2818 53),(R Z7013 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z464,Z3883,Z464,Z464⟩,⟨(R Z1204 u32 32),(R Z5383 u112 112),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u57 Z2086 57),Z6370,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2946,(R Z7359 u47 47),Z2946,Z2946⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z4439 u32 32) u96 96),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u91 (R u75 Z1384 75) 91),(R (R Z5597 u32 32) u96 96),(R u91 (R u75 Z1384 75) 91),(R u91 (R u75 Z1384 75) 91)⟩,⟨(R (R u110 (R Z2395 u106 106) 110) u112 112),(R Z6568 u64 64),(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R u110 (R Z2395 u106 106) 110) u112 112)⟩,⟨(R Z3263 u123 123),Z7520,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3586,Z7739,(R u68 (R u65 Z62 65) 68)⟩,⟨Z956,(R Z5036 u112 112),Z956,Z956⟩,⟨Z1706,Z5805,Z1706,Z1706⟩,⟨(R u53 Z2728 53),(R Z6866 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z304,Z3763,Z304,Z304⟩,⟨Z1119,(R Z5263 u103 103),Z1119,Z1119⟩,⟨Z1924,Z6138,Z1924,Z1924⟩,⟨(R Z2881 u64 64),Z7071,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4138 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1234 u96 96),(R (R (R Z5511 u32 32) u96 96) u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2162 u46 46),Z6426,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 Z3089 124),Z7399,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u75 Z732 75),(R (R Z4467 u32 32) u96 96),(R u75 Z732 75),(R u75 Z732 75)⟩,⟨Z1450,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1450,Z1450⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6630,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3355,Z7568,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3635,Z7776,(R u4 Z156 4)⟩,⟨(R u68 Z1004 68),(R (R Z5115 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1763 u106 106),Z5954,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2748 117),Z6940,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3801,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1143,Z5305,Z1143,Z1143⟩,⟨(R u110 Z1965 110),Z6254,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2903,Z7113,Z2903,Z2903⟩⟩,⟨⟨(R Z621 u14 14),Z4266,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1300,(R Z5536 u103 103),Z1300,Z1300⟩,⟨Z2242,Z6486,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7439,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z751,(R Z4622 u112 112),Z751,Z751⟩,⟨Z1498,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1498,Z1498⟩,⟨Z2601,(R Z6678 u47 47),Z2601,Z2601⟩,⟨Z3415,(R Z7615 u47 47),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3686,(R (R Z7816 u47 47) u64 64),(R u1 Z180 1)⟩,⟨(R u117 Z1056 117),(R Z5148 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1825 4),(R Z6018 u47 47),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2780 117),Z6976,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3840,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1169,(R Z5352 u103 103),Z1169,Z1169⟩,⟨Z2042,Z6318,Z2042,Z2042⟩,⟨(R u57 Z2922 57),(R Z7162 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z640,Z4414,Z640,Z640⟩,⟨Z1330,(R Z5570 u112 112),Z1330,Z1330⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6530 u64 64),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u110 Z3204 110),(R Z7478 u64 64),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R u65 Z840 65),Z4706,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u78 Z1543 78),Z5683,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2658,Z6734,Z2658,Z2658⟩,⟨Z3486,(R Z7649 u47 47),Z3486,Z3486⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3546,Z7695,(R u65 Z23 65)⟩,⟨Z914,(R (R Z4987 u32 32) u96 96),Z914,Z914⟩,⟨(R u91 Z1598 91),(R (R Z5737 u103 103) u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2704,Z6833,Z2704,Z2704⟩⟩,⟨⟨(R Z254 u14 14),Z3733,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1101,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1101,Z1101⟩,⟨Z1871,Z6094,Z1871,Z1871⟩,⟨(R u53 Z2822 53),(R Z7024 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z490 u106 106),Z4055,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1209,Z5393,Z1209,Z1209⟩,⟨(R u121 Z2123 121),Z6382,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2954 57),(R Z7369 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4445 u32 32) u96 96),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R (R Z1416 u27 27) u32 32) u60 60),(R (R (R (R Z5601 u32 32) u96 96) u103 103) u112 112),(R (R (R Z1416 u27 27) u32 32) u60 60),(R (R (R Z1416 u27 27) u32 32) u60 60)⟩,⟨Z2446,Z6582,Z2446,Z2446⟩,⟨(R u124 Z3301 124),Z7529,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3593,(R Z7751 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z973 4),Z5052,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1726,Z5826,Z1726,Z1726⟩,⟨(R u53 Z2735 53),(R Z6877 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z328 u67 67),Z3782,(R Z328 u67 67),(R Z328 u67 67)⟩,⟨Z1124,(R Z5271 u106 106),Z1124,Z1124⟩,⟨(R Z1945 u46 46),Z6150,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2891,(R Z7079 u47 47),Z2891,Z2891⟩⟩,⟨⟨(R u75 (R u68 Z574 68) 75),Z4174,(R u75 (R u68 Z574 68) 75),(R u75 (R u68 Z574 68) 75)⟩,⟨(R u57 Z1245 57),(R (R Z5515 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2212 u11 11) u47 47),(R Z6446 u64 64),(R (R Z2212 u11 11) u47 47),(R (R Z2212 u11 11) u47 47)⟩,⟨(R u124 Z3093 124),Z7416,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u75 Z737 75),(R (R Z4526 u103 103) u112 112),(R u75 Z737 75),(R u75 Z737 75)⟩,⟨Z1470,(R (R Z5619 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6646,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3373,Z7576,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3642,(R Z7784 u47 47),(R u68 Z165 68)⟩,⟨(R u68 Z1012 68),(R (R Z5119 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1787,Z5970,Z1787,Z1787⟩,⟨(R u117 Z2752 117),Z6946,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3809,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1153,(R Z5329 u103 103),Z1153,Z1153⟩,⟨(R u110 Z1970 110),Z6274,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨Z2907,Z7126,Z2907,Z2907⟩⟩,⟨⟨(R u78 Z626 78),Z4282,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1310,(R Z5542 u106 106),Z1310,Z1310⟩,⟨Z2253,(R Z6492 u64 64),Z2253,Z2253⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7456,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z767,Z4647,Z767,Z767⟩,⟨Z1507,(R (R Z5638 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2608,(R Z6688 u64 64),Z2608,Z2608⟩,⟨Z3441,(R Z7622 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z193 1),Z3691,Z7821,(R u1 Z193 1)⟩,⟨(R u117 Z1064 117),(R Z5174 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1833 4),(R Z6028 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2784 117),(R Z6981 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3866,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1176,Z5362,Z1176,Z1176⟩,⟨Z2053,(R Z6338 u47 47),Z2053,Z2053⟩,⟨(R u57 Z2929 57),Z7295,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z651,(R (R Z4422 u32 32) u96 96),Z651,Z651⟩,⟨Z1337,Z5576,Z1337,Z1337⟩,⟨(R u110 Z2322 110),Z6538,(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7487 u47 47) u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z859,Z4731,Z859,Z859⟩,⟨(R Z1548 u96 96),(R Z5689 u112 112),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2665 u123 123),Z6773,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3493,(R Z7657 u47 47),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3501,(R Z7670 u47 47),(R u1 Z10 1)⟩,⟨Z885,Z4938,Z885,Z885⟩,⟨Z1573,(R (R Z5712 u103 103) u106 106),Z1573,Z1573⟩,⟨Z2672,(R Z6792 u64 64),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z212 65),Z3713,(R (R Z7831 u47 47) u64 64),(R u65 Z212 65)⟩,⟨Z1076,Z5199,Z1076,Z1076⟩,⟨(R u68 Z1848 68),Z6050,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2789 117),Z6996,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z3876,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1181,(R Z5371 u103 103),Z1181,Z1181⟩,⟨(R (R Z2077 u103 103) u112 112),Z6350,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u121 Z2939 121),(R Z7331 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z684 78),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u91 Z1369 91),(R (R Z5589 u32 32) u96 96),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u110 Z2330 110),Z6550,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3245,Z7502,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,Z7716,(R u65 Z32 65)⟩,⟨(R Z938 u27 27),Z5000,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u1 Z1677 1),(R Z5748 u103 103),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2715,Z6843,Z2715,Z2715⟩⟩,⟨⟨(R u78 Z274 78),Z3741,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1108,(R (R Z5246 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u53 Z1885 53),Z6114,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2845 117),(R (R Z7035 u47 47) u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u75 Z532 75),Z4098,(R u75 Z532 75),(R u75 Z532 75)⟩,⟨Z1221,(R Z5401 u112 112),Z1221,Z1221⟩,⟨Z2140,Z6402,Z2140,Z2140⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7385 u47 47),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z705,(R (R Z4453 u32 32) u96 96),Z705,Z705⟩,⟨(R u91 Z1423 91),(R (R (R Z5607 u32 32) u96 96) u103 103),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2452 u103 103) u112 112),Z6602,(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3331,Z7540,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3601,(R Z7762 u64 64),(R u4 Z146 4)⟩,⟨(R u4 Z984 4),(R Z5077 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1738,(R Z5845 u112 112),Z1738,Z1738⟩,⟨(R u117 Z2740 117),Z6920,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z334,Z3791,Z334,Z334⟩,⟨Z1129,Z5290,Z1129,Z1129⟩,⟨(R u110 Z1952 110),(R Z6168 u64 64),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2896,Z7089,Z2896,Z2896⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4203 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5521 u103 103),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u75 Z2222 75),Z6462,(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨(R u124 Z3098 124),Z7426,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u75 Z743 75),(R Z4555 u106 106),(R u75 Z743 75),(R u75 Z743 75)⟩,⟨Z1475,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1475,Z1475⟩,⟨Z2573,(R Z6661 u47 47),Z2573,Z2573⟩,⟨Z3382,Z7588,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3672,(R Z7794 u47 47),(R u68 Z170 68)⟩,⟨Z1023,(R (R Z5125 u32 32) u96 96),Z1023,Z1023⟩,⟨(R (R Z1813 u67 67) u103 103),Z5989,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u53 Z2757 53),Z6961,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3829,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1160,(R (R Z5344 u32 32) u96 96),Z1160,Z1160⟩,⟨(R Z2001 u47 47),Z6294,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2914 57),(R Z7136 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4310,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1317,Z5557,Z1317,Z1317⟩,⟨(R Z2268 u60 60),Z6506,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7468,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4666 u112 112),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5645 u32 32) u96 96),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2621,(R Z6710 u64 64),Z2621,Z2621⟩,⟨Z3467,Z7633,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3527,Z7676,(R u1 Z14 1)⟩,⟨Z895,(R (R (R Z4980 u32 32) u96 96) u103 103),Z895,Z895⟩,⟨(R u91 Z1591 91),(R Z5726 u103 103),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2690 u60 60),(R Z6805 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u65 Z219 65),Z3721,(R Z7836 u64 64),(R u65 Z219 65)⟩,⟨Z1087,(R (R Z5222 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u68 Z1857 68),Z6070,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2809 53),Z7004,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z456,Z3880,Z456,Z456⟩,⟨Z1192,(R Z5376 u106 106),Z1192,Z1192⟩,⟨(R (R Z2081 u103 103) u112 112),Z6362,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u121 Z2943 121),Z7338,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R Z4435 u32 32) u96 96),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R u91 (R u75 Z1375 75) 91),(R (R Z5593 u32 32) u96 96),(R u91 (R u75 Z1375 75) 91),(R u91 (R u75 Z1375 75) 91)⟩,⟨(R u110 (R u78 Z2383 78) 110),Z6561,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,⟨(R Z3258 u123 123),(R Z7511 u64 64),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3582,(R Z7730 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z943 u27 27),(R Z5019 u106 106),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u65 Z1698 65),(R Z5774 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2725 53),(R Z6853 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z301,Z3760,Z301,Z301⟩,⟨Z1116,(R Z5260 u103 103),Z1116,Z1116⟩,⟨(R u117 Z1914 117),Z6129,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2866,(R Z7065 u47 47),Z2866,Z2866⟩⟩,⟨⟨Z546,Z4119,Z546,Z546⟩,⟨Z1231,Z5414,Z1231,Z1231⟩,⟨(R Z2158 u46 46),Z6418,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z3010 57),(R Z7391 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z719,(R (R Z4463 u32 32) u96 96),Z719,Z719⟩,⟨(R u124 Z1435 124),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6622,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3351,(R Z7556 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3613,Z7770,(R u4 Z153 4)⟩,⟨(R u4 Z990 4),Z5084,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1760 u106 106),Z5856,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2744 117),Z6933,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3797,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1134,(R Z5296 u112 112),Z1134,Z1134⟩,⟨(R u110 Z1961 110),Z6246,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2900,Z7108,Z2900,Z2900⟩⟩,⟨⟨Z599,(R (R Z4261 u32 32) u96 96),Z599,Z599⟩,⟨(R u121 Z1280 121),Z5531,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u75 Z2230 75),Z6471,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u124 (R Z3102 u123 123) 124),(R Z7433 u64 64),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u75 Z748 75),Z4598,(R u75 Z748 75),(R u75 Z748 75)⟩,⟨Z1495,(R (R Z5630 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2583,(R Z6669 u64 64),Z2583,Z2583⟩,⟨Z3390,(R Z7602 u47 47),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R Z174 u67 67) 68),Z3682,(R Z7802 u64 64),(R u68 (R Z174 u67 67) 68)⟩,⟨(R u53 Z1038 53),(R Z5140 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6002,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u53 Z2761 53),(R Z6970 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3835,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1164,(R (R Z5348 u32 32) u96 96),Z1164,Z1164⟩,⟨Z2033,Z6309,Z2033,Z2033⟩,⟨(R u57 Z2919 57),(R Z7151 u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z637,Z4374,Z637,Z637⟩,⟨Z1326,Z5564,Z1326,Z1326⟩,⟨Z2295,(R Z6522 u47 47),Z2295,Z2295⟩,⟨(R Z3183 u46 46),Z7474,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z811,Z4674,Z811,Z811⟩,⟨(R u78 Z1534 78),(R (R Z5652 u32 32) u96 96),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2639,Z6725,Z2639,Z2639⟩,⟨Z3472,Z7643,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3538,(R (R Z7686 u47 47) u64 64),(R u65 Z20 65)⟩,⟨Z908,(R (R (R Z4984 u32 32) u96 96) u112 112),Z908,Z908⟩,⟨Z1595,(R (R Z5733 u103 103) u112 112),Z1595,Z1595⟩,⟨(R u124 Z2694 124),Z6824,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R Z250 u14 14),Z3729,(R (R Z7852 u47 47) u64 64),(R Z250 u14 14)⟩,⟨Z1095,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1095,Z1095⟩,⟨(R u68 Z1863 68),Z6082,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2819 53),(R Z7015 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3884,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1205,Z5384,Z1205,Z1205⟩,⟨(R u57 Z2089 57),Z6374,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2951 57),(R Z7361 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R (R (R Z5598 u32 32) u96 96) u103 103) u106 106),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2439,Z6570,Z2439,Z2439⟩,⟨(R u124 Z3291 124),Z7522,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3587,(R Z7740 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z961 91),(R Z5038 u112 112),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1712,(R Z5817 u112 112),Z1712,Z1712⟩,⟨(R u53 Z2729 53),(R Z6871 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z310,Z3775,Z310,Z310⟩,⟨Z1120,(R Z5264 u103 103),Z1120,Z1120⟩,⟨Z1931,Z6142,Z1931,Z1931⟩,⟨Z2882,Z7072,Z2882,Z2882⟩⟩,⟨⟨(R u4 Z563 4),(R Z4146 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1235,(R (R Z5512 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2189,(R Z6437 u47 47),Z2189,Z2189⟩,⟨(R u124 Z3090 124),Z7400,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z733,(R Z4487 u112 112),Z733,Z733⟩,⟨Z1455,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1455,Z1455⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6634,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3357,Z7571,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3637,(R Z7779 u47 47),(R u4 Z157 4)⟩,⟨(R u68 Z1006 68),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1764 u106 106),Z5958,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2749 117),Z6941,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3803,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1146,Z5308,Z1146,Z1146⟩,⟨Z1966,Z6262,Z1966,Z1966⟩,⟨Z2904,(R Z7117 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R Z622 u14 14),(R Z4274 u106 106),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1302,(R Z5538 u103 103),Z1302,Z1302⟩,⟨Z2243,(R Z6489 u64 64),Z2243,Z2243⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7441 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z755,Z4626,Z755,Z755⟩,⟨Z1499,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1499,Z1499⟩,⟨Z2602,(R Z6680 u47 47),Z2602,Z2602⟩,⟨Z3417,Z7616,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3688,(R Z7817 u64 64),(R u1 Z181 1)⟩,⟨(R u117 Z1058 117),(R Z5156 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1827 4),(R Z6020 u47 47),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2781 117),Z6977,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3841,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1172,Z5355,Z1172,Z1172⟩,⟨Z2044,Z6322,Z2044,Z2044⟩,⟨(R u57 Z2926 57),(R Z7164 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z641,Z4418,Z641,Z641⟩,⟨Z1331,(R Z5571 u112 112),Z1331,Z1331⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6532 u64 64),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3206,(R Z7480 u47 47),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z843 65),Z4707,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1544,Z5685,Z1544,Z1544⟩,⟨(R Z2660 u123 123),Z6740,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3488,(R Z7651 u64 64),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3547,(R Z7696 u64 64),(R u65 Z28 65)⟩,⟨Z915,(R (R Z4989 u32 32) u96 96),Z915,Z915⟩,⟨Z1599,(R Z5738 u103 103),Z1599,Z1599⟩,⟨(R u124 Z2706 124),(R Z6836 u47 47),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u78 Z262 78),Z3735,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1103,(R (R Z5241 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u53 Z1874 53),(R Z6098 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2833 117),(R Z7026 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u91 (R u75 Z525 75) 91),Z4058,(R u91 (R u75 Z525 75) 91),(R u91 (R u75 Z525 75) 91)⟩,⟨Z1211,Z5395,Z1211,Z1211⟩,⟨(R u121 Z2125 121),(R Z6390 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2955 57),(R Z7374 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R Z4446 u32 32) u96 96),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R (R Z1418 u27 27) u60 60),(R (R (R Z5602 u32 32) u96 96) u103 103),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z6590 u47 47),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7530 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3594,(R Z7753 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z976 4),Z5053,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1729,Z5833,Z1729,Z1729⟩,⟨(R u53 Z2736 53),(R (R Z6882 u47 47) u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z329 u67 67) u103 103),Z3784,(R (R Z329 u67 67) u103 103),(R (R Z329 u67 67) u103 103)⟩,⟨Z1125,(R Z5272 u106 106),Z1125,Z1125⟩,⟨(R Z1946 u46 46),(R Z6158 u47 47),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2892,Z7080,Z2892,Z2892⟩⟩,⟨⟨(R u75 (R u68 Z577 68) 75),Z4175,(R u75 (R u68 Z577 68) 75),(R u75 (R u68 Z577 68) 75)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5516 u32 32) u96 96),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R Z2215 u11 11) u47 47),(R Z6448 u64 64),(R (R Z2215 u11 11) u47 47),(R (R Z2215 u11 11) u47 47)⟩,⟨(R u124 Z3094 124),(R Z7420 u47 47),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u75 Z738 75),(R Z4535 u103 103),(R u75 Z738 75),(R u75 Z738 75)⟩,⟨Z1471,(R (R Z5620 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6650 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3375,(R Z7577 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3645,Z7785,(R u68 Z166 68)⟩,⟨(R u68 Z1013 68),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1788,Z5974,Z1788,Z1788⟩,⟨Z2753,Z6952,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z365 68),Z3823,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1155,(R (R Z5340 u32 32) u96 96),Z1155,Z1155⟩,⟨Z1973,(R Z6282 u47 47),Z1973,Z1973⟩,⟨Z2908,(R Z7127 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z627 78),(R Z4287 u112 112),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1311,(R (R Z5544 u106 106) u112 112),Z1311,Z1311⟩,⟨Z2255,Z6493,Z2255,Z2255⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7458 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z4651 u112 112),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1509,(R (R Z5639 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2609,(R Z6702 u47 47),Z2609,Z2609⟩,⟨Z3443,(R Z7624 u47 47),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3696,(R Z7822 u64 64),(R u65 Z202 65)⟩,⟨(R u117 Z1065 117),(R Z5176 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1834 4),Z6030,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2785 117),Z6985,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3868,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1177,(R (R Z5366 u103 103) u112 112),Z1177,Z1177⟩,⟨Z2055,(R Z6340 u47 47),Z2055,Z2055⟩,⟨(R u121 Z2931 121),Z7302,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4423 u32 32) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1338,Z5582,Z1338,Z1338⟩,⟨(R u110 Z2323 110),Z6541,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨(R Z3233 u64 64),(R Z7488 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z864,Z4904,Z864,Z864⟩,⟨Z1553,Z5696,Z1553,Z1553⟩,⟨Z2666,(R Z6776 u47 47),Z2666,Z2666⟩,⟨Z3495,Z7658,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3503,(R Z7672 u64 64),(R u1 Z11 1)⟩,⟨Z887,(R (R Z4939 u32 32) u96 96),Z887,Z887⟩,⟨(R (R Z1576 u27 27) u32 32),(R (R Z5716 u103 103) u106 106),(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨Z2673,Z6798,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z213 65),Z3716,(R Z7832 u64 64),(R u65 Z213 65)⟩,⟨Z1078,Z5200,Z1078,Z1078⟩,⟨(R u68 Z1851 68),Z6054,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2806,(R Z6998 u47 47),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z430 65),Z3877,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,(R Z5372 u103 103),Z1182,Z1182⟩,⟨(R (R Z2078 u103 103) u112 112),Z6354,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 Z2940 121),Z7334,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R u91 (R u75 Z1370 75) 91),(R (R Z5590 u32 32) u96 96),(R u91 (R u75 Z1370 75) 91),(R u91 (R u75 Z1370 75) 91)⟩,⟨Z2334,(R Z6557 u47 47),Z2334,Z2334⟩,⟨Z3246,Z7506,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3566,(R Z7720 u47 47),(R u65 Z33 65)⟩,⟨Z940,(R Z5008 u103 103),Z940,Z940⟩,⟨(R u65 Z1689 65),(R Z5752 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2721 53),(R Z6845 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z277,Z3756,Z277,Z277⟩,⟨Z1113,(R Z5247 u103 103),Z1113,Z1113⟩,⟨(R u117 Z1903 117),Z6118,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2847 117),(R Z7036 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u91 (R u75 Z535 75) 91),Z4103,(R u91 (R u75 Z535 75) 91),(R u91 (R u75 Z535 75) 91)⟩,⟨Z1224,(R Z5402 u112 112),Z1224,Z1224⟩,⟨Z2151,Z6406,Z2151,Z2151⟩,⟨(R u121 Z2977 121),Z7386,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z707,(R (R Z4454 u32 32) u96 96),Z707,Z707⟩,⟨(R u124 (R u91 Z1424 91) 124),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨(R Z2453 u103 103),Z6606,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3337,(R Z7545 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3603,(R Z7766 u47 47),(R u4 Z147 4)⟩,⟨(R u4 Z986 4),Z5079,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1741,(R Z5848 u112 112),Z1741,Z1741⟩,⟨(R u117 Z2741 117),Z6927,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3793,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1130,(R Z5292 u112 112),Z1130,Z1130⟩,⟨Z1954,Z6234,Z1954,Z1954⟩,⟨Z2897,Z7093,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z589 68),Z4246,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5525 u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u75 Z2224 75),Z6466,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u124 (R Z3099 u123 123) 124),Z7428,(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨(R u75 Z744 75),(R (R Z4563 u106 106) u112 112),(R u75 Z744 75),(R u75 Z744 75)⟩,⟨Z1476,(R (R Z5626 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2576,(R Z6662 u47 47),Z2576,Z2576⟩,⟨Z3384,Z7592,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3675,(R (R Z7795 u47 47) u64 64),(R u68 Z171 68)⟩,⟨(R u53 Z1027 53),(R (R Z5126 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5990,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u53 Z2758 53),Z6964,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3830,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1161,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1161,Z1161⟩,⟨(R Z2003 u47 47),Z6298,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2916 57),Z7139,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4311,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1319,Z5558,Z1319,Z1319⟩,⟨(R u124 Z2276 124),Z6509,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3180 u64 64),Z7469,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z785 78),(R Z4667 u112 112),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1531,(R (R Z5646 u32 32) u96 96),Z1531,Z1531⟩,⟨Z2623,(R Z6712 u64 64),Z2623,Z2623⟩,⟨Z3469,(R Z7640 u47 47),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3530,(R Z7677 u64 64),(R u1 Z15 1)⟩,⟨Z897,(R (R (R Z4981 u32 32) u96 96) u106 106),Z897,Z897⟩,⟨(R u91 Z1592 91),(R Z5728 u103 103),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2691 u60 60),Z6812,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z225,Z3722,(R (R Z7841 u47 47) u64 64),Z225⟩,⟨Z1088,(R Z5228 u112 112),Z1088,Z1088⟩,⟨(R u68 Z1859 68),Z6074,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2810 53),(R Z7006 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3881,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1198,(R Z5378 u106 106),Z1198,Z1198⟩,⟨(R Z2082 u112 112),Z6364,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2944 121),(R Z7342 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4437 u32 32) u96 96),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u91 (R u75 Z1379 75) 91),(R (R Z5594 u32 32) u96 96),(R u91 (R u75 Z1379 75) 91),(R u91 (R u75 Z1379 75) 91)⟩,⟨(R u110 (R u78 Z2384 78) 110),Z6562,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨(R Z3259 u123 123),Z7512,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3583,Z7733,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z948 91),(R Z5029 u112 112),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u65 Z1700 65),(R Z5797 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2726 53),(R Z6855 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z302,Z3761,Z302,Z302⟩,⟨Z1117,(R (R Z5261 u103 103) u112 112),Z1117,Z1117⟩,⟨(R u117 Z1917 117),Z6130,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2878,Z7068,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z557 4),Z4122,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1232 u96 96),(R (R Z5509 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2159 u46 46),Z6422,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3011 57),(R (R Z7396 u47 47) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z729 u47 47),(R (R Z4465 u32 32) u96 96),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u124 Z1436 124),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6626 u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3352,(R Z7558 u47 47),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3620,(R Z7773 u47 47),(R u4 Z154 4)⟩,⟨(R u68 Z999 68),(R (R Z5102 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1761,Z5871,Z1761,Z1761⟩,⟨(R u117 Z2745 117),Z6934,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3799,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1135,(R Z5297 u112 112),Z1135,Z1135⟩,⟨Z1963,Z6250,Z1963,Z1963⟩,⟨Z2901,Z7109,Z2901,Z2901⟩⟩,⟨⟨Z615,(R (R Z4262 u32 32) u96 96),Z615,Z615⟩,⟨Z1288,(R (R Z5532 u103 103) u106 106),Z1288,Z1288⟩,⟨(R u75 Z2233 75),Z6474,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u124 (R Z3103 u123 123) 124),Z7434,(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨(R u75 Z749 75),Z4614,(R u75 Z749 75),(R u75 Z749 75)⟩,⟨Z1496,(R (R Z5631 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2585,(R Z6670 u64 64),Z2585,Z2585⟩,⟨Z3412,(R Z7604 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z175,Z3683,(R Z7805 u47 47),Z175⟩,⟨(R u53 Z1043 53),(R (R Z5141 u103 103) u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1818,Z6006,Z1818,Z1818⟩,⟨(R u53 Z2762 53),Z6972,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z384,Z3837,Z384,Z384⟩,⟨Z1165,(R (R Z5350 u32 32) u96 96),Z1165,Z1165⟩,⟨Z2035,Z6310,Z2035,Z2035⟩,⟨(R u57 Z2920 57),(R Z7155 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z638,(R Z4382 u106 106),Z638,Z638⟩,⟨Z1328,Z5565,Z1328,Z1328⟩,⟨Z2313,(R Z6524 u47 47),Z2313,Z2313⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7476 u47 47),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4702,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1535,(R Z5657 u103 103),Z1535,Z1535⟩,⟨Z2646,Z6726,Z2646,Z2646⟩,⟨Z3473,Z7646,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,(R Z7687 u64 64),(R u65 Z21 65)⟩,⟨Z911,(R (R Z4985 u32 32) u96 96),Z911,Z911⟩,⟨(R u91 Z1596 91),(R (R Z5734 u103 103) u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u124 Z2697 124),(R Z6826 u47 47),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z251,Z3730,Z251,Z251⟩,⟨Z1098,(R (R Z5238 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u68 Z1864 68),(R Z6090 u47 47),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2820 53),(R Z7019 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3885,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1207 u32 32),Z5388,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2095 57),Z6377,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2952 57),Z7365,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1394,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1394,Z1394⟩,⟨Z2440,Z6577,Z2440,Z2440⟩,⟨Z3292,Z7525,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3589,(R Z7745 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z966 u67 67),(R Z5041 u112 112),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1723,(R Z5819 u112 112),Z1723,Z1723⟩,⟨(R u53 Z2731 53),(R Z6873 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z315,Z3778,Z315,Z315⟩,⟨Z1121,(R Z5266 u103 103),Z1121,Z1121⟩,⟨Z1937,Z6145,Z1937,Z1937⟩,⟨(R Z2883 u64 64),Z7076,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4158,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u57 Z1242 57),(R (R Z5513 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2197,(R Z6440 u47 47),Z2197,Z2197⟩,⟨(R u124 Z3091 124),Z7401,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z735,Z4490,Z735,Z735⟩,⟨Z1459,(R (R Z5617 u32 32) u96 96),Z1459,Z1459⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6642 u47 47),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3359,Z7572,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3639,(R Z7781 u64 64),(R u4 Z158 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1765,Z5960,Z1765,Z1765⟩,⟨(R u117 Z2750 117),(R Z6943 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3806,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1151,Z5309,Z1151,Z1151⟩,⟨(R u110 Z1967 110),Z6266,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨Z2905,Z7122,Z2905,Z2905⟩⟩,⟨⟨(R Z623 u14 14),(R Z4275 u106 106),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1305,(R Z5540 u103 103),Z1305,Z1305⟩,⟨Z2247,(R Z6490 u64 64),Z2247,Z2247⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7450 u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z758,Z4642,Z758,Z758⟩,⟨Z1500,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1500,Z1500⟩,⟨Z2606,Z6682,Z2606,Z2606⟩,⟨Z3418,(R Z7617 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3689,Z7818,(R u1 Z182 1)⟩,⟨(R u117 Z1059 117),Z5164,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1828 4),Z6022,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2782 117),(R Z6979 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3854,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1174,(R Z5356 u112 112),Z1174,Z1174⟩,⟨Z2047,Z6326,Z2047,Z2047⟩,⟨(R u57 Z2927 57),(R Z7166 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z644,Z4419,Z644,Z644⟩,⟨Z1335,Z5573,Z1335,Z1335⟩,⟨(R Z2320 u46 46),Z6533,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3211,(R Z7482 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z845 65),Z4714,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u78 Z1545 78),(R Z5687 u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2661 u123 123),Z6742,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3489,Z7652,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3548,Z7699,(R u65 Z29 65)⟩,⟨Z916,(R (R Z4990 u32 32) u96 96),Z916,Z916⟩,⟨(R Z1603 u96 96),(R Z5741 u103 103),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u124 Z2707 124),(R Z6838 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z264,Z3737,Z264,Z264⟩,⟨Z1104,(R (R Z5242 u32 32) u96 96),Z1104,Z1104⟩,⟨(R u53 Z1877 53),(R Z6100 u64 64),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2834 117),(R Z7028 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u75 Z526 75),Z4067,(R u75 Z526 75),(R u75 Z526 75)⟩,⟨Z1212,(R Z5397 u112 112),Z1212,Z1212⟩,⟨(R u121 Z2126 121),Z6394,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2956 57),(R Z7376 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R Z4447 u32 32) u96 96),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z5603 u32 32) u96 96) u103 103),(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z1419 u27 27) u32 32) u60 60)⟩,⟨(R (R Z2449 u103 103) u112 112),(R Z6592 u47 47),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3317,Z7533,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3595,(R Z7756 u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z5060 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1734,Z5837,Z1734,Z1734⟩,⟨(R u117 Z2737 117),(R Z6883 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z330 u67 67) u103 103),Z3786,(R (R Z330 u67 67) u103 103),(R (R Z330 u67 67) u103 103)⟩,⟨Z1126,(R Z5275 u106 106),Z1126,Z1126⟩,⟨(R Z1948 u46 46),(R Z6160 u47 47),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2893,(R Z7081 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u75 (R u68 Z580 68) 75),Z4182,(R u75 (R u68 Z580 68) 75),(R u75 (R u68 Z580 68) 75)⟩,⟨(R u121 Z1268 121),(R (R Z5517 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2216,Z6450,Z2216,Z2216⟩,⟨(R u124 Z3095 124),(R Z7422 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z739,(R Z4546 u103 103),Z739,Z739⟩,⟨Z1472,(R (R Z5621 u32 32) u96 96),Z1472,Z1472⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6652 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3376,(R Z7585 u47 47),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3649,(R Z7786 u64 64),(R u68 Z167 68)⟩,⟨(R u68 Z1015 68),(R (R Z5121 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1789,Z5978,Z1789,Z1789⟩,⟨(R u53 Z2754 53),Z6953,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3826,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1156,(R (R (R Z5341 u32 32) u96 96) u103 103),Z1156,Z1156⟩,⟨Z1984,(R Z6284 u47 47),Z1984,Z1984⟩,⟨Z2909,Z7131,Z2909,Z2909⟩⟩,⟨⟨(R u78 Z628 78),Z4291,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1313,(R Z5547 u106 106),Z1313,Z1313⟩,⟨Z2264,Z6494,Z2264,Z2264⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7460 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z780 u14 14),(R Z4655 u112 112),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1518,(R (R Z5641 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2610,(R Z6704 u47 47),Z2610,Z2610⟩,⟨Z3445,(R Z7626 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3707,(R Z7824 u47 47),(R u65 Z206 65)⟩,⟨(R u117 Z1067 117),Z5186,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1836 4),Z6038,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2786 117),(R Z6989 u47 47),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3873,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1178,(R Z5367 u103 103),Z1178,Z1178⟩,⟨Z2056,Z6342,Z2056,Z2056⟩,⟨(R u121 Z2932 121),(R Z7304 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z680 78),(R (R (R Z4425 u32 32) u96 96) u103 103),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1339,Z5583,Z1339,Z1339⟩,⟨(R u110 Z2325 110),Z6545,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7498 u47 47),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z873,(R (R Z4908 u32 32) u96 96),Z873,Z873⟩,⟨Z1567,Z5703,Z1567,Z1567⟩,⟨Z2667,Z6781,Z2667,Z2667⟩,⟨Z3496,(R Z7659 u64 64),Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40405 ok40405)
