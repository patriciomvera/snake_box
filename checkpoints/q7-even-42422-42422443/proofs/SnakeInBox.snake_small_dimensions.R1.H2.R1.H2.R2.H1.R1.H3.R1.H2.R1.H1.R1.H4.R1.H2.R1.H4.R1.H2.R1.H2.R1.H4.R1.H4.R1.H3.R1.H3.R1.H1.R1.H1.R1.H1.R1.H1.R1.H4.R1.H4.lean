import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s27868 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441009) (lf 90117) (lf 90117)) (node (lf 8412490009117514285188) (lf 9298194936729743179822) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127007486189767) (lf 5460875833932270125068) (lf 127007486189767) (lf 127007486189767)) (node (lf 16980484325) (lf 6936804524210208047140) (lf 16980484325) (lf 16980484325))) (node (node (lf 7379454317793767374980) (lf 12080701492) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 8855401027962940342330) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071971074416623758) (lf 8117234003248553295886) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1108019663920054450) (lf 7674728343549600366652) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1728659) (lf 1035953267681312868) (lf 1728659) (lf 1728659)) (node (lf 3691421747) (lf 9298194958719975735382) (lf 3691421747) (lf 3691421747)) (node (lf 12691760790363645214744) (lf 7969714097152671875092) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 17114775742)) (node (node (lf 51131384569877) (lf 126454441230366) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548349) (lf 1022424878290599968) (lf 1548349) (lf 1548349)) (node (lf 130307766132933) (lf 7969849206241004863510) (lf 130307766132933) (lf 130307766132933)) (lf 3408183))) (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (node (lf 2751782949) (lf 139650057355316) (lf 2751782949) (lf 2751782949)) (node (lf 5436416069) (lf 7231790286609372577804) (lf 5436416069) (lf 5436416069)) (node (lf 16175194343) (lf 103365233573926) (lf 16175194343) (lf 16175194343))) (node (node (lf 774698310208405636) (lf 963872583899070522) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637904994319) (lf 16107044948) (lf 34637904994319) (lf 34637904994319)) (node (lf 132505178595473) (lf 8117288046444081840142) (lf 132505178595473) (lf 132505178595473)) (node (lf 8523800631) (lf 120958896275516) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517546404981246148614) (lf 1144001175226662940) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025196665124454420) (lf 1022413881831981068) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 68725718556701) (lf 101165002326036) (lf 68725718556701) (lf 68725718556701)) (lf 3260685)) (node (node (lf 10551960982613844549646) (lf 9371981904228622581790) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1135011022429913260) (lf 1022418281623388198) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 135805189808295) (lf 6936723457217891975200) (lf 135805189808295) (lf 135805189808295)) (lf 3178821))) (node (node (node (lf 1613957) (lf 229383) (lf 1613957) (lf 1613957)) (node (lf 15637749925) (lf 17046683702) (lf 15637749925) (lf 15637749925)) (node (lf 5302214723) (lf 7674566187574735667212) (lf 5302214723) (lf 5302214723)) (node (lf 132507192074449) (lf 7305793455477668479024) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1187857) (lf 15301927012) (lf 1187857) (lf 1187857)) (node (lf 105015105904783) (lf 131956831289446) (lf 105015105904783) (lf 105015105904783)) (node (lf 48933972254741) (lf 846754801579950094) (lf 48933972254741) (lf 48933972254741)) (node (lf 15638143161) (lf 891820484667686980) (lf 15638143161) (lf 15638143161))) (node (node (lf 3825410069) (lf 15435874332) (lf 3825410069) (lf 3825410069)) (node (lf 9002839869819446395028) (lf 1022435872199081998) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1843297) (lf 972858889681436692) (lf 1843297) (lf 1843297)) (lf 3277079)) (node (node (lf 10625756950164884652056) (lf 9298167914032467279916) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 105015911243935) (lf 1044959919931719728) (lf 105015911243935) (lf 105015911243935)) (node (lf 16175145189) (lf 7010609512704666730528) (lf 16175145189) (lf 16175145189)) (lf 3342673))) (node (node (node (lf 79791760605869320014184452) (lf 11543814188) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 1144052852273938486) (lf 12550758539) (lf 12550758539)) (node (lf 1062970472298741900) (lf 8560136003903971360780) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 974947) (lf 7969849224932702535736) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 1144027564110495822) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914795094032) (lf 1035945568885194836) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441748119) (lf 118756785979406) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852565098911132447113276) (lf 13959413840) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12550660243) (lf 1144052852273938460) (lf 12550660243) (lf 12550660243)) (node (lf 12416622745) (lf 1022407285433204758) (lf 12416622745) (lf 12416622745)) (node (lf 123709622460577) (lf 7010501420816051503126) (lf 123709622460577) (lf 123709622460577)) (lf 3162407)) (node (node (lf 11476983971) (lf 126455514972206) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1044959921273897028) (lf 1613893) (lf 1613893)) (node (lf 1941675) (lf 7674737335355692335136) (lf 1941675) (lf 1941675)) (lf 3342687)))) (node (node (node (node (lf 548871) (lf 3424627) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 1008905279020384308) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 7010402336126691033100) (lf 127008023044291) (lf 127008023044291)) (node (lf 16980484269) (lf 108862657576996) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476770955) (lf 102263507337270) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577741) (lf 9371954898024021098554) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 6789077437138304417806) (lf 1712209) (lf 1712209)) (node (lf 8389566517) (lf 7969885255928744820796) (lf 8389566517) (lf 8389566517))) (node (node (lf 83417800140907063963435012) (lf 1144039658738401380) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959840787) (lf 9371972933313251541088) (lf 3959840787) (lf 3959840787)) (node (lf 15101272279) (lf 87970862596116) (lf 15101272279) (lf 15101272279)) (lf 3416479)) (node (node (lf 1302559) (lf 927828390294700062) (lf 1302559) (lf 1302559)) (node (lf 33539064438813) (lf 1022438072430329888) (lf 33539064438813) (lf 33539064438813)) (node (lf 8707908163813707907236) (lf 107762206408726) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3178809))) (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 3288670245) (lf 9371972909123995729972) (lf 3288670245) (lf 3288670245)) (node (lf 7047094345) (lf 666609716973174796) (lf 7047094345) (lf 7047094345)) (node (lf 17114718439) (lf 855775194974240806) (lf 17114718439) (lf 17114718439))) (node (node (lf 81605370651179753903570950) (lf 13825515598) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 91277957943849737030778894) (lf 126458199326806) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101206673) (lf 6936723447322287325198) (lf 15101206673) (lf 15101206673)) (node (lf 2089207) (lf 891817186132803646) (lf 2089207) (lf 2089207))) (node (node (lf 118208171532435) (lf 927837185984806940) (lf 118208171532435) (lf 118208171532435)) (node (lf 103915996995749) (lf 1022425976460066828) (lf 103915996995749) (lf 103915996995749)) (node (lf 16980386013) (lf 8117414150532183326740) (lf 16980386013) (lf 16980386013)) (lf 3244303)) (node (node (lf 105014166282383) (lf 11543167020) (lf 105014166282383) (lf 105014166282383)) (node (lf 138551150149804) (lf 1022425978204897318) (lf 138551150149804) (lf 138551150149804)) (node (lf 9076870067985174806694) (lf 6936768493214165762080) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3293509))) (node (node (node (lf 581639) (lf 783713205641134110) (lf 581639) (lf 581639)) (node (lf 8560118009301034123428) (lf 117653516222518) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027366541) (lf 87970325725196) (lf 14027366541) (lf 14027366541)) (node (lf 132507057660081) (lf 108863462883376) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5435957263) (lf 16107044869) (lf 5435957263) (lf 5435957263)) (node (lf 131404458745999) (lf 139654083887216) (lf 131404458745999) (lf 131404458745999)) (node (lf 102762974726248130400632852) (lf 855762000834707470) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1108019664322756792) (lf 118760409858116) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 5973155865) (lf 1135020364117164060) (lf 5973155865) (lf 5973155865)) (node (lf 34638441930775) (lf 1022405086275698708) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332690018385) (lf 9932881940) (lf 53332690018385) (lf 53332690018385)) (lf 3490077)) (node (node (lf 123705863954585) (lf 963865983540707374) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015844126878) (lf 15235219512) (lf 105015844126878) (lf 105015844126878)) (node (lf 16175145129) (lf 846764697184600096) (lf 16175145129) (lf 16175145129)) (lf 3539285))) (node (node (node (lf 1384583) (lf 837765197128482862) (lf 1384583) (lf 1384583)) (node (lf 26941055082509) (lf 123157785346106) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784527) (lf 104463000387596) (lf 52232238784527) (lf 52232238784527)) (node (lf 679987) (lf 936849883871707192) (lf 679987) (lf 679987))) (node (node (lf 14027202705) (lf 131950455947348) (lf 14027202705) (lf 14027202705)) (node (lf 132503030849709) (lf 1080987063388209236) (lf 132503030849709) (lf 132503030849709)) (node (lf 118211661586583) (lf 9530228750) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104597409980) (lf 14496284760) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 1532063) (lf 8264925058224903012382) (lf 1532063) (lf 1532063)) (node (lf 94905178124558541550665770) (lf 1022420479572934678) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709823778976) (lf 91269531746326) (lf 123709823778976) (lf 123709823778976)) (lf 3309863)) (node (node (lf 1351717) (lf 7896134300734210031662) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 124807858077766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130857723248810) (lf 8560226086891635212320) (lf 130857723248810) (lf 130857723248810)) (lf 3490145)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 127004935774371) (lf 113261777895476) (lf 127004935774371) (lf 127004935774371)) (node (lf 8486466154191170060422) (lf 78074720927756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211023) (lf 127554355527716) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 131950455947318) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486564) (lf 123159127523406) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192777) (lf 7969669057857863204878) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007269) (lf 8117504244514963456060) (lf 2007269) (lf 2007269))) (node (node (lf 83572884127876) (lf 1135039056553410672) (lf 83572884127876) (lf 83572884127876)) (node (lf 12550824099) (lf 9372081019704308629600) (lf 12550824099) (lf 12550824099)) (node (lf 15101272217) (lf 7010510426915794632724) (lf 15101272217) (lf 15101272217)) (lf 3178761)) (node (node (lf 34636831121423) (lf 9371873817837565493278) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570810925) (lf 1022408385884373028) (lf 68723570810925) (lf 68723570810925)) (node (lf 57731273252903) (lf 118757322850326) (lf 57731273252903) (lf 57731273252903)) (lf 3309881))) (node (node (node (lf 7158066364012550996100) (lf 8926167047) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 1008908577555300406) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 7010438364923710062604) (lf 14564270279) (lf 14564270279)) (node (lf 17114718383) (lf 8560118009296671146032) (lf 17114718383) (lf 17114718383))) (node (node (lf 96217938927759) (lf 1106004) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015240155303) (lf 125359358771296) (lf 105015240155303) (lf 105015240155303)) (node (lf 5839167571) (lf 7010555459613533536270) (lf 5839167571) (lf 5839167571)) (node (lf 17114783959) (lf 114361960628286) (lf 17114783959) (lf 17114783959))) (node (node (lf 963857191877664902) (lf 139646432886812) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 103916265447573) (lf 1044959917515800588) (lf 103916265447573) (lf 103916265447573)) (node (lf 69825498701903) (lf 8117423157731438084116) (lf 69825498701903) (lf 69825498701903)) (lf 3195157)) (node (node (lf 105014031999119) (lf 123156845821996) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705591) (lf 1022418282294476848) (lf 69823216705591) (lf 69823216705591)) (node (lf 62129454243913) (lf 792721501656055840) (lf 62129454243913) (lf 62129454243913)) (lf 3227975))) (node (node (node (lf 1630343) (lf 927828393717252126) (lf 1630343) (lf 1630343)) (node (lf 3959808043) (lf 1008923970718318646) (lf 3959808043) (lf 3959808043)) (node (lf 14832672909) (lf 96766418878476) (lf 14832672909) (lf 14832672909)) (node (lf 8892402629997261095088) (lf 972874282844225584) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3288604689) (lf 16912523388) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651726) (lf 8855401038958056620110) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232775721031) (lf 882783598598979598) (lf 52232775721031) (lf 52232775721031)) (node (lf 1040507) (lf 972886377472131142) (lf 1040507) (lf 1040507))) (node (node (lf 14563877015) (lf 139646433132572) (lf 14563877015) (lf 14563877015)) (node (lf 93696104730988573316399126) (lf 1022418280415428628) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332555800609) (lf 6936696430122569564182) (lf 53332555800609) (lf 53332555800609)) (lf 3211553)) (node (node (lf 123156108132504) (lf 102266258800686) (lf 123156108132504) (lf 123156108132504)) (node (lf 139650795946142) (lf 12617277500) (lf 139650795946142) (lf 139650795946142)) (node (lf 892971) (lf 7969849211738563002400) (lf 892971) (lf 892971)) (lf 3178841))) (node (node (node (lf 1384581) (lf 95666437783598) (lf 1384581) (lf 1384581)) (node (lf 90673421238059478307651596) (lf 138550948364346) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364644900102929432590) (lf 972854491634925580) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2007251) (lf 12348801080) (lf 2007251) (lf 2007251))) (node (node (lf 10134659219) (lf 1035945570965700694) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833297) (lf 1144052852273938516) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108004270019068054) (lf 675621314274443284) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2089087)) (node (node (lf 18143888187405) (lf 1008893184392478750) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104751532957909034) (lf 124804636852246) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 843875) (lf 828744801116946454) (lf 843875) (lf 843875)) (lf 3408175)) (node (node (lf 88255274414891845003001860) (lf 1035923578652622894) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026930679425286276) (lf 124808529166416) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584194605) (lf 990879885260718112) (lf 7584194605) (lf 7584194605)) (lf 3457381)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 1035920284480454790) (lf 125356405981236) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4899528773) (lf 6493920523659648335884) (lf 4899528773) (lf 4899528773)) (node (lf 7449927727) (lf 96768163708966) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887652997286160605188) (lf 12483338298) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 8707709976289488437388) (lf 139651802185806) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101206735) (lf 6936696425724523053070) (lf 15101206735) (lf 15101206735)) (node (lf 16443547829) (lf 8117540273311982485564) (lf 16443547829) (lf 16443547829))) (node (node (lf 1237015) (lf 10603446300) (lf 1237015) (lf 1237015)) (node (lf 33538930286613) (lf 1022399588180606988) (lf 33538930286613) (lf 33538930286613)) (node (lf 1810525) (lf 792714904586289172) (lf 1810525) (lf 1810525)) (lf 3293449)) (node (node (lf 52228882882575) (lf 9371909846634584522782) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100906021045) (lf 1022425978070679588) (lf 139100906021045) (lf 139100906021045)) (node (lf 131407277777095) (lf 7305649331493499338784) (lf 131407277777095) (lf 131407277777095)) (lf 3473723))) (node (node (node (lf 565253) (lf 8925921308) (lf 565253) (lf 565253)) (node (lf 12416524455) (lf 15033172022) (lf 12416524455) (lf 12416524455)) (node (lf 15638012101) (lf 6493974566855176880140) (lf 15638012101) (lf 15638012101)) (node (lf 62129454063665) (lf 7674701315354766327856) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7600770206283894702214) (lf 15033475168) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131404458762415) (lf 139653010145376) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728707) (lf 828740403070435342) (lf 1728707) (lf 1728707)) (node (lf 16577667257) (lf 120959030493246) (lf 16577667257) (lf 16577667257))) (node (node (lf 2214797335) (lf 688156) (lf 2214797335) (lf 2214797335)) (node (lf 103915996881045) (lf 1022413881966198798) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232641437727) (lf 891794096388620308) (lf 52232641437727) (lf 52232641437727)) (lf 3326229)) (node (node (lf 18144022470673) (lf 138550008840236) (lf 18144022470673) (lf 18144022470673)) (node (lf 34638307647519) (lf 1022431476434206768) (lf 34638307647519) (lf 34638307647519)) (node (lf 15638257893) (lf 7969822190140798730272) (lf 15638257893) (lf 15638257893)) (lf 3178833))) (node (node (node (lf 335889) (lf 1134993976576671774) (lf 335889) (lf 335889)) (node (lf 11611234443) (lf 1080987063388209206) (lf 11611234443) (lf 11611234443)) (node (lf 120960239304844) (lf 7674692288364302270476) (lf 120960239304844) (lf 120960239304844)) (node (lf 974965) (lf 127555160834096) (lf 974965) (lf 974965))) (node (node (lf 10805715087) (lf 17046757502) (lf 10805715087) (lf 10805715087)) (node (lf 62125695688749) (lf 9298167932724164952142) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215151174) (lf 7969930266636251168782) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14020088513050675347548) (lf 127556637229126) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12416458905) (lf 1080987063388209180) (lf 12416458905) (lf 12416458905)) (node (lf 11511025036863824265240) (lf 1022438071625023508) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12986944728738600517664) (lf 8560009908611962896406) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3178789)) (node (node (lf 2617548835) (lf 11677630510) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 1044959920871243838) (lf 13356277955) (lf 13356277955)) (node (lf 614443) (lf 7305793446681575456800) (lf 614443) (lf 614443)) (lf 3293529))) (node (node (node (lf 1646737) (lf 1144009971790233646) (lf 1646737) (lf 1646737)) (node (lf 103915460059301) (lf 8855364999165921312826) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405666967695) (lf 127552744914956) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023603) (lf 7969849227131725791292) (lf 2023603) (lf 2023603))) (node (node (lf 1237139) (lf 1035951068658057312) (lf 1237139) (lf 1237139)) (node (lf 1080961229026328720) (lf 9371954913417183887446) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1777753) (lf 6789122476433113088020) (lf 1777753) (lf 1777753)) (lf 14093884496544365527102)) (node (node (lf 51129505521677) (lf 10603888670) (lf 51129505521677) (lf 51129505521677)) (node (lf 12685107371) (lf 1022413883174158368) (lf 12685107371) (lf 12685107371)) (node (lf 1859747) (lf 7674692293861860409366) (lf 1859747) (lf 1859747)) (lf 3260721)) (node (node (lf 99517413531813) (lf 8412724199592309817390) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217785703672605851654) (lf 15235481688) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177957) (lf 6936723459416915230756) (lf 16175177957) (lf 16175177957)) (lf 3457387))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 155653) (lf 155653)) (node (lf 8412526037914533249156) (lf 9372080992216517935150) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 5534662810227242549260) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941733) (lf 101166076067876) (lf 1941733) (lf 1941733))) (node (node (lf 1006739467) (lf 98961684070407) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577765) (lf 8412724206189379584058) (lf 130304007577765) (lf 130304007577765)) (node (lf 130855844044942) (lf 666610816484802574) (lf 130855844044942) (lf 130855844044942)) (node (lf 2007157) (lf 7969876248729490063420) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 1135032459349426276) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 8486529217773582450784) (lf 3959857203) (lf 3959857203)) (node (lf 12691792317210438467608) (lf 8117288049742616723476) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 17114710206)) (node (node (lf 51131384569869) (lf 131951999451166) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504365) (lf 1022425977802244128) (lf 33539064504365) (lf 33539064504365)) (node (lf 128108474179749) (lf 8117423158830949711894) (lf 128108474179749) (lf 128108474179749)) (lf 3424567))) (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (node (lf 3288670247) (lf 1008905279020630068) (lf 3288670247) (lf 3288670247)) (node (lf 5973286981) (lf 7674512144379207122956) (lf 5973286981) (lf 5973286981)) (node (lf 17114734831) (lf 7231979452087373643814) (lf 17114734831) (lf 17114734831))) (node (node (lf 1171471) (lf 1026922978548154426) (lf 1171471) (lf 1171471)) (node (lf 34637770711055) (lf 16912449620) (lf 34637770711055) (lf 34637770711055)) (node (lf 15101206729) (lf 720654012013346830) (lf 15101206729) (lf 15101206729)) (node (lf 7986798679) (lf 12617236540) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517546408279848181766) (lf 11543085084) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 103916265447603) (lf 1022418279878557708) (lf 103916265447603) (lf 103916265447603)) (node (lf 1843421) (lf 7010609506107596963860) (lf 1843421) (lf 1843421)) (lf 3293453)) (node (node (lf 10805829783) (lf 95669054717996) (lf 10805829783) (lf 10805829783)) (node (lf 138551150198964) (lf 1022420480646676518) (lf 138551150198964) (lf 138551150198964)) (node (lf 9076870068535266394310) (lf 7674593220167616217120) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3195205))) (node (node (node (lf 122887) (lf 1105948) (lf 122887) (lf 122887)) (node (lf 12416589993) (lf 963883575726948406) (lf 12416589993) (lf 12416589993)) (node (lf 5302214667) (lf 8117288045344570212364) (lf 5302214667) (lf 5302214667)) (node (lf 132507192074417) (lf 8560172052492199690288) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1140973581) (lf 15435874309) (lf 1140973581) (lf 1140973581)) (node (lf 105015105872015) (lf 138553901154406) (lf 105015105872015) (lf 105015105872015)) (node (lf 51132995510293) (lf 103363622961166) (lf 51132995510293) (lf 51132995510293)) (node (lf 135256306680024) (lf 108864805060676) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 5972893717) (lf 16107044892) (lf 5972893717) (lf 5972893717)) (node (lf 9002857884217955877012) (lf 124804099981326) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332690051161) (lf 118757188632596) (lf 53332690051161) (lf 53332690051161)) (lf 3293463)) (node (node (lf 10625756950164884652048) (lf 98967723868206) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 140200551866543) (lf 15235153968) (lf 140200551866543) (lf 140200551866543)) (node (lf 15638241481) (lf 7674692299359418548256) (lf 15638241481) (lf 15638241481)) (lf 3375445))) (node (node (node (lf 1106053) (lf 11543830572) (lf 1106053) (lf 1106053)) (node (lf 6862972516324592599178) (lf 113262180548666) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 103363488743436) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 855785090578890808) (lf 974899) (lf 974899))) (node (node (lf 14026940557) (lf 117656804573268) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914660876304) (lf 1080981565829988436) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804250415303) (lf 990869989656068110) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020088509751603462204) (lf 127557308317776) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1302675) (lf 94568603549726) (lf 1302675) (lf 1302675)) (node (lf 101716906541208) (lf 1022408384944848918) (lf 101716906541208) (lf 101716906541208)) (node (lf 123709823844560) (lf 7305649325995941199894) (lf 123709823844560) (lf 123709823844560)) (lf 3211559)) (node (node (lf 12013854883) (lf 131953073193006) (lf 12013854883) (lf 12013854883)) (node (lf 55531042021443) (lf 15235317828) (lf 55531042021443) (lf 55531042021443)) (node (lf 1958115) (lf 8560181050895361425440) (lf 1958115) (lf 1958115)) (lf 3375457)))) (node (node (node (node (lf 155659) (lf 3539315) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 1080962874132054068) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023109831) (lf 7674485122781442850828) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941677) (lf 114360215797796) (lf 1941677) (lf 1941677))) (node (node (lf 1171595) (lf 1089590) (lf 1171595) (lf 1171595)) (node (lf 103915460010125) (lf 9298239979323086733370) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843434569) (lf 6936651389728249266190) (lf 62127843434569) (lf 62127843434569)) (node (lf 7852564565) (lf 8117459208518689669180) (lf 7852564565) (lf 7852564565))) (node (node (lf 83418980732527781374738436) (lf 1135033558861054054) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550840499) (lf 9298194964217533874272) (lf 12550840499) (lf 12550840499)) (node (lf 14564384969) (lf 7231862348601457147924) (lf 14564384969) (lf 14564384969)) (lf 3514795)) (node (node (lf 18144022421519) (lf 7896134291938117009438) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570860077) (lf 124805307940896) (lf 68723570860077) (lf 68723570860077)) (node (lf 9003056068993060733092) (lf 108861718052886) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211577))) (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (node (lf 3825541157) (lf 9371981916323250487348) (lf 3825541157) (lf 3825541157)) (node (lf 7047159881) (lf 8559955859918876213260) (lf 7047159881) (lf 7047159881)) (node (lf 16040911055) (lf 104464745218086) (lf 16040911055) (lf 16040911055))) (node (node (lf 81605370723237347941498886) (lf 13825531982) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318524510375) (lf 131955757547606) (lf 97318524510375) (lf 97318524510375)) (node (lf 16174948497) (lf 7305658328797149446158) (lf 16174948497) (lf 16174948497)) (node (lf 2023655) (lf 108864402407486) (lf 2023655) (lf 2023655))) (node (node (lf 711652314142883974) (lf 12080021532) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 103915996995733) (lf 1022431474018287628) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332690001999) (lf 846758100114833428) (lf 53332690001999) (lf 53332690001999)) (lf 3260687)) (node (node (lf 10671546511) (lf 102266124582956) (lf 10671546511) (lf 10671546511)) (node (lf 1564735) (lf 1022431475763118118) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 7010555469509138186272) (lf 1908841) (lf 1908841)) (lf 3342661))) (node (node (node (lf 1171591) (lf 837756401169678366) (lf 1171591) (lf 1171591)) (node (lf 1400875) (lf 123151745450038) (lf 1400875) (lf 1400875)) (node (lf 15906611409) (lf 90169349013516) (lf 15906611409) (lf 15906611409)) (node (lf 132506789224625) (lf 7969930285327948841008) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214731789) (lf 16107217008) (lf 2214731789) (lf 2214731789)) (node (lf 7010555477762724118670) (lf 139654889193596) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 102762974726246480931749908) (lf 104463134605326) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 135255501242552) (lf 13154107460) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 10268893333) (lf 1144027563506122780) (lf 10268893333) (lf 10268893333)) (node (lf 31339772698647) (lf 1022407285298987028) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332690018337) (lf 127553281785876) (lf 53332690018337) (lf 53332690018337)) (lf 3522845)) (node (node (lf 123705863954577) (lf 1008901980485500974) (lf 123705863954577) (lf 123705863954577)) (node (lf 139650796044462) (lf 1022421581634715708) (lf 139650796044462) (lf 139650796044462)) (node (lf 8855486620552901755048) (lf 8560136014899087638560) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408215))) (node (node (node (lf 1646727) (lf 11678031918) (lf 1646727) (lf 1646727)) (node (lf 33538393350157) (lf 125356808634426) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232104534087) (lf 107761535320076) (lf 52232104534087) (lf 52232104534087)) (node (lf 111830139851395718072385586) (lf 114361557975096) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7674638256168252850316) (lf 138547525812308) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 132503030849705) (lf 1135030259721961556) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804116066455) (lf 127552879132686) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104597278908) (lf 14764720220) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 1532051) (lf 98966650126366) (lf 1532051) (lf 1532051)) (node (lf 11585104751533025091634) (lf 1022425977131155478) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123709555343520) (lf 7010555464011580047382) (lf 123709555343520) (lf 123709555343520)) (lf 3375405)) (node (node (lf 55528894341157) (lf 8265069182209072152622) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940565910847266820) (lf 1044959921408114758) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1941613) (lf 114359947362336) (lf 1941613) (lf 1941613)) (lf 3514795)))) (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 127005338427555) (lf 12080283700) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466157489772093574) (lf 5903624713299868942348) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7584210991) (lf 6789194543922755797030) (lf 7584210991) (lf 7584210991))) (node (node (lf 80999653353768227677749252) (lf 139646903238710) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 126457662455886) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396644407632502259728) (lf 82472901722126) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007221) (lf 936852082894962748) (lf 2007221) (lf 2007221))) (node (node (lf 810731505810817156) (lf 1144046255808168048) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 837768498751226002) (lf 9298194966416557129828) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1008925627905540248) (lf 91269397528596) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3211529)) (node (node (lf 52229017165839) (lf 1008893184392724510) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570810909) (lf 1022413883442593828) (lf 68723570810909) (lf 68723570810909)) (node (lf 108203214782563847118798918) (lf 120956346138646) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359035))) (node (node (node (lf 106501) (lf 95666437472284) (lf 106501) (lf 106501)) (node (lf 7046897705) (lf 13825065014) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 675616916227932172) (lf 15638012103) (lf 15638012103)) (node (lf 16040714415) (lf 101166881374256) (lf 16040714415) (lf 16040714415))) (node (node (lf 113810124972175) (lf 14362001413) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318524477583) (lf 126458870415456) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761491) (lf 7674638246268285353998) (lf 1761491) (lf 1761491)) (node (lf 16577781975) (lf 972881979425620030) (lf 16577781975) (lf 16577781975))) (node (node (lf 963857191810515078) (lf 12482723868) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101716973625493) (lf 15234859020) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332689936415) (lf 855765299369590804) (lf 53332689936415) (lf 53332689936415)) (lf 3227925)) (node (node (lf 855771900802154638) (lf 125355869110316) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 34638576082975) (lf 1022420481317765168) (lf 34638576082975) (lf 34638576082975)) (node (lf 62129454243881) (lf 96767761055776) (lf 62129454243881) (lf 62129454243881)) (lf 3260743))) (node (node (node (lf 204807) (lf 86870478979102) (lf 204807) (lf 204807)) (node (lf 11745468587) (lf 1035945568885194806) (lf 11745468587) (lf 11745468587)) (node (lf 15906414733) (lf 6936804511016068513804) (lf 15906414733) (lf 15906414733)) (node (lf 1085498367919390896) (lf 118759067680816) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5436088337) (lf 16912539772) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715618958) (lf 9298122896727891165262) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232775720983) (lf 107761669537806) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007675) (lf 118760544075846) (lf 1007675) (lf 1007675))) (node (node (lf 10805780629) (lf 1080981565829988380) (lf 10805780629) (lf 10805780629)) (node (lf 1515577) (lf 1022420479438716948) (lf 1515577) (lf 1515577)) (node (lf 53332555735073) (lf 7010483406417541988374) (lf 53332555735073) (lf 53332555735073)) (lf 3244321)) (node (node (lf 123156108132496) (lf 837765193840148526) (lf 123156108132496) (lf 123156108132496)) (node (lf 1144019321196232862) (lf 15235252284) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 909411) (lf 8117423164328507850784) (lf 909411) (lf 909411)) (lf 3211609))) (node (node (node (lf 1646725) (lf 95666572001326) (lf 1646725) (lf 1646725)) (node (lf 97318390292645) (lf 139650460008506) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644899552838074382) (lf 118756651761676) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007219) (lf 127555697705016) (lf 2007219) (lf 2007219))) (node (node (lf 1220755) (lf 1135024762902249558) (lf 1220755) (lf 1220755)) (node (lf 797232803100295312) (lf 8412724221582542372950) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9076770979996205891734) (lf 82473304375316) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14093884496544902529118)) (node (node (lf 33537319477269) (lf 102265185058846) (lf 33537319477269) (lf 33537319477269)) (node (lf 12819341499) (lf 15234940950) (lf 12819341499) (lf 12819341499)) (node (lf 1876195) (lf 101165136543766) (lf 1876195) (lf 1876195)) (lf 3457327)) (node (node (lf 99517413499043) (lf 1144009971320127534) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 1044959922079203408) (lf 1630279) (lf 1630279)) (node (lf 8389501029) (lf 120957017227296) (lf 8389501029) (lf 8389501029)) (lf 3408231)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 1035923583082487942) (lf 126455917625396) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5436416071) (lf 6789068428839538032652) (lf 5436416071) (lf 5436416071)) (node (lf 8523735119) (lf 7010591501604692099110) (lf 8523735119) (lf 8523735119))) (node (node (lf 9731940491) (lf 12483354682) (lf 9731940491) (lf 9731940491)) (node (lf 1433647) (lf 14362001492) (lf 1433647) (lf 1433647)) (node (lf 16174948559) (lf 7010483402019495477262) (lf 16174948559) (lf 16174948559)) (node (lf 2023543) (lf 972880879913992252) (lf 2023543) (lf 2023543))) (node (node (lf 47832447049751) (lf 927828389891653660) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339638464533) (lf 1022405085738827788) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725987057749) (lf 96766955749396) (lf 68725987057749) (lf 68725987057749)) (lf 3326217)) (node (node (lf 52231030431767) (lf 8855446048566051340318) (lf 52231030431767) (lf 52231030431767)) (node (lf 139100906021037) (lf 1022431475628900388) (lf 139100906021037) (lf 139100906021037)) (node (lf 131407277777063) (lf 7969732118148251156512) (lf 131407277777063) (lf 131407277777063)) (lf 3522875))) (node (node (node (lf 1155205) (lf 9060139036) (lf 1155205) (lf 1155205)) (node (lf 15637749927) (lf 15435874358) (lf 15637749927) (lf 15637749927)) (node (lf 14564335817) (lf 6789122472035066576908) (lf 14564335817) (lf 14564335817)) (node (lf 13577312605488510992464) (lf 7969849220534656024624) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7600842263877932630150) (lf 15033171975) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403519221903) (lf 131956697071716) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728659) (lf 101164599672846) (lf 1728659) (lf 1728659)) (node (lf 16443580633) (lf 12751454270) (lf 16443580633) (lf 16443580633))) (node (node (lf 3825410071) (lf 14362001436) (lf 3825410071) (lf 3825410071)) (node (lf 6936804533563976614036) (lf 1022420479036063758) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 69825364418591) (lf 108861583835156) (lf 69825364418591) (lf 69825364418591)) (lf 3162391)) (node (node (lf 53328528793629) (lf 139649520484396) (lf 53328528793629) (lf 53328528793629)) (node (lf 69823216672815) (lf 1022435874480783408) (lf 69823216672815) (lf 69823216672815)) (node (lf 16175145191) (lf 828750298675085344) (lf 16175145191) (lf 16175145191)) (lf 3211601))) (node (node (node (lf 598033) (lf 1144001175697211422) (lf 598033) (lf 598033)) (node (lf 11745452195) (lf 1135030259721961526) (lf 11745452195) (lf 11745452195)) (node (lf 129756332327052) (lf 7969840193544191967244) (lf 129756332327052) (lf 129756332327052)) (node (lf 958563) (lf 8560136028093227171896) (lf 958563) (lf 958563))) (node (node (lf 11879456911) (lf 113258758045774) (lf 11879456911) (lf 11879456911)) (node (lf 62125695688745) (lf 9371954909019137376334) (lf 62125695688745) (lf 62125695688745)) (node (lf 103367511432038939215151126) (lf 936826794127523854) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020088513050675347516) (lf 972891875030270032) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14563942553) (lf 1144037459110920220) (lf 14563942553) (lf 14563942553)) (node (lf 1405154423445192728) (lf 124804502634516) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 123709890961617) (lf 87970996813846) (lf 123709890961617) (lf 123709890961617)) (lf 3195173)) (node (node (lf 11208532131) (lf 117659421818926) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 15235268670) (lf 14161584323) (lf 14161584323)) (node (lf 109412288176133264657432618) (lf 7674728328156437577760) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3342681))) (node (node (node (lf 1384601) (lf 1144009971924451374) (lf 1384601) (lf 1384601)) (node (lf 95119232770189) (lf 963872580610719802) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532684431) (lf 5903624714399380570126) (lf 131405532684431) (lf 131405532684431)) (node (lf 1859795) (lf 8117423179721670639676) (lf 1859795) (lf 1859795))) (node (node (lf 12013723795) (lf 1080987064797626464) (lf 12013723795) (lf 12013723795)) (node (lf 1080961229026295952) (lf 8486529212276024311894) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 53332287348821) (lf 6936696429023057936404) (lf 53332287348821) (lf 53332287348821)) (lf 115457101795695841518534718)) (node (node (lf 51131384602653) (lf 117658348077086) (lf 51131384602653) (lf 51131384602653)) (node (lf 12819325107) (lf 1022418281220735008) (lf 12819325107) (lf 12819325107)) (node (lf 1876069) (lf 846759199626461206) (lf 1876069) (lf 1876069)) (lf 3309873)) (node (node (lf 125905692598437) (lf 8855446057362144362542) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821732469624815622) (lf 15235514460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980517101) (lf 7010510435711887654948) (lf 16980517101) (lf 16980517101)) (lf 3285391))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 90119) (lf 90119)) (node (lf 8412526040113556504708) (lf 837768490630168628) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118211393151171) (lf 5903597691702104670220) (lf 118211393151171) (lf 118211393151171)) (node (lf 15906676909) (lf 103365099356196) (lf 15906676909) (lf 15906676909))) (node (node (lf 9597722763) (lf 1026919677798285319) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511117) (lf 8855446063959214129210) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071971074416623758) (lf 81373390077966) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8389566565) (lf 107764756545596) (lf 8389566565) (lf 8389566565))) (node (node (lf 46731190542357) (lf 1135032459483644004) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959873587) (lf 8855464099248444571744) (lf 3959873587) (lf 3959873587)) (node (lf 12691792317210304249880) (lf 720657310548230164) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 140204243271870)) (node (node (lf 10478164998020239958036) (lf 138549069316126) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 33539064504349) (lf 1022431475360464928) (lf 33539064504349) (lf 33539064504349)) (node (lf 9003074085041039229124) (lf 855766398881218582) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3473719))) (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 3825541159) (lf 8855446060660679245876) (lf 3825541159) (lf 3825541159)) (node (lf 7047028805) (lf 7969660049559096819724) (lf 7047028805) (lf 7047028805)) (node (lf 16175194319) (lf 7674701309857208188966) (lf 16175194319) (lf 16175194319))) (node (node (lf 43433863667727) (lf 1080966174210916410) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957943850287122169894) (lf 17046683732) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16174948553) (lf 87970459942926) (lf 16174948553) (lf 16174948553)) (node (lf 7986798647) (lf 127555966140476) (lf 7986798647) (lf 7986798647))) (node (node (lf 118207768879251) (lf 94563637493788) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973740197) (lf 1022420478901846028) (lf 101716973740197) (lf 101716973740197)) (node (lf 16980386013) (lf 7674692292762348781588) (lf 16980386013) (lf 16980386013)) (lf 3162383)) (node (node (lf 10805829775) (lf 783720898799976492) (lf 10805829775) (lf 10805829775)) (node (lf 138551150198956) (lf 1022421580158320678) (lf 138551150198956) (lf 138551150198956)) (node (lf 9076870068535266394278) (lf 91270202834976) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227973))) (node (node (node (lf 188423) (lf 117656804573212) (lf 188423) (lf 188423)) (node (lf 15637815465) (lf 1008919572671742006) (lf 15637815465) (lf 15637815465)) (node (lf 14832771269) (lf 720652912501719052) (lf 14832771269) (lf 14832771269)) (node (lf 132507191877809) (lf 107763951239216) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214731791) (lf 15436128358) (lf 2214731791) (lf 2214731791)) (node (lf 131404458746023) (lf 139653412798566) (lf 131404458746023) (lf 131404458746023)) (node (lf 102762974726248130400632900) (lf 7674701296663068655630) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 135256306679992) (lf 936856480941473860) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 3825475609) (lf 16912449564) (lf 3825475609) (lf 3825475609)) (node (lf 9002857885867424645268) (lf 1044959917650018318) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332690051153) (lf 990873288190951444) (lf 53332690051153) (lf 53332690051153)) (lf 3326231)) (node (node (lf 10625756950164884619280) (lf 810743596075876398) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 140200551866527) (lf 1022420481854636088) (lf 140200551866527) (lf 140200551866527)) (node (lf 15638241449) (lf 7969840204539308245024) (lf 15638241449) (lf 15638241449)) (lf 3391829))) (node (node (node (lf 1187975) (lf 95666437537838) (lf 1187975) (lf 1187975)) (node (lf 1417261) (lf 12482936890) (lf 1417261) (lf 1417261)) (node (lf 52232238784583) (lf 8117423153333391573004) (lf 52232238784583) (lf 52232238784583)) (node (lf 1007667) (lf 104465953177656) (lf 1007667) (lf 1007667))) (node (node (lf 11879587985) (lf 125353251864660) (lf 11879587985) (lf 11879587985)) (node (lf 97318524526761) (lf 1026943867054456916) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311441649815) (lf 8560280120191559106574) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664395965) (lf 990910671586295896) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550660235) (lf 95668115193886) (lf 12550660235) (lf 12550660235)) (node (lf 1531963) (lf 1022413882503069718) (lf 1531963) (lf 1531963)) (node (lf 1013430876934635680) (lf 90170020102166) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3227943)) (node (node (lf 12013887651) (lf 138550143057966) (lf 12013887651) (lf 12013887651)) (node (lf 11953868501719538221060) (lf 1022431477910601798) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1958059) (lf 108862389141536) (lf 1958059) (lf 1958059)) (lf 3408225)))) (node (node (node (node (lf 286731) (lf 3252619) (lf 286731) (lf 286731)) (node (lf 88858040197222780681601030) (lf 102266661453876) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7896134315035445444742) (lf 8117206980551277395980) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584211047) (lf 118758262374436) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476787339) (lf 1105974) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 13825114190) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192783) (lf 7010438366023221690382) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852433461) (lf 891816086621175868) (lf 7852433461) (lf 7852433461))) (node (node (lf 83418980840614172431630340) (lf 1144040758250029158) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12148170915) (lf 9298240000213807661152) (lf 12148170915) (lf 12148170915)) (node (lf 14564384921) (lf 8117306064141126238228) (lf 14564384921) (lf 14564384921)) (lf 3547567)) (node (node (lf 34636831121431) (lf 8265069173412979130398) (lf 34636831121431) (lf 34636831121431)) (node (lf 68723570860061) (lf 1044959918857977888) (lf 68723570860061) (lf 68723570860061)) (node (lf 9003074083391570215076) (lf 114359276273686) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227961))) (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 9298239976024551850036) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 81373255860236) (lf 13490512069) (lf 13490512069)) (node (lf 16040911023) (lf 114360350015526) (lf 16040911023) (lf 16040911023))) (node (node (lf 81605370723245044590043142) (lf 688133) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 105015240155307) (lf 138552827412566) (lf 105015240155307) (lf 105015240155307)) (node (lf 8855446076609906933904) (lf 8117315068041846112270) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023639) (lf 7969930293024530235454) (lf 2023639) (lf 2023639))) (node (node (lf 7895918115861830975622) (lf 1008905279020367900) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 99517816152213) (lf 1022438071088152588) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825498701911) (lf 8560136008302017871892) (lf 69825498701911) (lf 69825498701911)) (lf 3293455)) (node (node (lf 12819095703) (lf 11543412780) (lf 12819095703) (lf 12819095703)) (node (lf 34638576148527) (lf 1044959919260631078) (lf 34638576148527) (lf 34638576148527)) (node (lf 62129454243941) (lf 7674638256163890004000) (lf 62129454243941) (lf 62129454243941)) (lf 3162439))) (node (node (node (lf 1237127) (lf 10604290078) (lf 1237127) (lf 1237127)) (node (lf 3154485291) (lf 126450682986550) (lf 3154485291) (lf 3154485291)) (node (lf 14832771213) (lf 6936768482219049484300) (lf 14832771213) (lf 14832771213)) (node (lf 1085498367919587536) (lf 936845485825196080) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3288473613) (lf 16107233392) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 963883575726997582) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726248130400518164) (lf 7305793436785970806798) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 134155989614776) (lf 127556503011396) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 10805780631) (lf 123151745450012) (lf 10805780631) (lf 10805780631)) (node (lf 34638307581975) (lf 1022408384810631188) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332689952801) (lf 6493974572352735019030) (lf 53332689952801) (lf 53332689952801)) (lf 3408159)) (node (node (lf 88521290481808) (lf 1135002771930923054) (lf 88521290481808) (lf 88521290481808)) (node (lf 139650796044446) (lf 1022431477239513148) (lf 139650796044446) (lf 139650796044446)) (node (lf 909421) (lf 103364830920736) (lf 909421) (lf 909421)) (lf 3424599))) (node (node (node (lf 1187973) (lf 11678048302) (lf 1187973) (lf 1187973)) (node (lf 33538124849165) (lf 126456320278586) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232104501263) (lf 108861046964236) (lf 52232104501263) (lf 52232104501263)) (node (lf 2023669) (lf 972878680890736696) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 139647037456468) (lf 1204243) (lf 1204243)) (node (lf 132503030849681) (lf 1144037459110920276) (lf 132503030849681) (lf 132503030849681)) (node (lf 1108004270019068102) (lf 5903633724897170210836) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 139104060407996) (lf 127558113624156) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 1532043) (lf 7600869293167915466782) (lf 1532043) (lf 1532043)) (node (lf 11585104751533025091626) (lf 1022431474689376278) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 1013430876934635680) (lf 96767089967126) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3457325)) (node (node (lf 88253503491431971867082756) (lf 9371873826633658515502) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369543875) (lf 15235334214) (lf 15369543875) (lf 15369543875)) (node (lf 7584194661) (lf 972865486751203360) (lf 7584194661) (lf 7584194661)) (lf 3391845)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 783718705347707014) (lf 117659824472116) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8486466157489704943750) (lf 6051198665889813790732) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8523735143) (lf 792724800190939174) (lf 8523735143) (lf 8523735143))) (node (node (lf 9887580933094851559428) (lf 139647037456438) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8707709976289488486540) (lf 131955220676686) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553901350691461298454544) (lf 6493974567954688507918) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16980549861) (lf 8560226102284798001212) (lf 16980549861) (lf 16980549861))) (node (node (lf 98966046916740) (lf 1144052852877934716) (lf 98966046916740) (lf 98966046916740)) (node (lf 1482805) (lf 1022395190134030348) (lf 1482805) (lf 1482805)) (node (lf 1810643) (lf 6936768486617095995412) (lf 1810643) (lf 1810643)) (lf 3227913)) (node (node (lf 52231030448159) (lf 8265105202209998159902) (lf 52231030448159) (lf 52231030448159)) (node (lf 68723570745373) (lf 1022418281489170468) (lf 68723570745373) (lf 68723570745373)) (node (lf 108203214782563847118798886) (lf 10067099670) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391803))) (node (node (node (lf 172037) (lf 95666571690012) (lf 172037) (lf 172037)) (node (lf 11342766245) (lf 688182) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 82472767504396) (lf 14027399365) (lf 14027399365)) (node (lf 9372026984762097385646) (lf 846773493277622320) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 113811198828687) (lf 14362386518) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403519221927) (lf 131956428636256) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134467) (lf 792711606051405838) (lf 14430134467) (lf 14430134467)) (node (lf 16577798361) (lf 118760007204926) (lf 16577798361) (lf 16577798361))) (node (node (lf 1253401) (lf 927843783054671900) (lf 1253401) (lf 1253401)) (node (lf 134702591025317) (lf 1022399588314824718) (lf 134702591025317) (lf 134702591025317)) (node (lf 69825498701855) (lf 104463537258516) (lf 69825498701855) (lf 69825498701855)) (lf 3277077)) (node (node (lf 1318945) (lf 126455380754476) (lf 1318945) (lf 1318945)) (node (lf 69823216705583) (lf 1022424879364341808) (lf 69823216705583) (lf 69823216705583)) (node (lf 62129454227529) (lf 6936804522011184791584) (lf 62129454227529) (lf 62129454227529)) (lf 3342663))) (node (node (node (lf 598023) (lf 963857190736281630) (lf 598023) (lf 598023)) (node (lf 11611234467) (lf 1080981565829988406) (lf 11611234467) (lf 11611234467)) (node (lf 15906611341) (lf 101164465455116) (lf 15906611341) (lf 15906611341)) (node (lf 1085498367650955440) (lf 120958090969136) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5436219409) (lf 17046683653) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959233624260750) (lf 9371909873022863589454) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106488855) (lf 8117459183229922230286) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072701) (lf 120959567364166) (lf 2072701) (lf 2072701))) (node (node (lf 12416393365) (lf 1144031961552699420) (lf 12416393365) (lf 12416393365)) (node (lf 31339772813353) (lf 1022421578950361108) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287299617) (lf 7969714098252183502870) (lf 53332287299617) (lf 53332287299617)) (lf 3277089)) (node (node (lf 1008894837821472912) (lf 8264979110216524578862) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1597507) (lf 12617474108) (lf 1597507) (lf 1597507)) (node (lf 909355) (lf 855771896439357472) (lf 909355) (lf 909355)) (lf 3227993))) (node (node (node (lf 1253521) (lf 963865986829303854) (lf 1253521) (lf 1253521)) (node (lf 103915728511147) (lf 7896134307331279798330) (lf 103915728511147) (lf 103915728511147)) (node (lf 131405666967751) (lf 120955675049996) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023651) (lf 7231979464182001549372) (lf 2023651) (lf 2023651))) (node (node (lf 12013707411) (lf 1144031962157006934) (lf 12013707411) (lf 12013707411)) (node (lf 1080961229026328744) (lf 8855446079352376918102) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1108004270018969750) (lf 6125039689778361270292) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 14093884496544902529086)) (node (node (lf 51129505521685) (lf 8264979101420431556638) (lf 51129505521685) (lf 51129505521685)) (node (lf 103916399648939) (lf 1022407286104293408) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892579) (lf 7010609507207108591638) (lf 1892579) (lf 1892579)) (lf 3522863)) (node (node (lf 125905692565667) (lf 8855401021365870575662) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687948871) (lf 15235416144) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693613) (lf 10738188320) (lf 7315693613) (lf 7315693613)) (lf 3424615)))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 131953475846196) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973286983) (lf 6936642381429482881036) (lf 5973286983) (lf 5973286983)) (node (lf 8523735087) (lf 8560118003799113007142) (lf 8523735087) (lf 8523735087))) (node (node (lf 11610988683) (lf 927843786880041018) (lf 11610988683) (lf 11610988683)) (node (lf 34637904994343) (lf 15033172052) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027448465) (lf 7674566188674247294990) (lf 14027448465) (lf 14027448465)) (node (lf 8523800679) (lf 118759872987196) (lf 8523800679) (lf 8523800679))) (node (node (lf 84022336846697872777953286) (lf 1008893184392282140) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33538661720085) (lf 1022407284762116108) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332555767837) (lf 6936804515414115024916) (lf 53332555767837) (lf 53332555767837)) (lf 3195149)) (node (node (lf 52231030431759) (lf 9298167906335885885470) (lf 52231030431759) (lf 52231030431759)) (node (lf 139100905971885) (lf 15235055652) (lf 139100905971885) (lf 139100905971885)) (node (lf 128108608413863) (lf 90170691190816) (lf 128108608413863) (lf 128108608413863)) (lf 3350935))) (node (node (node (lf 1220741) (lf 229381) (lf 1220741) (lf 1220741)) (node (lf 11879653541) (lf 16107044918) (lf 11879653541) (lf 11879653541)) (node (lf 15638077641) (lf 6936696424625011425292) (lf 15638077641) (lf 15638077641)) (node (lf 13577312605488510992432) (lf 855780692532379696) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7600842271574581174406) (lf 15033491552) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015105904807) (lf 138553766936676) (lf 105015105904807) (lf 105015105904807)) (node (lf 51133264076869) (lf 7674692289463813898254) (lf 51133264076869) (lf 51133264076869)) (node (lf 16443580601) (lf 127556100358206) (lf 16443580601) (lf 16443580601))) (node (node (lf 5972893719) (lf 15033171996) (lf 5972893719) (lf 5972893719)) (node (lf 9002857885867424759972) (lf 1022425976594284558) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825364353055) (lf 936830092662407188) (lf 69825364353055) (lf 69825364353055)) (lf 3211543)) (node (node (lf 10625473221738958618640) (lf 1008900880974118956) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 69823216672799) (lf 1022438073504071728) (lf 69823216672799) (lf 69823216672799)) (node (lf 15638257865) (lf 8560118000500578123808) (lf 15638257865) (lf 15638257865)) (lf 3244369))) (node (node (node (lf 598041) (lf 1144001175831429150) (lf 598041) (lf 598041)) (node (lf 12550791339) (lf 1144037459110920246) (lf 12550791339) (lf 12550791339)) (node (lf 129757137731724) (lf 8117414146134136815628) (lf 129757137731724) (lf 129757137731724)) (node (lf 958547) (lf 103366441533496) (lf 958547) (lf 958547))) (node (node (lf 14026940559) (lf 963883579015348302) (lf 14026940559) (lf 14026940559)) (node (lf 62125695672361) (lf 9371981930616901648462) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038389123694614) (lf 114358739402766) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14020088513050675216444) (lf 118761215164496) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14564139161) (lf 1080989262411497500) (lf 14564139161) (lf 14564139161)) (node (lf 1405154423310975000) (lf 15234924564) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 123709890961569) (lf 6125057705276382412822) (lf 123709890961569) (lf 123709890961569)) (lf 3260709)) (node (node (lf 11476967587) (lf 123156980039726) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 1022425980218163268) (lf 14161600707) (lf 14161600707)) (node (lf 1958125) (lf 8560172043696106668064) (lf 1958125) (lf 1958125)) (lf 3162463))) (node (node (node (lf 1646745) (lf 12080021509) (lf 1646745) (lf 1646745)) (node (lf 103915460059277) (lf 1008908577555513402) (lf 103915460059277) (lf 103915460059277)) (node (lf 130855844044998) (lf 6493920524759159963662) (lf 130855844044998) (lf 130855844044998)) (node (lf 1859763) (lf 855787289602146364) (lf 1859763) (lf 1859763))) (node (node (lf 14161207443) (lf 1080987064931844192) (lf 14161207443) (lf 14161207443)) (node (lf 1080961228892078224) (lf 8855464093750886432854) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 53332287332425) (lf 7010483405318030360596) (lf 53332287332425) (lf 53332287332425)) (lf 17114775790)) (node (node (lf 33537050976269) (lf 123155906297886) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819325099) (lf 1022420480244023328) (lf 12819325099) (lf 12819325099)) (node (lf 57731139018789) (lf 103364159832086) (lf 57731139018789) (lf 57731139018789)) (lf 3375413)) (node (node (lf 125906229502117) (lf 9298167915131978907694) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768226848774) (lf 1859678) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1974509) (lf 91270471270436) (lf 1974509) (lf 1974509)) (lf 3375473))))) (node (node (node (node (node (lf 155655) (lf 3359091) (lf 155655) (lf 155655)) (node (lf 8412526040113757855876) (lf 12080037940) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127007486173379) (lf 6493893502061884063756) (lf 127007486173379) (lf 127007486173379)) (node (lf 2072813) (lf 104464611000356) (lf 2072813) (lf 2072813))) (node (node (lf 1155211) (lf 1144013269854748677) (lf 1155211) (lf 1155211)) (node (lf 130304812916909) (lf 9298167921729048674362) (lf 130304812916909) (lf 130304812916909)) (node (lf 130855776862350) (lf 6124994650483552600078) (lf 130855776862350) (lf 130855776862350)) (node (lf 8389566549) (lf 7674737350748855124028) (lf 8389566549) (lf 8389566549))) (node (node (lf 46732801187861) (lf 1144039658604183652) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959840803) (lf 9298185957018279116896) (lf 3959840803) (lf 3959840803)) (node (lf 123709622509769) (lf 8560009907512451268628) (lf 123709622509769) (lf 123709622509769)) (lf 3195139)) (node (node (lf 10478164998020038557708) (lf 139648580960286) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 68723570860085) (lf 1022435873407041568) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003074085041039229092) (lf 104463671476246) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3522871))) (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 7046766631) (lf 9298167918430513791028) (lf 7046766631) (lf 7046766631)) (node (lf 5973352521) (lf 8117234002149041668108) (lf 5973352521) (lf 5973352521)) (node (lf 16175194287) (lf 7969849215037097885734) (lf 16175194287) (lf 16175194287))) (node (node (lf 81604190059559036492267526) (lf 1144016568994218042) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91277957943850287122169870) (lf 123159664394326) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16175079633) (lf 90169483231246) (lf 16175079633) (lf 16175079633)) (node (lf 7986667575) (lf 882809986878046270) (lf 7986667575) (lf 7986667575))) (node (node (lf 118208171548823) (lf 11677319196) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716973740181) (lf 1022421578413490188) (lf 101716973740181) (lf 101716973740181)) (node (lf 2072797) (lf 7969840197942238478356) (lf 2072797) (lf 2072797)) (lf 3211535)) (node (node (lf 12819112095) (lf 98967589650476) (lf 12819112095) (lf 12819112095)) (node (lf 1135011022429913260) (lf 1022424878693253158) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8781695141208057757862) (lf 6789194540624220913696) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3260741))) (node (node (node (lf 319495) (lf 126452897726492) (lf 319495) (lf 319495)) (node (lf 15637881001) (lf 1080977167783411766) (lf 15637881001) (lf 15637881001)) (node (lf 15906513093) (lf 8560009903114404757516) (lf 15906513093) (lf 15906513093)) (node (lf 132507057856721) (lf 8560181059691454447664) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3288473615) (lf 15436144742) (lf 3288473615) (lf 3288473615)) (node (lf 131403384938639) (lf 138554572243056) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762089264516544363790356) (lf 7969849201842958352398) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 135256306548920) (lf 114362363281476) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 5972959257) (lf 17046683676) (lf 5972959257) (lf 5972959257)) (node (lf 34638441930791) (lf 15234875406) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332690051105) (lf 120956211920916) (lf 53332690051105) (lf 53332690051105)) (lf 3391773)) (node (node (lf 10625756950164750401552) (lf 11677384750) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 140200551768223) (lf 1022431476971077688) (lf 140200551768223) (lf 140200551768223)) (node (lf 16175145161) (lf 8117414157129253093408) (lf 16175145161) (lf 16175145161)) (lf 3424597))) (node (node (node (lf 1253511) (lf 95666571755566) (lf 1253511) (lf 1253511)) (node (lf 33538393350181) (lf 117660227125306) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523106831) (lf 855760901323079692) (lf 44535523106831) (lf 44535523106831)) (node (lf 811059) (lf 7969930289725995352120) (lf 811059) (lf 811059))) (node (node (lf 14027071633) (lf 125351037140999) (lf 14027071633) (lf 14027071633)) (node (lf 97318524526737) (lf 1035951066443415636) (lf 97318524526737) (lf 97318524526737)) (node (lf 135804250415255) (lf 120955809267726) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104597410012) (lf 120960775323736) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 1302667) (lf 7600842271570151194654) (lf 1302667) (lf 1302667)) (node (lf 34638576115755) (lf 1022418280549646358) (lf 34638576115755) (lf 34638576115755)) (node (lf 123709823844512) (lf 7305658333195195957270) (lf 123709823844512) (lf 123709823844512)) (lf 3260711)) (node (node (lf 8338730055520019054755) (lf 139649654702126) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940559313576148996) (lf 1022435875957178438) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1859755) (lf 936836689732173856) (lf 1859755) (lf 1859755)) (lf 3440993)))) (node (node (node (node (lf 548875) (lf 3449251) (lf 548875) (lf 548875)) (node (lf 88859811084653856798556166) (lf 8855274923874838855732) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486430125394151096454) (lf 639588119208902668) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523751535) (lf 11006623780) (lf 8523751535) (lf 8523751535))) (node (node (lf 1400971) (lf 117653515976711) (lf 1400971) (lf 1400971)) (node (lf 6936768500368374268044) (lf 117661569302606) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843434513) (lf 7305586271203111387150) (lf 62127843434513) (lf 62127843434513)) (node (lf 2072821) (lf 108864268189756) (lf 2072821) (lf 2072821))) (node (node (lf 810731505810817156) (lf 1135039056419192944) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170899) (lf 9372026976508780085344) (lf 12148170899) (lf 12148170899)) (node (lf 15101272265) (lf 90169885884436) (lf 15101272265) (lf 15101272265)) (lf 3383707)) (node (node (lf 52229017165847) (lf 8855364983772758523934) (lf 52229017165847) (lf 52229017165847)) (node (lf 33538661785629) (lf 15235022880) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892455) (lf 972859989193064470) (lf 1892455) (lf 1892455)) (lf 3277113))) (node (node (node (lf 1597603) (lf 1105925) (lf 1597603) (lf 1597603)) (node (lf 3825606697) (lf 12482723894) (lf 3825606697) (lf 3825606697)) (node (lf 14027399367) (lf 5903633720499123699724) (lf 14027399367) (lf 14027399367)) (node (lf 17114718415) (lf 11140841510) (lf 17114718415) (lf 17114718415))) (node (node (lf 113809185431691) (lf 1089620) (lf 113809185431691) (lf 113809185431691)) (node (lf 97318524510351) (lf 139652339056726) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728595) (lf 91268994875406) (lf 1728595) (lf 1728595)) (node (lf 17114783975) (lf 936853182406590526) (lf 17114783975) (lf 17114783975))) (node (node (lf 963853893275631750) (lf 442396) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916265447589) (lf 124803965763596) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332690001951) (lf 103364025614356) (lf 53332690001951) (lf 53332690001951)) (lf 3178773)) (node (node (lf 12819095695) (lf 117659287601196) (lf 12819095695) (lf 12819095695)) (node (lf 34638576148511) (lf 15235072038) (lf 34638576148511) (lf 34638576148511)) (node (lf 57731273498697) (lf 7969786161343779700768) (lf 57731273498697) (lf 57731273498697)) (lf 3211591))) (node (node (node (lf 1368199) (lf 10604306462) (lf 1368199) (lf 1368199)) (node (lf 3959791659) (lf 139646433132598) (lf 3959791659) (lf 3959791659)) (node (lf 15906513037) (lf 7674638245168773726220) (lf 15906513037) (lf 15906513037)) (node (lf 1085498367919587504) (lf 114361021104176) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5435957261) (lf 16912449541) (lf 5435957261) (lf 5435957261)) (node (lf 8781442908838841073806) (lf 8265105228598277226574) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1761367) (lf 7674728318260832927758) (lf 1761367) (lf 1761367)) (node (lf 1024123) (lf 114362497499206) (lf 1024123) (lf 1024123))) (node (node (lf 12416393367) (lf 125351037141020) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730989123407855654) (lf 1022413882368851988) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555800657) (lf 6789122477532624715798) (lf 53332555800657) (lf 53332555800657)) (lf 3178785)) (node (node (lf 1008894837821472912) (lf 1144009971319881774) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1144019321196232862) (lf 1044959920737026108) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 893027) (lf 7674701306558673305632) (lf 893027) (lf 893027)) (lf 3473751))) (node (node (node (lf 1253509) (lf 927837189810274350) (lf 1253509) (lf 1253509)) (node (lf 90673421238059478307651620) (lf 131953878499386) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100949364644900102929465414) (lf 114358605185036) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007267) (lf 118759604551736) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 1008923973335646294) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833321) (lf 1080989262411497556) (lf 132503030833321) (lf 132503030833321)) (node (lf 972895731106496662) (lf 6789077440436839301140) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1139544861982818492) (lf 15570108510) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 102265185779850) (lf 10603642910) (lf 102265185779850) (lf 102265185779850)) (node (lf 11585104750433446281258) (lf 1022435872735952918) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 827491) (lf 7969822184643240591382) (lf 827491) (lf 827491)) (lf 3522861)) (node (node (lf 88255274378863047984037892) (lf 1026916379263664174) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369576645) (lf 1022435876628267088) (lf 15369576645) (lf 15369576645)) (node (lf 8389533805) (lf 118757993938976) (lf 8389533805) (lf 8389533805)) (lf 3424613)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 8486285992611741450374) (lf 123157382692916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 6124985642184786214924) (lf 1646665) (lf 1646665)) (node (lf 7449927759) (lf 8560081975002093977638) (lf 7449927759) (lf 7449927759))) (node (node (lf 9887652990688889487364) (lf 12482723845) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709974640019669132) (lf 138552290541646) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448521) (lf 6789122473134578204686) (lf 14027448521) (lf 14027448521)) (node (lf 16980549813) (lf 114361826410556) (lf 16980549813) (lf 16980549813))) (node (node (lf 98966248267908) (lf 810734797835190300) (lf 98966248267908) (lf 98966248267908)) (node (lf 33538930286629) (lf 1022398488668962828) (lf 33538930286629) (lf 33538930286629)) (node (lf 1802450) (lf 7305703368091958116372) (lf 1802450) (lf 1802450)) (lf 3260681)) (node (node (lf 34636696838159) (lf 8855401012569777553438) (lf 34636696838159) (lf 34636696838159)) (node (lf 103916399665325) (lf 1022420480512458788) (lf 103916399665325) (lf 103916399665325)) (node (lf 108203214782563297027211302) (lf 127553416003606) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440955))) (node (node (node (lf 303109) (lf 98965106622492) (lf 303109) (lf 303109)) (node (lf 11879653543) (lf 14362001462) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 6125039685380314759180) (lf 14564270277) (lf 14564270277)) (node (lf 1974385) (lf 103365904662576) (lf 1974385) (lf 1974385))) (node (node (lf 6420178585566483398790) (lf 14362402902) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015240155279) (lf 138553498501216) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 96766553096206) (lf 14430134419) (lf 14430134419)) (node (lf 16577798329) (lf 990896377935134782) (lf 16577798329) (lf 16577798329))) (node (node (lf 1677910037) (lf 13825064988) (lf 1677910037) (lf 1677910037)) (node (lf 134702591025301) (lf 1022405085873045518) (lf 134702591025301) (lf 134702591025301)) (node (lf 69825364418639) (lf 107762072190996) (lf 69825364418639) (lf 69825364418639)) (lf 3293461)) (node (node (lf 18144022470681) (lf 131952938975276) (lf 18144022470681) (lf 18144022470681)) (node (lf 69823216705567) (lf 1022425978875985968) (lf 69823216705567) (lf 69823216705567)) (node (lf 132506789404901) (lf 7674674284960909033504) (lf 132506789404901) (lf 132506789404901)) (lf 3457359))) (node (node (node (lf 204817) (lf 1080950781048127518) (lf 204817) (lf 204817)) (node (lf 12550774955) (lf 1026943867054456886) (lf 12550774955) (lf 12550774955)) (node (lf 129757137731780) (lf 7010609501709550452748) (lf 129757137731780) (lf 129757137731780)) (node (lf 1085497268139327664) (lf 11811930160) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 9731956877) (lf 17046741118) (lf 9731956877) (lf 9731956877)) (node (lf 1450033) (lf 8855446074954330406990) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 108861181181966) (lf 52232641372183) (lf 52232641372183)) (node (lf 68727329235005) (lf 13288325190) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14563877013) (lf 1026943867054456860) (lf 14563877013) (lf 14563877013)) (node (lf 11511025036863824265240) (lf 1022431474555158548) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12986944728738600517712) (lf 8117288050842128351254) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326241)) (node (node (lf 123156108083344) (lf 113261375242286) (lf 123156108083344) (lf 123156108083344)) (node (lf 4765294659) (lf 1022431477373730878) (lf 4765294659) (lf 4765294659)) (node (lf 811051) (lf 104464342564896) (lf 811051) (lf 811051)) (lf 3277145))) (node (node (node (lf 1384593) (lf 1080959577141149742) (lf 1384593) (lf 1384593)) (node (lf 97318390292621) (lf 8265069188806141919290) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858267791) (lf 9396011020) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023635) (lf 7674701321951836094524) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 1026943867054456839) (lf 14161191059) (lf 14161191059)) (node (lf 8855234388183685070992) (lf 9298167937122211463254) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1108003719927611542) (lf 6493974571253223391252) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 14093884496544902398014)) (node (node (lf 33537319477261) (lf 113260301500446) (lf 33537319477261) (lf 33537319477261)) (node (lf 12685107379) (lf 1022408385615937568) (lf 12685107379) (lf 12685107379)) (node (lf 1859779) (lf 7305757412386998288406) (lf 1859779) (lf 1859779)) (lf 3244337)) (node (node (lf 125906229436579) (lf 9371909855430677545006) (lf 125906229436579) (lf 125906229436579)) (node (lf 98530627489893313900199942) (lf 124809066037336) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389500973) (lf 127554087092256) (lf 8389500973) (lf 8389500973)) (lf 3457383)))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 138550545711156) (lf 1384489) (lf 1384489)) (node (lf 7047028807) (lf 7010429357724455305228) (lf 7047028807) (lf 7047028807)) (node (lf 7449731119) (lf 101166210285606) (lf 7449731119) (lf 7449731119))) (node (node (lf 11611021453) (lf 102263641767994) (lf 11611021453) (lf 11611021453)) (node (lf 26941189316623) (lf 15435874388) (lf 26941189316623) (lf 26941189316623)) (node (lf 132506252353743) (lf 7969714093854136991758) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523800663) (lf 990895278423507004) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517438318590189256710) (lf 1134993975837704220) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337380) (lf 1022408384273760268) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725987057693) (lf 7969822183543728963604) (lf 68725987057693) (lf 68725987057693)) (lf 3244301)) (node (node (lf 10551960982613844549654) (lf 9371954882630858309662) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 103916332548268) (lf 1022413883576811558) (lf 103916332548268) (lf 103916332548268)) (node (lf 131407143297191) (lf 6789149504627947126816) (lf 131407143297191) (lf 131407143297191)) (lf 3547567))) (node (node (node (lf 1351813) (lf 1089564) (lf 1351813) (lf 1351813)) (node (lf 12416524453) (lf 16912449590) (lf 12416524453) (lf 12416524453)) (node (lf 15638143177) (lf 7010483400919983849484) (lf 15638143177) (lf 15638143177)) (node (lf 13577312605488510795824) (lf 104465416306736) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7600842271574514024582) (lf 15301910628) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 96218744414351) (lf 139653278580836) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133264076821) (lf 7969840194643703595022) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443449529) (lf 7674737355146901635140) (lf 16443449529) (lf 16443449529))) (node (node (lf 2214797333) (lf 15301640220) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424759956) (lf 1022431474152505358) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12913153249393488019486) (lf 114359142055956) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3227927)) (node (node (lf 87046200935750735069642768) (lf 8855401020266358947884) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 69823216607263) (lf 124806381682736) (lf 69823216607263) (lf 69823216607263)) (node (lf 15638257833) (lf 101165807632416) (lf 15638257833) (lf 15638257833)) (lf 3260753))) (node (node (node (lf 598057) (lf 11543085061) (lf 598057) (lf 598057)) (node (lf 12550758563) (lf 1080990361923141686) (lf 12550758563) (lf 12550758563)) (node (lf 129757137633420) (lf 846753702068322316) (lf 129757137633420) (lf 129757137633420)) (node (lf 958515) (lf 7674701319752812838968) (lf 958515) (lf 958515))) (node (node (lf 10805715085) (lf 1008919575289135182) (lf 10805715085) (lf 10805715085)) (node (lf 11215841098488869093392) (lf 1008923970718318676) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441748167) (lf 972855591146553358) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020088513050138345532) (lf 120960238452816) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 7969822190145161576596) (lf 1080990361923141660) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416622761) (lf 1022405086409916438) (lf 12416622761) (lf 12416622761)) (node (lf 123709890896033) (lf 6936714444521079078934) (lf 123709890896033) (lf 123709890896033)) (lf 3309861)) (node (node (lf 12013838499) (lf 125356003328046) (lf 12013838499) (lf 12013838499)) (node (lf 1017928977795809475) (lf 1022431477776384068) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 1941731) (lf 107762877497376) (lf 1941731) (lf 1941731)) (lf 3318163))) (node (node (node (lf 1646761) (lf 12080685108) (lf 1646761) (lf 1646761)) (node (lf 103915728511141) (lf 8265105217603160948794) (lf 103915728511141) (lf 103915728511141)) (node (lf 114363102445710) (lf 7010429358823966933006) (lf 114363102445710) (lf 114363102445710)) (node (lf 1728691) (lf 104466221613116) (lf 1728691) (lf 1728691))) (node (node (lf 1466515) (lf 1035953267547095140) (lf 1466515) (lf 1466515)) (node (lf 1466419) (lf 8855473100950141190230) (lf 1466419) (lf 1466419)) (node (lf 103971162662587912732344344) (lf 7674566191972782178324) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 140204243271870)) (node (node (lf 51129237020685) (lf 125354929586206) (lf 51129237020685) (lf 51129237020685)) (node (lf 855787295844221098) (lf 1022421579755667488) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 107598678076773038304280612) (lf 7674701301061115166742) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424565)) (node (node (lf 6641602578041397330052) (lf 9371954891426951331886) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 118210990497987) (lf 15571116136) (lf 118210990497987) (lf 118210990497987)) (node (lf 16175177901) (lf 96768029491236) (lf 16175177901) (lf 16175177901)) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p27868 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x118428f88b88dbb1b3c36e4efb84a23bea826c8d720971aa47e350338b761aac819504984ea17a2823d01f04120b5c152501f8b7618843274461894e11827c1c6db0deb3e0c37a47b7900a1eda230c03b00821464230479386d21c3e387879296ab130480f4b27807a00ec5aa8b2702e22dfa822c06d007a00fc12e830b05aa0d040d28f52a0871b4c12883ad06d1410635483cc87430e84702503f87520dfa81ec03b007e0ba41298292a077179432950399f021e6281bc57d17fd40d617483a88dff188c37f50338c421692818c5730d2217042c247f1900a1fc2817c973077a28ba2c9c6150b25125624a81c50f7e1fec3aa4715901a1c5403047578f8206fc3ce8756a01b018480681eca05b1a142f9856f06820cfc0f483810afe1b6c3f7880f103540ae0a78080a05313940d95027a02e405436350258fa21cee408873aa0471444040501582b24052170c0610e2a20343bb82e0a033406439f501fa03e042c810c7d30e63204c398501f8846141280ec753038d1cb63bd87df0e594046077811e94c305440954a03a02229845014783901e1e0a404c80f101219aa3eac80d0fa91c964088724a03706fc3ea9019901a1d4a809d01314e129861d68a608e3b204c38e501782b640560728080a0270ec451f501187620ed44e6500f88761b0a806c75b0e251e0677f87808e2f141403087170fad402e3ea880d0f7940261788080a00f0c541b1490980960b52483c90712120202802c0dd0101400e0ae8080a00314242784fff849e0e2c1b64ffd85d2189c1684ffb89660f742064ff9845207b27fbc62f0e0a3fd633b851683ab039c0ea807d09593ea63188fa89fe71abc31486fe9faf1a9c7eb4ff181ca07523e6c80f0f993fbe0ae82431fdb03a4040479b8f3e1e6a7f5c7851fd320143fb4f878da60ec47c34fe78816168a37ac8230f261b4437a866306d13f9679088149fc70fd45f64fe18dd219cc1bf4fdf9f4617a27eec8190fc93e2e2b88f8a9fb71a7430a86f29fb3036c05c4fd782360d427eac3f50b253f4e21c80809fa31d547e7c71700c13f363a9878d901a1e327e5c0a519d11e463ef87909f9317f432647f98c1e1bca2edc7f90bb53f1e31186fc9f8b17fc7d84fc38ce2145a7e0c6b10df93efe25c80308e131c2440b470f8e1e205436d4fbd84ba17a27ddc0b509050f0e12e83c30c620dfc33c87048df31b4437c4fb98c361be27dbc6230e053ed63128f608fd31a8437b470b8e161fa27bcc0611ef20d7227ac0f90265136e27d84da85f3091417942f585f201dc17a44ef89ea19dc2774fb38c3a1b4435083bb0de93ec631285e89f5f1b4436c87751f5b1b4434e86150de93eae2b885968dc71a1c3714fa987861bfa7d3c23b046a161a7d2c5750af2085a3fac7f510513e8e2bb857900613e8634f85370de53e7e30386ec9f3b18f43ffc81710321ffa3fec1d30ff93e6e3058f609f33183c7cbc6d10de93e5630185e89f27375c69a817118d13e4612e82d08eeb3e0c411470d8e1a1dd23fac80f0fe93e3e12882a49f1b093416c82a49f170fd42cb4f8981c20bea7c3c30506d13e16128830506e11bce36886f29f07209440a4f81900a1dca7bfc2150c5a08627bec04f042a18b479d4f7b86b601847bcc78f0e2f1fec38b459b87b2103a15ac04f0b360ad410b4345807e08d40ed820286770cec33983449eef03940eb4f75809e08dc1588214814300ec14280a09ee71cc4409875081ef032c0de40f581ee03d43404f7186160dfa7b7c03d0d26045a7b6c6790cfe13b27b5c03d02aa02027aac59d08663d527b4c5750b3e17a27b3c1db0401377611b82350521376e6ed8ddd084237a27b2c6030bfa172a6eccdd91bc610646ee4dd9883e10946ec4ddb885210946ed4f63885a10bc22b4f6184ae17a27afc62b0bd10006007800109860f927aac04f1ea93d76027823901013d6e1e486310799043e0798155021d3d6679f8f5784a6182c2f44f55843200bc2084f5382b207327a8c051086602027a7cdf70c7237aa7a6c28505f93d2601d8f489e970a2c79f4f4981e60ccc0874f479e7e3d1630582909e870dcc0b74f4181be073279fc03b01411d6e409875a9e73013c79c4f3b846a3cea79ec15903a93cee02781db04313cde1588f369e73086400d80809e6f013c11b821a9e6b003c002800100c20fdc38887ad90221eb2799c4a301011d363ca88190e9906861d980a503413cc636886a1077a1bea797c43d01013cb679686e1102a1c3c3c9880706d2175c3354f2d8b9e174433583691012203c3cb4f2b81e20452794c0750a253c9e25884fb09b13c9631984869e47058c0b380309e4320943c94f1f8da20c1435083711e021bd2785cf0b0aad3c7620280309e3702d41684f198da20ed430e82510df23c041b64f1786160d0a78ac4fb0aad3c4e2b985849e231cfc40687289e1f07a416b826e9e1b10dc3614f0b83a61f8a784c3ed00613c1e25985169e0b1a242fb83910db53bf63688efd0e1e205477c87950e12209c37b86f90cb2173436d4ef986d6197c77c4f038a6a1b4428f8efd0e1e205436e86590cbe1bdc1b58f01904e3bfe40c87949dfb1b443c9882306d6198c37b4efb86060da277cc36d0ba21b6a77bc72510221ee277ac30506dd3bce1ec842d0d220fc20e9c825104507460e8807503a53bc603a807b05f9) (ReplayFast.packedGroup 6 0x209438c47a78ff61e9a3b3c7fb0ecd1d763fd875c8e431fec39047798ff61de2395c7fb0e551ece3fd87be8f631fec3d947a5901a1e923b2c80d0ec91cfe406873e8e672034399479f901a1ec23c3c79f0f0d1dbe3cf876e8e971e7c3a547498fd61d222edc8050bb51f7e40288028eff203c3bf47c7901e1f1a3eec80f0fdd1e763ce87e08f571e743d547db8f3a1f6a3e0c79d0f811ed63ce87b48ef71f7c3bd47698fbe1da23afc7df0ebd005640980148f47204c3d1476190221f7238dc8110ec119ae405866a8e33201c33540618e360182389c71900c11c4638980608e0f1c4403040158e0e00527dcc6d11f710da6369836886e31b4c1b8436b8da60daa1b7c6d306dd1b6636786d88dc31b3c37046df8d9e1b7a37dc6d10df515fe2b7857e9abb15dc6ae4a61809a29827ecc04b1fb140c624d8ba0917317f445c4ffb80a23fea7fec2531ff90ad611b82b49efb08d47be4f7f809e3dfa050c0e101413e9e2b98fa68b3701442cd44f5809a13d27d0c61b1f413d9e11a8f66821f00f40874f5584763d527a4c1551e91408e0438f4a842b013c10a4217809e085a10cc04f04310876027821c88230144208441580a21052207c051081d1036028840c88270144209421b809e086a100c03f0401079e2bc81e687bf15dc1ef4115807a0452088c03d022102ee02580ba817f012c05f45a98aea16a2795c03d1e5504b6026812c825f01340974133809a04ca098c04d026102f602580bc816f012c05b40b9809602e2089c03d022504ae026812a822f00f408b45878ae6161a2c5c5730b15169e2ba85a68b4b15d42d245a38aea168a0ffc03f03fd081e01f8206840700fc1014205807e08121f8c04107e13c163678f048b1315cc2c4458d8ae616327f3c5f920613f762ff903c9f4b013c7d24ef380823bca625c26b04ce312a7c1c0b7011a17a279ccac713ca0b644dc42618bce098412f8681096f12d425b803096ab050c01c8b549e6319bc33a86c29e1b012c02782ce9c471a44701c5730b0e1b1411f8c829c031a442e086c28beb17d40f5826e9bf71ab431285750b763f9a1eec3dd1bf301442774dd38af2179c101829296031a7434f8b009ac7332c14f8e2a9a6334c4298852d15a534c656c853715ed16163488f0d0b09280635684f10ce21b1a366c61d0c2a28021eec6ad09de13c41ee840e8d971b2c33686cc98cb319469881711ba5357e0ad81d69abb10c421b83de9a7b143c8114d3982a2053c3634c838d861b140ae8362974318942414b61987e33f40bf8dd2969b34f464184671a712c9e4c28ab70376251245cc6250936194a387c6cf0e1d16562b886190d4a1652411c5f30d0a09443fbc3b50fed205e7ee88168b2b082c2ca47f78c3a1fc63678f828f2719c427086c68db71a142f984618d9e1b6a1d0c5752065007646886cf008240c4230903d003a22fc43f88610be61a1444583a11132093c1c587931f6e235c3878f868f270c1481e88610716093c0209031117e1a142f986cf07561e4a1d0c88b0c4e018c70d88d706e60e841de879582d221321d0c25d107e1a4c2f4806f00da01c40398575164e3ce4822401d88c240f44688041206200fc18a88bf10c20e440f583a108c2007446b80638d523ea200ec46104ba40f418a801d0fee0074037831500e211840209031117e40f443081eb06c6222c12e806d007e01cc7038e03068e37f481f8f390ce616ec362401d80de0c5403888d108c2010481888bf207a21840f58363111617cc344806d0032018c01f8073078204ac00e87950aea2e545b08f3906962e4200ec84d003201bc031812b111615bc036801d007e01c403986ab0d5a231479c8411116a185408d853b1aba358c798859110561fc42bf479588c20f044688315008240c445f903d10c207ac00c806f00c604ac038836311160e44036803f00e61e5479c83731c02357c1a58df88edb20143b647f78cf240fa3cac6270b761694158901e8ee73814697831b1cb9118646886cf008240c401e803f08c219bc2ba867d0f2a1dcc45f886b113223143fb887f0be61a141a1834111160e041a983ad060a082c35286e1069e1e0c40d47f78076010428c845e8f2b018c03884611f4a15d4036803b007e21ac462877310fe386c1cb888b05e621841058b9f163e09a45c8477388c215d4462886b00c601c47d2806f007a00fc18a888b06c6082c5d08b4d06362e422cbc3f517d111864688041206200f4031801b007e01c445c904d0de2118445f886b113221fc2b7861d04a20ed410a888b079640cc3508305118a082c7118dfb0afa16543f987f7103220143ca87851f0e0d3c1c083530675118682686cf008240c40368063003601c445f886b10fe15bc2f986850c3a386c10a888b07020e5c81986a107760bcc430883f118a0934230820b0dc2207440a8805104a1dcc3fb88230552165c2ca86fb08da16ac454904f8c4a193a70dc03d007e34463498f16917301048188063003601c410a9033209a22e468844858c4a127c2424d118de201bc18a807106c6018c00d8215007a00fc1e5886b1132222c46283b50416344245cc06f062a01c41b180630036085401e803f117e21ac44588c50776082c45c8d119c36344418d8dfa9173222c43588c50416018c038801b042a00fc45c886103d637f245cc03b007e095c1b9829688c3)) (q (ReplayFast.packedGroup 6 0x249a8dac689070e11828d9c7fd0de5433630290cca363146c34386d8a35746ac53051af8b92007404051ad895a16ec20951ab81f603f488ec6bb0d6a1a02092c02b004a049488e51a988223d7c20651a7825e469607e80fb0d01468e04280d71e7e44cc05b91a18c663d5a8cfc4c1233b03bc086519b8bba116a8ccc4550bd11d5e06987570925465e0a981108ebf1d7c3d442c7858e3d5a8cac591041d464e3028586a3233e541f8471b8e761c6c08e820d03120a6c05b518f8bc211721d3c527074d46360ac80d91fa5462e1998112a3131a642c651878f6a1d128c2c5551dd1460e21e843b00fe01f41b186930d854606724846d196d45fe07184aca1ef01ec87b517d823a0044106517b85f6090c12286caa2f305640eb51778866104a8bac62f090545ce03c81d6a2e318c41e38702a2df177422e516d89ae36428b5c6391ddd45a603f80770959459e2d683e6a2cb03e4530516381be357a8b0d10f02221a4c07a4f9d8bde3e728afc41f0e29457607484ad22b701fc17d51598c121a5c3775157889e17a28aac22b006e011409d8fcea2a711dc05d40ff81fe1a028a8c0ef0215453e0ef82028e6f156c2894723846a085202ec05d00b6017c0f6875f0e6e1c8c8a6c1090016024a8a5c4e5025d45262678512a28f03cc08851458a1204ba87cd0f90215450e2c183f0a2831d7c39b513f87b23c0c2dc83f0a27b020c054809522771c7439351398212440c08f513787b213da89ac083015516062c083f0a267021406b80b88cc3198433391319f2e44be7808368825312dc88e84ed02523c72896c23d04053e767ce86d8a2571a1c28d86dc9fa701047e95129896613c2893c66306d1449606380c51b59448e06980c9192944862fb868708c1447e3ce8744a23b12dc2784f03885a3c0a88dc1d903d944661408200a22f0e244955115a22a0e0c1c28922a22b26ac1c78932a2270e4c49142b1856242f20d0c3b304a206843a6836ca22343741de8a3ca21f055c08b510d8eea1b7a885c4fb020e132625884c8a2130534098510781b202f2882c10922071cc439e51018c3a1bea87fc22d1f9d43f61ca90658d0e419287dc4fb0ab143e63908734a1ef01d417d49fb8c3a27ea87ac61d13c543ce1de87e8a1df0efc87750f1870e2032877c61d0df143b634b86e8a1d7174437050e984a60a52873c25305a1439612985e8a1c707f41a14261861609847b850e186ee1a0286fc1bb12851dde3bb878d06b9419e34c9066a1bb1b643ba86f6a1b71f1441350d98d661a0286bc6991e2543563548700a1a7021401850d18bee1b6283ec68920f9433e0a5812aa19b07f42c350cb8fea1652864c6a5041616547f5cfeb069d431e2d585a4a18b0e4c34486dc854f029430f82a6a187173c36c50c18e3220527e8cfd10379136e08d86a70962136a85fc30506d52a2e0a88130945b037c22d4a0f941e28b41c28a8a941f0e4c1c68a0ea17b08e410d41cf80ee01ec0e74fdf82da05ac1be8fdea1770c2c19f4d8f9b1e062c66f50b9829a04aa846c393211942de0fe90b58c0a1632859c3990ddd42c6127836ca15f18cc2f450ad86e60f32408c3b7102142ae12b837ea1530c2c34050a7904e1c2436c50a58be61a1436c50a384ae3dc2850c0891e7d427e0f98290a13b0564040509b8a4615a23f1c6870d3e13ec3f18558a13316e436150978d5e425631486fc8fcb1e7c3de47e38fca1f8c38481d321271b642e686f2a12307446eb508f8b561b0a846c1070309422e3ba8460a11318b42d1508783be07fa842c3d908194046808881ea10711847f2836a8a5314a482f50818476085283fc4c11a9141f61c986e0a0f706ec6fa47ab87ca1eac03045c38e121f2a2c2c5c30b0941e604580b6a0ef03e483ac14f025541ce12385caa0e3090c1b1506f85a20b4c12d8218a0db1dec389506b82aa044a834c08b017d419e0fe833ca0cb17dc37050638242418639d87069f071ab403d850d0d963e0c363505f8c0e1b9a7ecc08b1fb1417604580b8a0b703e40b75059893211f282bc63120ab1aa437e50538c623f02828c6310e05413630385270dcd411612890448a4b149428b5045871a1b8481fcfe506d940f606e80bca067181c374502d8c5e3f0280ac0e7039d404638585569e2b146c78a4fff8a46145a7fccca5031a324a7eac68f0d893e3612285ca9f0b03e40954f838d22172a7a6c5f30dc13d0e12883709e5b1aa478fc62f0df93c0e1ec84109df705147bd4ef98d9e40b277ac6cf1e59374e0258f82904b15cc6e948198d9e3be22c2c5730b09204e3518fd490230e34781480f87623c7a3c9c6770f2520363698efa9017011480845938ae2164a403c243202920163698ffe900700dc7fc47fb8c263e323f7c3ad1f091fa636887e88fdb021c7a147eb81c23d321b6c6d306d9042601a810883df00dc0f741f1806e07c20f6c03703d90f9e01c83e687cb00e41f243e980720fa204bc033012d024e0198092812b00cc04a409980660262090c0450241047e022811e82470114091411d808a0472086c0350219029e02180a68157010c05540a9808602a2056c0430159083e023820e841b011c10643eb80720faa085c03502151f863698ef487f301241fc43fb80920fea1fbc04907ed0ff602483fc8def1b4437b474790321d1a3e2c8190f891efe40c87ec8e33) (ReplayFast.packedGroup 6 0x1a02934c18f241d499e1ec8f03081a499631585a4a0d70cc483552638662043a044c0890bd1498623481930151450e21c9142a4bf0a8c05351eb846a47aa92ec3d70b220fe292dc1af20f148062ff9200a4b3035c79f52578076037c040525588f217a2929c41907ae0fdc1f287a30f5d49463178704a2b30e748ac524f88f617a2926c2af057617a2925c4d5023d49261348096a48f01e403b83f1005e080a922c143097e4086085902109fd490e115834906ad49060ab81109e5301e479441f1844207640f8523f847e161a91ed103021547ce06891f2a47705d491cc1bf1ee6042a797c0e91e5d1fce01c84231f9d1efe2bf87bf0fe548de0458fa2a46b2e54495502fa05e29cc52083af130d40be81783b1076e25ba919ca6924630ec451c4b9596962e545e2831d16a148be0628b3e97e70c640a0810897c304dc077811c97bf2f7c5f0842117e548b600881eca2370c7488d522b81ae48a604280b696472f140bb8b22a44f00fc01d8296a44b15cc2bc912ca2e701f48b95219886e0fc25a9c14b01e204421e3c3c70e092d2e90c8b53062e2d2a90cc31906362e5a5efc429084a2f7a806c1d92019480e0aa91469657032c0698b2aa29b1c54388871f0e6245325e0c0db056e0bea592cbc1164a05c45a94bc182e62f025c3c6750cf613b42f1847d16922e145c18b87240648645c552238666452a910c0850175487e6ee8218978305dc58b4bada43e2f041118baca43f08c41138b9ea43b1d0408f521b8c9641ca5a2cbad17820a7c5a2521988ca1344566521782a6045a90ac11f204a13fa909c0f30229484621a91fea29715cc2bc914a970315f45c0520f8272047a906c6750cf613c2905c0b30905437e86f8982a41315cc2bc82410405481e337904ca40b2f8c2608bf8a4072e042608b86a4030bc432951ff8ae615dc1f84835906620d404051fd97f22fd42aa8b8e910700f444151f59dfe0daa5acc5730aea01ac03485ca965b47d4596817116b147d60ba8179162d47ce38a91f6a0db41b416f51e78b8e1932807c6750cde10f480750cd8a6e263247cc1672199237e29e8ace8b2f19d42f1867b0aea0134025805111f213dc24388ef0b2e237a8a5c23f040543360b18fa297ef0ba41e54b7197d22fdc26a8b7091ef0ba4327488381e6021c7d148318ae615d43d3c07d00f6172a35ec07703ad165e29b85968b4310f4325859f81d212b22bdc6992199001e02280071925100e2ee85e105a10fa618d805582263212029c6051e2500260a8914a800f16840248cd7000e3bcc669400791ee3214201804919ae167c2728ce119d2133c2d08047195e13044188007110600241f4857b068a329c2be831b19d61af465d4009809a152c2a48ca519ba053407380811eba08d465d831b194d001e2608009000e014c02a8315021a1cd43d383e491ef16843498f2a91cf0f641f844038092335c2cf84e519c233a426785a1008e32bc03f8403086610bc2168f3b043233ac66e8cd3194e00ac2a4857d07d213046428f2b232e1a642b588f687d30024029805509fe0fa4442c7a70fad167e2d08047195e012466b8f5519d6221467088e700fa01fc097802b01e2167c10c48e7910a33840248cd7008e32bc7aa8ceb11ce47d409748e78b42012466b802d005603c4208859f990a012466b8047195e167c33686931de61a448f38cd3194e13042be88e6910b012466b8047195e3d5467585a102a204bc07886931de61afc3488c8519a632ec1a28ca7063615f444245a1808e32bc0248cd7168e47cc0a884e5086204bc01691a50b4210428fdc23b0d9547e627484eb0d0147ce0238caf0092335c5a391f309d213ac34081e323f2086411d86c2a3f3012466b804723da32ba8f9c047195e012466b91ed23e547de3a981c4a3e7011c657804919ae3d548f991f5829e1b2a8f9c12f1eaa00ac36591f1847208628f7c0f1029604ba8f6c59d0b421b0a8f5c1db03fd47a60708f3ea3cf080c1a282410b494796188825f06fd478e2d490810b4547860b4812aa3bf180c1f6858ca3bb182c14b51db81c203a422d4a2d81ce28b24f5c0d920f1192632486450bd1259e4b3853d0a6225a24b3c9670a6a27aa8ecc0e51abd475e3508f96a3ab08fc10351bf8742407c8e98237237d474e31085bb0c99380e2fc86910b82380a8e8c5fb239f0e648764657a1161bca32ac6570bba1952409c57110251c6618086a70e314736347904ca397053c09851c980ea04aa8e3c4b309d9464e0f99192a38b102c35984eca03b1c5480e4f5f8aea3d7a83fcecb20fe3ba28e1c79b105a3e5a8e0c23d05e546fe07482f2a37b3e5c2ea836893df090410349df8b721b224e9c5ab05ae18f24d1c49908ad21ce2f788730d0a268c36c49c58236356a439c5ef10e6268c36f86d9071a1a1c4e949a58cf20cf2439c5ef10e60e0436f89a38a422762439c5ef1346146429089a508c21a0c34489c513de21cc438816b02da180c8c981fd03ee3c244ef51938616464a4efc16d08be115c0718f3e934b14841ca8393138a277c1858699134a07f40b591939e2e0cf40aa8110934717bc36f86d9218a0e5434186591386268c2f7860f04ae3dc41d58f9710561f7c8c985ab0c7a0b5c4ef81fd0c0a0a428c9d19303fa277a8c9d19313bd40560ad9014a377147c1c686dea37319dc36451b7871a))) (q (q (ReplayFast.packedGroup 6 0x4d5e317934ea643095499050e3807e00ec1474cb1832632c2694c69921c531766948c5d02e2371a9aac24305e535ee6aa8199193d354664c8d51033237226b8c17d02fe371a6abcca11aae06646f84cc1992e35ec645c1931915325e0c7818b198132266448c96997307e419d4c979b76353c0cc8c96991332e46b8819319114d4e9a8817d19da34140cc8c7aa6a331146028199185d428e1cb90a2a69f12642414f098d323c229a6c4530bd14d2e35684f0a69343dc99e4c2b82e605dc6154c1b82e605dc60d53478bba115a9a2c6ab0b493c263018f131e12161a3e0c0610f82124a95bc6910b724ada632c07900fa07325b0cc6516c205d40bc8c1ea68701442048030a683038c962533f8912116299ec0e503994cee043845ca673013402581b2a66f3db499aca6109ed3e9e7d382169e1307dc78453339fd23eaa998c5fd0c4a40c423e9259265f239c22d4fbb8c663eea996c5fd2062496422e532b9f021e124d2c66d1349427e12a909e93a718b416689d30b494ca612e8f70a64f02cc23f412d81e204b2992c5fd1fbd15fe2f986850afd4c8e25c8516a64307cc0f3531b8bfa3ffc33d85e89e6712a4799531984ae0a42382c6a90e09411e82383a0a25b094c2ff85e8a1e711843ba90f29fc317fc7da4f0589663ffa3dfc60b23ba44b414a476f8c12095c7f045958bda16b43df85948beb0e4412682d91e0a17d43b78820a117422c7cb4feb8d4a082c7f58594a0031aa480050f1a36a3f9487845958b5a16528d7c5c7235d429e2f790a6a62f17bc98c523b827e48ea8d6c43b235922162118884a5af064496b5239827e48e293ec0cf24f91eae20c87aaa57b04ec95e432782aa0c9a8e1c6a123854c0e34c9316a487109c98150cf8272490a092c06f0249198607890ce8ba7174c3304f8380fa3e0a412c5df10494c46182931aa3af183c8eb5267883a4c42924c0cd249149860649260a4bb109492e524b885a499a8cfc13d2495446e110911aa27b030c89e518d848e46328cac13d233d44fe1139194a22f10e489f43838706445a889c39122251d7e070875ea60b090498252f188664bc2935c23f24d54a7e11d929ea31705548c548138c2e204a89ac0c3226943f629090fca23308f488c512581924492891c0d52245202e09b880a8b271a742c947ef8da61fba3f5c2430fd54c5606b9314a4b3021492c40078086001a473c42d11cd488606b9220a63f10dc8ff50b78d3242da842c42d21093df60ed8f7c8b3710b42cd4f67807e3d9a98ec633016a0b528e1c3b123863e1a98dc24f07620da265cc18b031e32e2853d0a723ad4bbe18792eea633422c8eb4d1d82e2347298bc1fd216e11448ee50218286408293ac2e921d143b61ce90ec8ba317342e89130a007090c801475f847a0a0417e42b18d560ac219bc155022e0cdc93a43eba56e0fc20f7c4250afa3cfc13283eb0ebe07ba98ac085226618cc05b53138c6641e2988c4d108ca0fda987c02b025d4c36022813d0e29435e0ff90d7040107be113857d03b207ba985c6910b0d02ae00780aaa61311a40cc80aca60f18cc24053058b06080a981c54908d2124a980c111022e009400c81f91e7d4bfe07092c4a5fb036c83c4ef78186020c234854d24c23bdc24951ad80ea14348d652fb81ce075a91dc4c324754be62ee85e505211de63bc8754a5ef1ab427b52f581ce357a797c2451e5d4bce04785e8a5e3166423a840ea5df0c34018472383b61c8a976c62525d717f42f452e982d600c2442c88507c90f1e31883c6a5cf17f481892e5a49a036c6e952e38ffe18fa294c68f0a514b8633886770d8d1e4e27786ad0f2613b296fc5770aea19ec33a84ed25bb10bc20752db8c621bf433a85e8a5b3054c0e652d7818a47da169c7250e7602a4005811c85970b4c2f282caa5ab209c77f90bea5874b0c22b52d38976145a968c45908ba180c47352cf81b24172966c66d0cf20cfa965c153228d4b26014802d02dd4b1e06f92c5810e3cfa76dc5ef2369203e128880e9a6334c45884ed199be3b6c2338ed0a587182c79f8458a50310841eb84652501454609b9150a4fb49cc232927ca5833f3c3eb8502a57f11fc781862b09054af61ac928f023903fe08080fea57705fc95cc08325711af603d86bca573030c04a52b78c06161a95ac27b0bd14a561eb9294a56701ec03b81cca56310947e752af807210847e752ad8862020207ac6b90d7e03d2955c42f08ee1032954c18903990a667e78755037d0a3e14785e105314a9e8c383faa54b056c92b52a3834a468a950c0251e7d221644284fea53f167410c529da41e40640e2529b88720fc294cc4330821014e0ff805304053dce0848f7303794a5e21b8512a4a31ac4928527d8f7a1eec3cf871d24fa4a5620d83f6a527091c040529186b64a3e3c88742a51b08e41b1528b834604c2944c083018602a2943c5c10bf2193a7e6c1bd1f9a0d6a942c43108194a0e07c812ea503135c1fb527f84823d4242ec0f10011216e42e885b01011c0e3178702a4fb003c04a527b810e3d1a920c0f32481457e024915e803300640108080a4f3077c1895277802e007c040527581ea044219ac335064a1a02939c41b08ca124a938c07500ee0c8c1b1526f801602527b7c1131ede03d2936c6ad0d5610423d5c04907ae1eaa935c32504050c9e0898327066e) (ReplayFast.packedGroup 6 0x185c7c54d29872e0c2c694920320cd51060438030a18f1a4c01f803d06813ab6349833d066e0d0a3fdc54d1d591b6630985ef0db220747c082d90ff6431c7ce4f4584ae0e5c7a2500d808e40327f2cfe50db549d62ff9274a87f17f4253943d8a46115aa1dc38d128d4f761d993dca87339142be8dfea59f069496747838c56102c3c181ab090d50de1de8a3e945f0ed41dd8a2e892b051c0698494a86b101423e4eb79d6e064467150ef8a6a43ba893c5f32361132627d84c89f0f0e2c7c346f98df21bdc2ea9126a70b130469145dba70a176a262c3e109621312a19c6710cda13da262c4fb09891d763ae878ea66b19c4336933509d91f3e3e784dc8fcb4a543f29272a863183c37c4fef902e3fbaa17c5ad10253c5624691b1102e3c528f1c4fb1ca53dce09f8f72a1fb101c8f150eb9dfe1c24875836c900b201487e542d8d423e1aa15c62725d550a62f791b08deb187412883b5071a1bd41064fbd8bfa3ef2a13c78f06ad50961e28700a84701f403d94218b961b2aa0fc5c10ca950760c88ce6a83718bc23e505b8116416a943c47d21f710c42084fef8a5e43ea700c08b02dd16162fc85c1250e38042c2864d1fde1b12949c43d25255066674818b1b29505e296917d8d3e1fe22abc48d0bde155c40b86d8855708dc0f082ab04291496259852488e71edc239500d844240323b2c73f0eca45f2a0ac083014d504e14292fea82314543404131826204ac35691a4a81f10747e7540d8d7e1384340540b9ca6346c2608e44a813377c6f784c11a11501e39a810ca80b082c5624fc9893618947e4540384ba42ba9fec52322dd4e362fe93fc841b1a1c1065381884a4e026b8c1711ae1490e0649242a6130324984412580ce04922dbc5f90b6d1a662b986989f571a747d5476f8bfa4e321cdc39b0edd4636025918ca4d7077c93554019ea20204025847ea7ff4e9406d81b28f2f0c143cb9042a7fb129c32953fba4b23c0c9c653f9893611f29fbc241067546d63388ffe8b9f173c8da4f0f8dfa3d6c38046018c023c3a9fac0b51e494fce0dd8dd6a7e33f9482153ef860a0ebc1b553d58c22123431d5043860a410a89cc0ef22711e0e35993d48cd71e0c33553ed84aa085247bc5ff0c4e23da9f5c5750c5a3d5a2dbc6210b6d485609e9214a7d31ed41fc46978d2e1baa9f3c0d11fa143b630490eca7cb18cc9f25091964e42429f2c0b5059d4f5620584f6a387093c8e14f87860a0ec42e884611f0e4f529efc52327bd4f8e12982cea387183c8e153e1a592103a141c273050617a29efc4a70ad1203e30e880e87db180c1f68030881312cc35990d9081213b21f6c3ed08ad40fe1c6903f04194f762909044a7b7095c17953d98cee1bf29ebc38d12794f562e8908a9f0f20542ea8f211f0d4f4e1288368a1cb18cc87250d98aea43629e8cfc30dcd4f3631292e69f9741a47e546e180424f321b4c3691fca1b829e7c5ef0db14f3603381128adf15bc86090a4a79710141ef4409861a102479150d9896643629e4c5271f3d4f1e12791c28f2f082c3cb8783069d4cce015816ea26301dc058906e838712cc89841c18382015c0e14133a34a04ca3e7d3330f9d274e12d89d2a78b148499853c38a420e349bb53c1859608ec83753bf829e04ba998c60f214d473e1cc8f710bc2473a8e2c5271e0d44c6359840b238a459427b50838476086a832c5d121051d8e1c0836c8bb7126c9984593a42634ba235c3b50c3a09448984443a5e605ba220c38b100a41921b3c0b503650c2629090c4860f179414a420d8a424efa00ac6150ae20ed47f4836706120c1c2ed8443088211ac00a8fab0b261d8c113820c9f5718547d547f78716093c2fb87f6a77f0e3436e5121871644829dec373272d447e88f853ea7771ac434053b98bf61b9a402cfe510094ede1948680a76b12cc0d684f0a76700fc01e8342a763098c2f4412d829604b2368c0df22f1174e36885d2a75f02d481850cd90523e824cac61d1f2d237e46f853b2199237e46f8994a75b183c2f7908aa75746841e753a9820e34229d3c67305fe1bbc1c083688cd71e5c9d345d38ba619ac404879b274f20a48de45d38bae174a9d2c1b32747022c05d53a19986064c6e64fbd8c4e3ef29cfce9d1d0a1304697539d8106030c04b512d8c4e44b29cdc43309dd4b9e97388b894130c0c504539982da05ac7d15367a5e64d9a9cbc6b10e01456e03c915aa72b18c47ab53939be6351c0b88c74a7233a8c66181991af94e3e1bc85e8a65b126c99645b78b6e19429c2c49b27094e3624d845aa20b03bc09b9104a717095c98150e58c12481c87253898d620f1a787c041007e16322c3c5f90ca23c3c2c353878c4e0f429c2c6250bfa11f481888e708b6027404f80b6a6ef0c1434384b126ed274e10989d2a707180c22d53818afa0f9a8a2c511228946e633891b8a6ff18cc241537d89323eea2d1c6ab0b454dee33986790d914de6301930aa6ef1a9c77a5375809e01442d44767841a1d9c3a0537383d2079a9b8c20926414dbe03f82168d331a64854536d84161fea9b5c6b1238d4416882811ca6d3180c2c4535b8ae24d6a9b3c0ff02dd4d962598680a6c71ef49395361834e07329afc63308f94d769918f22a6b71a8c40450c78412431a9acc5ab0af53efe7ff816702c63efa990c30d264118a631486af0b49)) (q (ReplayFast.packedGroup 6 0x279c55f8b230b563e2c9038acb0be651e42bf829524ea1f7416b8ac91002183431e4b23803219f4337833f0cea006433792410d9121e62ba85790536087459183cb10f22e92591c5750af20a6c10e88d911ae3cf40b083d117490a5e5e28b7b02e62c8c4418b5080330a5c00c86750cde4c7c3614b9980fa01fc1b14b81a8ce2b22578c15906c6258603b917892a325445c1495b8aea2b124a8cb770b222e32486cbaf17fd241e2ba857923e11ba6374895112c2146c4ad46e98dd22bb42908b108dd3147c28e8af0803300645da8f6b052e19d42f185730bbe15d42bc864d0c9e460c12180e928c60864486815d120e2e0456285910dd2235c956490d852e3cc2374cbdd0afa2e6200cc2970cea19bc361815d176a3dac14b86750bc6177c2ba85790aee19bc326864f0dd2460c12180e90432006493b801d00624ab44868baf975e16445f64f6b976a51a45644bb5852e2ffa470cbff17c615f45ce416182c205947d148799e7a279a14bc24710f220c41b188e1263a0ccc14b48f594e650ec56542978cde177c3748bd30bce177c5659479128e0a5c1ca89ba91c321e45ac946d048e20c47e9836306621b0490d4895976a2eea43cc6c110f222547b586750bc619ec2ba804d00960144486848109e623847f188f49ed715d42bc824704322ebc8138f6b263b15cc36085772536486e9028aa49ed721e42e382471ed60bb44f350278aea3cf6a028a4090f321e42f1938c949f06bc1e649f38bc6179c2ef82ed059e0374329487990f22ae244ac5730aea293a43cc8790d8215d42bc82470432178c2f38573112a0b3416a80db13e63cf48fe8a4f887a486a4f9c5e30bce0b54166931d0b4206948fe489590f2179c2f185750af2091c10c889513e6192c16780dd03521b045fc8b8f0a962ff20d4c1a91e7927ce44a86c123fa51dc0ac81a71fe1225636085750cea15cc839946d230647f40d38f3c912729cc1d68a4090f32ae44f983610d8215d42bc8247043215cc43c902723fa2ebc21e9073290222544498a4ea04f178c2b985df0aea521483990270ca6520e0739178a04f15cc2ba907306c2177c072920711b246ba43cc9f306c21b0443c887b290647f4813948580f245e2813c2470cea15cc2ba866f20e6409ca3b548390f621e42b982470aea10f48398a4f895602024f9c5770ae64a6c36085750af2091c10c836302aa2ebc5279481240a27ca527c6c10aee15cc94d9205149d52062ba9404a8ff49dc79f547d8ae615e4a30547b8376261aa3cc8d9110551de2f185df0ca548169028b5ca8eb08041978294a8e701c403682f2a01319d433786c6974f15cc2bc803f047a40241004b918aea15dc272841097032e442be8ba695bb2e045ba4a2b8ae615d451485ad14551846306861115b92ed65a784c1176951c60f589baa8df2e745e1826916652f265ce8bc906362d72a36c5730aea51ae03c80770b9551a62b98575157e16b4562546793ce0b644dd54658c722f0aa31c5730af209fca30c23d0401517e2ae81d0a8bb1b1c21f8f8ca46f03e491b545b887e172aa2cc43b09594ece2f085e50c9d098634993b304c15156065813f02e206f29b9d3731a1205e4616537382ea4dca9aac0e526a9401621d90049f573f6c3fa8faaa8a7367462482691b654dce0bf8c48a66f37cc76f854d1dd549fe6f98ee70aaa3b7a83ec5dd090541862129060a0bf18142dc930a9e3b154c2a88edc95af171c2e48080944b126423f498f99ba11b476749599dc23b5c2338ce891fb1ac4259877e91f71a3c82f470387261182292c03f24fd0c86218800909ca00b420641c38e0629bc0e18321159205a4a294321959212cc292895902d205ac0b683210a6a260a190c8fb11fa2c347d1868f0d5a0c8434049598a4a05a44ac899b0a62263a4acc5350a7a2b5a292c525158d070e5378703289a515478281c28eff013402884f686434cdc02883208387070c4c1432186223c7499b41c3959214d429e88fb11fa2b5c783816b02da14644ac8fa328b228941c98ae9022a041c35681c3158228f41de832126ca0dec1bb8d22864328f418083930d1223f447d8673266a1a441f98405160a00c42f9825f20fa207440d8fe90efe3eac190820926e5516625994578d261ab48545455a89a1c0c5649453955614ec4c153378cf24cda800c60b13451c0e3819001078a29ba800ca6f2002260ca29852f0c5e3f045555453956a513c78f5001a002260a8c9cfa30d261a0425c91930061400654a85330a722aac55a816b212e12cc8008f83a0ea3e0c0954703a89a1c0a6e7c1050e29265e2a48dce8e074e5c3818997130614e457a94518e02513e33b8ffe932f14cc29589968e071c0c54a544d82d229baa25c4d109aa3652457c8af11620202a24c46922794ab602892ac8ddf1824377532b9fae4cac1544783835a45923a6c4b30f06070a0cfc74d033d42c61c490b08157018438a87b50e5202ac1fc53e9a7d20182152c6190549511e1c5824f076a511630e8658a6ef0ec49bb4c5782e2315aa21c62f090d44be21784108f2f0b5c16546178d46185a2e9c4b10d3e174a37dc69d0df51a9635287968fe3205436f470f8e1e0dba32cc7f10cb2197c89746599f2e19643f851bd8762475a230c5ef08c140e635091bc854b0eb4821820b20720a927c5c241040135861348d608c2f) (ReplayFast.packedGroup 6 0xdfe7bf90e7042906a60d48ec508ce3b020d4c46d08d23afa02bcbb10352113402b431d8abe45e202bcba507c2177ca1e8056856f2e941f0920480af015c06081d70352015c06092c500ce00ec04e8fa302c6074202bc0a10352015c5de8b8480af06a4050805700b203042b985790192035459b8b7906fe27cc88c82b706390dfe01d85790aee2e7a0d4cb33019a1c6c0d4920d16460dfc5db8b65019a2eec26a80c3167227cc06680c3167202845bc80c1174a0f8444a9253034a118c82e437f83521c6c5908f3083531c6c1bf8b33019a030c06780a101822e145b68b3f17721ffc5d581a9178e0d2c5f78b6d0cea19ec44141a98ffe2eac5f78b6d0cea19ec0d48bd7069a220e5f884f109a628da38dcb33019e2fd4060837f1abe2ccc06680c301422cdc5bc8bbf01422c843ff8951171a2e0c0258b5f087603045d283e10cea19ec2b98575171613dc26b8afb11e22b74801823d05a2055c802437f96662e941f085df06fe1c6c2ad845e8e37033c5fa437f8cea19ec27880a106fe2e941f085df08be157c5c7437f86fe2ccc06180cf0142178c5c28b3f034a11f4060905c86ff15d42bb812ba5323cc2050c05b0196031409580a116562c5459087ff16622c7c5df8b290b220dfc58c8ba5177e2ca41eb89f3162e2cbc0c784d7254e202a1bfc0cb014204ac5958b211662031458a87ff163e2efc594859106fe012c91b437f974a15cc2ba803f11fe15f458e40a18256034c5de837f0142012c3ff8bcd17561c6c2bc857322322e6c4418b572236099497f471b81a62ef42bc812b0ae644645cd837f0ffe2eac0ec804b007602147d180ed01821d645d78b6d0e360adc5eb471b80ae0164060834d0e352efe23b8b4e977b11345d8c67b0a2d2d3e2ba857725b92c8621e8bd88ecf0f5c1fb41c18ece0472095c0d101a62c845dc812b089a2ef2095c0d1164204ac0258b4f01a62ee45d88bbf03812d3e0ba8883169d2efe0c78bbe83832ec4025803b010a3e8c0768bbf0a8e07043a7873b241e133c26b8b23176d2ec65d78b649727087c1188233045a2e4c5d841c781a2071a5f1c41f1f9d2e4e2f385730bbe15e45c9947522952ea67888be096ff036c15b4a05920e28125bbc4ab28d92dd62138493201613fa3bcc77905bd2c8606880cb16412816024804717510dfe069922e863b2dfc5ba87ff16ee0764076808501ae2d242f3867d0cde2d7c1a694130e362df41a1837f0e5e1d6418e911b02120e245024ba597c62fa498f86750bc619ec2b988e709da11f45f68bf517f22ff42328ba497d348445f14be7826e44e241bcb95106d2f962f1848281271c840494bdd81ce07325ecc5730aea192c7c644cb8962132a5e7c6370b952f2e06f815b03992f165ff946517e92ed603381d6974b13445474b718ac24bd25b7cba517e2119c5f44b6b96e22dbc26884d316d52dbe5f384d716dd2ece0a6928a975f013407c8a2897132d245c4817f16352e96234846d17c92e8e89d8092972310c45c844f38cea19ec026805109e5219e1a68866973f012c8694b978a8e05e409c81be96d3054c97d4b4b80f6451a591c5750aee44ba515c1a703a128a62bc8577007651023ffc23705663e9215bc2b724b51f760ac93608ebb03647a9457f81a606fa0f6c3590eba07b2168c67d0cde518c19f9224859b0a2c92c40a1810a0282101c3b113a104ae06280d1167100662bf812b075628a400c89e705a2481c52085e30bce19f41668987075e29cc1bf90351645006651482d102560eac4f380190bc6179c2ba8f3b244a0b3200cd20705a21f74520812b0bce15cc2ef85750af200641a387ff172e2e8c90f82028fff0b443ff92070745006690382d10fba1ffc00c83a3178928a6520812b075a0ee44c38a730fff236446b816085a3290409580190cfa431c16883ad0772261c53988d902c10b464f3812b0756178c2f3857505a23cec166947d05d22c8a16ac63d0ffe1182168c0190cfa19bc1a0812b0756178c2f382d5009e28ac5a582d085ab006433e866f068204ac1d585e30bce0b544f9c04b169521e633a866f0d8a1b1c0ab8ad68257290443c89e71452481c09588d91646177c1748a2b13e619d433780190d8a1b1ca31867d235e055c1a083a896a3177c8ed845b24ee0282591c019149f19d42b985750cde51743624a2b8aea15e411b82189213058402785e30bce0f044848160945328a42f185e7149e0b3c2bfc57f1455293e5148b6916a2293c5914b6994522d4459183730255256e4ad8b9e96a316ac51548878bce178c2ba8f3b110d2d2e01e85790aee022c079803096770dcc1d14b238bc6179c166857f17b128ae00c86750cde1b12514c87913cd256e1a58b64910f0b3452782ce9003056c2ae8f768b5f177c33786e68aff15d42bc821d84760862095c87912b615fc0958bca84072884a388abe8257006433e866f04062da4095833f035a1982095c12b1441080e0958019178a19f42b985750af219bc022834b02762e8c10c821d05863cdc79d821f04762cec5d9833d179e031c4438a29145616bc170412b803215d42bc831502562e8c10c8f3b00f6045c5ca412b80322f1418a85730af20d2c5b480f9025601ec0a58203169504ae0d6812a8aff15fc90387dd94422b2c1c989468aff256c43c80190bce19f42b985df0af219bc19e833f03d2)))) (q (q (q (ReplayFast.packedGroup 6 0x1a1c81f403b884e00ea2c2c5850e451c6e063871a915f0c0c4574b9781962e5a130c30b04c12e7e01b900c8adf1a142b7490f8d0e4f72468c51d121d023e04788d081eb4c7c07a47038d121c0a352c3ad0d491f8e29687e2821304dc084486b81ba21aa3b3c4190ecd18a61858628973712d49e54b8d818650525c2c69321752e0e34990a8867b1a4c19e43438d260d0a19fc693067d27ae0d289ea96f319bc338866d064d19960aa81570d95005633280148adf1b3c2b74b6da3fe46425b2c6931df12d5e28891ac8f5700e43d547e38a361f8a59cc017087e091480b4b37845e47ca084c0ef02112cc61ed929a96570a0497f48a3833204dc07784d71146487201dc54900752ca6594898496332c646eb8df5033a3292594c9730716258a58ccb191d7606446744b19832a064c66549f393e6261c2998a9893e714d42988976915322a41ca8393134d243e346910a9217005c9cc490380a20134472c4b325ed15967ff8f05210a3fec21784311ec611642b2860b258d235e24c905908fe4c548b74775a8521dd4a0b48d1802e097c97444819f9222e424d85fd0c4a15dc2ba8ba525320f84240876f23b648a417492589197005c7e488b9048a126c312903108fa4b9c06d8f510cde19ec33a850d1a7213c22c2c0170c4e3cec35585bb11ee47ac7b386930b0923160ab884d117f1ab4289434181f2472483c42ab8d260d0205ed01b0a0502e62fe83a10aea407c8e982ab0c91023605e80b9095a0234a1548b5802e4a4a454d1131255228e39587b10152003c1fb489981de467a445c14106360d5a43fc193037d21c601980c30e0d21ae23b80b881eb055c21b85130d7e1ae436080f5064e462c25a83ea90d3005c33b86c325c2091c84e4865802e3cbc3258ef090c300d40198c12909b055c8b0483f802e4e649b2483381ce4b623dfc22506960d6e1ad928f02451b9e697817118c518a634983970679180606e91528beb182c12c809d052513360b98bf2898f005c33c867f0efe4f2c01842d5933e25c41d8897483d71a4c09840b7835a41da039c03721fd01c641e8fd080df04f408f406d899a19742634041802e020480182450d8900fe00b80e91e5e400c362403d8bf21704985403b8286134c0cc8503204a202a00ec017009a40aa00dc34917c1005e01d801d00e6005c43888d710d6222c18283ad00360d4c7f590971189006e00b807310d6006c44581eb007600f401f833b07023f948214017802e226201dc01700361a4c01d87bf114500ee00d8041007642dc45f403b803600fc020803b231222fa01dc86103d60e2c00d80170d2600fc02088bf0b1617e42dc86e71195005e00e88d7002e006c349803d007e3c5c039839710d6218416c8870802f006c0398693007a00fc78b839728e601bc036801700e202dc0e68f2d10d620fc42688a9014a325401e803b180e05c463e40718d52509200dcb2900e6006c038860110ca0b542d585f5121e20cc48185ad0c52242a2fac86910c201cc435887f05aa16ac41988710bea22fa16ac601119622d443f8b290c26234434485ef10d221841c882d905a921a6039806d00e2180417d8b2913e621a2457c689070e4f4a444c3ad21e121c630088ca90d30e8c871460196521802136ce3718a209b46ff46e780e621ac43082d910d118a610a86288c131b9c304839e90d301cc43588c51132222c152c2510549219600e88d69073082c30b41a98352333c66884651999007600e81ea906700fc02093688fef0e1c4a8401d91ca0074595883310721fdc16c8b19111120e64198b2b11ca01cc457886890672cac472801d00e620e4438886910ca0ec49e2883290732cac00e85ef166222244a8838d10712cc6472801d0c1e00ec01f83bb16324c5c16b8381051e2182595c8e5003a18dc4f98b2b10c1239634186870d0a1efc4724b2b803a22d416c888b163300742f7860f007601047d983bb10564cc43ef8519267e18fa58bc687278927ce039806d007600fc038860b04ae0bec1494951876a2542457c8af10c9254612894448cb30e2c32c401d803a232a45ac07310d500762fe86d500391fe63fc88958eea4f3a3cac60f077a429a37ccf2103a614d41db86f88c0317f400e4073912a01cc3ca89511fba094c4f98b191116232c44c88d1237a1dd430048958f2a01cc1ce88948c03180401d803f08c20e048ee479580e61a4c4f98b1910c2222c3008b2911a217dc45788991c360c2c1c0883f0a421e541de90f30a763ebc45a90d9118922be3508f868c031a2c34388bf0c0223423dfc03f00821efa31ec60f0c791b6e2fd93d080e700fc020887f0db601cc45f86910f7f180c2c6407380e6218236dcb190076006c01f82531fba232c45788bf0c161efc149838105ae07ac2f6860f0076010436d881d0fbe18fc244845a915f00fc0208b1683d72ca4468407383d601bc036803d007e01c403988af107e041c6874b298c0e00ec020852708bd2c7e0229062963b17bc36f4b19a0ae235a56ec5ef15b92c5e34890b4962b182c1494afb828a347a56ec52b1e2927ce037806d00e201cc4574951872e386a47fc08301862e8ca0a48f1881e13da34ac5ef1f5d180634a8600912b094c304922691070f5c03087b522920fda2cec23b086616742e547798ef207123ffc0bb0052009c0468f6926de103a38dc29f05bd) (ReplayFast.packedGroup 6 0x313a892cc39019e36b2603cc07192a030c61c4c0b981644948c3c0cf01923012892cc4101863272605c0cb01a60314605512399ba062c6c64cef828a04e46774d198096035c0404cb3a24a448c6594d1792e60ec44c34c7d9a3231f42368d16980f032c0628c06a30b154c7275161861a0c3c69e8ef107bd218e43682d910c5454e11781410eed45363169374a29308bc3bbc77705bd44ee0638c9ca27301442168080a23704fc0de50ff809e43fa647c043191d444e06380cd18092e8e5d19288824303bc090510d878e02ea885c14f250543ce06890f2a203365c0c58ceaa1ff34f401881db068533c60c9818b19e130ce0c58c32a1e7031c6524be380922f8a871c3d90061436e1d583470596271a869c20313cd433e3488f12a1971cec08f50c7808a00d438390bb8e76144c267880aa16b202c8819150a0c7056c94b4e3182b603640eb4e1d808a03548314e178bbe116a196c693065a1a02709ce171c2608c41118e1c9c27385c70982271c61385e1128233045e385a7bace1f044638ca3c5c1db1ee91e260a88f14823b08ac1a490cf0f121e2c39d875b245a0472859c1370692006c854d28f06ad429e88a892a814f0a7c05348a388da228a84ec3991eb51efe09d87bea0b33ca46af504188361194451479f88da1e7a233ccb708ce392281fc95908d2119466b44b783ce12da625c22b045e37fa136c26d17b3312c5ec42679c9e382c73582671d2d11ce105853907ea11ca81ac30b206a24ca81cc937128624f449d893915ba251281ad0350cf240e449783ad078e249a81cc92f0762251a81ad02b12320ebc497502b861624ca813c3df0061406e6f981831891242648494028fdf29c43f78a3ea033159c2b188b582b2039c45a4659849e196280bcf2103a60c141d890389faf1a4c9db47858bee511a30fd0cb1f6511ce052861f1fae4cac3c285d908e53c8e0258f228f3f030c45143f987ae1e7c3d2916707f11eee09d80ef06320432000c421019e124c3de87bb0f4a1c740008094a01b07740ff5005846600d40a0915ea007050c0a3814919f109d613a8287249d3fee01a914c89ab1354933918724d10ad60ed82b50b060a0c7b34ff981de49a27f6c15b0a253f9634990b29fc71474a0b90db09913c2e27d94170a5a3c2a10cc1e3043124c61d689309fbf32746d1829f1b593f766ca83491ce13f4e350869d0d3e294a152c2d905493f1e21385049f7f036c04049ef8b0627ba7d7c04f047602027d2c54d1a7d3dae0dd81a09b831aac3634b37828a2cda67ec1df0409315e0be81771a09307e60f8c3f1b8205f467e4c1f98ae05cc60f4d2ba30a3b8262fcc5f1a5605c46e442d585aa0edc7b54fa38d56172a7c3ca4507622b6a7b5ca5d075e2a227aec6ad1eb93da62a6854b1db93d769cd86c293ab27545448a5d075a27fa4eacf5d13aa0eec5184f5d876a0ec44e549998d420d3a0cfc52f0236067a4c8c5330a5e2b524c5c8df1322267c295899891bf237c29a85310a5a262a7a8c07f00f6144a465c2c10bd11206465848127993d3634483872859348e6a3910f1dcd315e62b8d229e7b0c3410041e583ca17a2799c4b327750db612883b506d93c6e3198f1a9e634b548de4cf580ea0d8a60fccfd02ee307a60bccf502ee305a797c17d1875382610a823904761b12457c241048e0aaa18bc3ad115d099e1338317134d37f619781fe87e30f6c1f84d0d84a64fb2685c243047e0a3a13dc27b22ad28be01980cd1f9d23561a481c520322ee23b2c13d0a0640940374203945e080c4e346058ae61a4434041c18c0a4c2a053c2230eca1ca4053800b001a0702467c469015923261da9100918708f419e48b38d221b1237dc6150df522b647388d6894312849054897805607fa43ec033006e00e401a8d0d182a11446854879806600e46318ea108a23a1242fc5ef221a505a41ec5c10c9920be7088e090b2237f23e4c6a90d8d1d2e2e0857a8d2b021c0b744cb847e0d8a0c3c8791186061c265883d0a4222b2265c83d070200e45d28393071a0e5441788ad10fa225c42f86870616428c0b683ab02d605a478b86a911aa0f4434a912d1191061e43c88ad107a14843438033007200d478288b309961f243a5818690f314a446741c98392072c04047f590261fd47d04017802e21e2791c0172009242600b890882c3005c0b04ad7802e2b5a78bc01723253c5600b92ac9e23005c9ae4f09802e5002204c01708110fb600b83ec9df3005c7914ef1802e4d0a762c0171e113b0600b8fbe9d7f005c7994e1b802e4c9269ec01725dd347e00b90029a23005c79748f9802e23e2094c017025112de00b84b699a3005c7ef4825802e2092667c0171a79333600b9016900f005c4034bf3802e3d725f8c0171ea100c600b80308103005c0404befa596069c5f780d901ca2fc435486ab17ae0f341e8837d06e6344479d82ce97e3069c5f883731f8e0f325f8cbef01be039407380d9034e2f5c5f883d1079a49d41be8d11059e3d9c2db8f3a97e3069c5eb86fc97df412c0d38bef079a1f745c24bef8d26069c7a9837303a2073428890410d8d0b8e09d877705c52fa620c888297b3318c1348e0497af188c9c34bcd8d0a3d325e3c21b217a47ea5dfc4b9096610525dec01708763fb25ddcff9032e06446ad4bb98276047224ac42709292ede356940c9757)) (q (ReplayFast.packedGroup 6 0x2ae82a85e50bba354414a93c90c6e3cb47118cf10156111460980fb214e425c82b89231266249c4a082a5125d03ee86a8f2d255902ae82a916f0a4641546a893c90c6e3cb471180fb19e240e4645905522de35449e486371e5a388c07d8cf10a2a425c82b8f51043610dc289815d078617942ee82951af21aa481c884101563ce435d820504ce22a43b98de0878741542f285dd1aa20a549e490d50c6e3cb471180fb19e2415c1e283c31082322c8e94e238bba390c22d855b01f9301e8898c068c0b160c71140fd9e52516207dc6a902a204bc01680fd01f618126a8d0d506e634b68e683a299e3177464b8f2920c634b264bc55d0ac245ba645cc8b26a63542645cc8b02ee05cc6788c009917325c6458c5ea56b05dc0b98c2ca55b0f141e152a7827e04e46794ec3884a107c761529b827e05146904f3b8a22143c79d526787120e344dc4e2d9b1a38b41a58e6a998333046e652379b7a05cc91b92670c7238da94cce3502e236f2880cc7d2202394431c9122a52f05ec697529383023732302c60524314a3e246849127d14a2e0b88c50814f36cc652922d1ab6029c6d252798d2a49e434880fe88e70ee42395279810e4b0c9649218a4ef1a4c67b5123a24637aa933ce9702e634fa91bcea502e6352a0f7cdf71b3a377c0f78da4a45f37ac637cc6f02e234fa916cdbf1ab60d2c6d24ec78c723b1a914c60708b9489e31c8ceaa43f182c13e85e8a423484472c511381a2444a90ec60b0529486e6cb8d6d0c723632908ce190b2239228c9c6391d79463e30582550525390e2ee845e996732cc72150879c9e38b47358d8d210e337289ac31b216543c606380a6a10f031c09d80a69f130d341a58e64868f361c6b483471ae53dbe0708f891e9f01a40204f3b808201a417d4edf81c2010271acc5118f218e46374e1382a24c3a6decd1b1a9618e469f43318d260cc43624da9845e3f426d3cedf1caa18e47764d719caa346c2618e449a2b50e472c4cf78d021b141918c82912f18dc2ba857328b62f12102c2050482225a34cc63707520e9434c8b83061615d45e288af0b9531f67a78db2989b0a8489a4c3b8652421a012c1131ede009479f8f3c9873146c49c4c19a5a605ba420cc39108230640bb8d14987336a461c817d19ed307692c917496db11648c7843716da0f6423e479f827630ea055cc2b0156307431c879e983b210463e8d151ae2298a420c17102e63132055ce131b7a02ac60e8da706322102640c5e108b5311e79d8219055530ae6158c4687870ea41e1892712320ea44a289371276248c454853905b238d2606cc0d190141262ef84569e7b177c22f4dcb9e7a0cfa60ecc1d1b953f7e49e848d126d3cf679e833a9ef30dcc1d24e9592460b64493479f98461e7a6edc2551e21368669e833e9acf01ac03385129a9b0cfc19d867d051930ee1a580a68b2b24bc49389411272251449f86870b2921066b38e13189e33bc43080ab1b4e36f46a68ddb01de3f3c95e878f069630ec0be8da080e321040384c8f808a323a723c1691e22391c1d18e87861a0aaa723c1691e2207cc1d14de9886e0f6c1f54de7883610a47234d2da8b2116a67fc2872091310667f817d1881318648c8973071a2612615cc2b18c205c46964c2382e605dc6114d7182e605dc1c68c171802306414f89e49a0f17742f285e31fae0a4a681c5ed128a24cc49590f1124d31764c085ad12fd310e1c2839314e1155e3448556813b027404f92c2987b0ce41494c27828a3de2144c277051217a260ecda90c72370a183c5dd060d304e60e8c3d1886304c0c18d02983b30740bb817302f6309a60ecc5d02ea05e460e4c43830235c46214c3d987a35c467d4c479b96341c0be8c4699df33bc8c94d798862104a65ec31b173d30360b88175181926a60759276911b4a0c0d946118c1e18421c8c3911351081610292790c0922262468a32851b0a3495a479f9a4a3a1c74a8d791d2632f462c841f0f3d220644d888d11a62204444886c9bc328442468a168bdb17bc2f68abc94d729b42d68a6a9b4704fc7e840ab995636f46f48fdf1b6e378464e8de71c86368c01a8141083e1644055520f82a24a0a6f3cde7193a11b46f051fb8e3e4ae27e6c1451f9932ae0248047008632aa8d6c27f05e9308601a8039006630828a7c053229e46b2627cc4f23f5323e0248c8ea327464c676813b19f1483610f821b1c25482e208941a989f034462751fb989e03540668c40982b00d401b80331829474e4b282d912c5367e11782231b3d443621d917e9ab3035c042910d226535366a686391ab1321e0228c869acf01146b34cb381a232ca6decdbd19fd472692682f49c87390c6594cef827e33ba89dc41b173d390e06a913a972f063c5cb4e41811621aa67eccfd1c8610647234cfd884a107c720420599fa08148d6c5790d0136f667b86391a0d369e6d386391b7944d643887252269359e02480471acd321e0238043190d378e0278237010130ee6178c3b06b230da6edc4891bb610a420d924b1bc539466d98cb7031635b2665c54d0aaa39425ddcbbb1996375c0c58d869a573da46954afba0062bea8cfc0cf01a631228c9c141027e04dc6a74fbf80963efa8c8c04f01010d661a58358a317462c771841f1d9d462e214841b1db1462665b913d18a1449611e82430675313e89280cb01a6) (ReplayFast.packedGroup 6 0x38d410d80f6837b06f43a787510e761c74937811e9be304e40de43318662443a6a8d02908fd0dae17f902b206a0daa1d3d18f074d20d66a88835283136ae33e8fb490ff031443f44958aaa125257dc13f15f5264629a89908943189425048cf8192233a2c2c04f0b091596291856490e3010c438488b8456222a38dc2230e35358609b919c824304dc090492181a6461a48dc62527f1198e11f8dfc868306ac1a041c18b8a070200ac663002900fe21d803e83db08ac0f644098d2610222abc9211236247429885569aaf36ac6ab8195031e360a48fcda51ad2062c65749179ac230c22abc91b123e24742ab89169b573adc6f84d8da3263ac26acc6bf026134fe1bb936496632cc471e4cb181123562098c50d02612cc66588daa858f37949298dde84930dcc1e54085810a035c68c922124b23d2c16382488e5b151c49e41658d5a3f4c36285c51662059225bc137218d12d690c88e7096a13da1e1c6ad07860aac33f91371a7902b615080ac85bf34fc7058e6b1d6244d46c6416591ce13da056c0c7015a1cb416f416182ca0de41bb8161096e44727e9c6ad0ce23bcc27b4fcd9cae46048c44fc39c7e35b41a48e329edf35b45f38d1a9e7f0374a2c4f3b8862103a79cc4e7036530be617817f19d93bb61bb81610d013b56602817f18f53b1e405873d0e821c74395939d05b22e3275fc947126e14c449e40a79b66329406380a6931f36cc6848dbf1ab6263c6eb4e478d8a3f5434983a29c873b347638e4496db45bc5b64de7845e3f322bfc5530afd369e6f387569b27393c2328e489ab3487c79f4d239dc245ac72b4d039ce233a472b8ebb1c5e0a8486d4c8f9b2a35247388ce91d76395c7178137069243c2641cda71b7a05fc71a498f845e42ca3fed1332456439492c42c187c22e9416482c1269918f67cc87fd0c7920ee2bb85750bc64a1a373d00124b10b9e17382e5010118fe97f8c12838307ec0e04605936229a48e18a388b2b183c7e991b30c7d115e6e5820683df037483c40aba482483c2ca86370156115c30284551076425c22681ef245645d46bc851901c2263c3af82fb10fa087c122824319de3d442a08c8f2246462c37345958156181422a84571076425c22681ef245645d42ca483ba0a20ab496d48358326063c64946058156115c31b8f2d0c0a10ec2cf85110d52415c8da8f6e8c0b02ac82b845701c2263c31b85691ea20bea2cacd790b29115e79680ab0d52356482a85e321aa263c0f78457089a20d48808604906b1aec07f869506f6145488e4605815607bc22b844d212e3cb46bc86a91ab216564ac897688af02ac4c784571c864b142b48f2d0892144482a85dd212e35e43548d5920ae43540f784f90a2e12ec34a87ed263216543608241170a3afc41d88428b2b07a49e890cf106a1a942ca44579e5a02ac31b910d20aa17742f180ab0d5243544c781ef08ae4c8c7219219258a49e469483730c0a4c624c7c0ab01be056c0f781cc92b340fc4c7895891674734440c3a507460a2c15541efa2e202ac31b86a920aa17940f780e10ebe0bec8ad90f71bc601a47b7867303ce3b047a8483b8d4a37cc69181731d411b9e81f87c101a6032465241ef81563cb431b86e7087645fc071852903de415436080ab010e17948b890d5078a4b147ff867f10763d1c19f8241199e22042f788d290770a2c1558b3a83df02ac373844920aa425c31b8f2d087645fc28880e3089a22cc8b89221010e17946bc90d5078a1aa49628fff264619c43628353217a320c18a932106be3be444d884303de1a9441acd931a8d1a9635292971a111a960ba929283df09941c0828b1a06364c0f78835108e1a9441d4d939dda37cc72a8ce71b263bac76a8ec301a2228a681cd091a3634dc6878d4b1a264a9c0688425173d07be0ba81ef0986377a641c6c503be320c11f8f468dcf02ac79690550bc6177484b8d790d5218dc681843f0d761b9c22894110cfe50f41ef8d671ea23ca477c85cb258a07d42c646e7a0aa22cc0558d030d8217942ee934727a215a49918e431ace450c373927a9a07473479c85230d5243541e290550bc622cc8b880ab1e5a021c79c85dd08a2433c84b8d790756359c7a88f29258a058c28a90271c8e427c63e92371a053ce645990550d524d1c2b484370a2605747e186c49e6f032406a8cb69c5b38b48434e47a4ee0e8a721cf2901c615a2711c0cb012937869b993929aa3356c6fa8199194933c64658dd2991703340678e4e8dcf391c0b483a48c131b9c6e6421ba53231f20efc609074502ae05581df06be057482a821b1e5a18dc6788e23086e144c9fe84451d7e304c42148b3834e43520efcf2d043602ac349833b067e077c31b86a90d8a425c21f82410b96160c6bc867f07be43545c29057079207f40d38ef90c6e0bd4431884110850f6e34986c106be0cbc6f48cf687873f5c1ed820484370f0c10d905521aa02ac84e8f788787086c86a83c5054b47341d2421b8c6e3cb482a86a921aa02ac3498e23086e17942ee909720ae0e5c10d90f70a263cdc1e48f3b264201947604267986a05c4679421b8d260a4c19781f903fa172c36240ab815618dc79690551c4617942ee90570d520bd46a891dd047a0bec3029246840b48648a188b281f706bc83440ab8d5203ec78780ab035e435207dc0ab1e5a415c86a83c520d1))) (q (q (ReplayFast.packedGroup 6 0x4d9427b8699167601cc132809f062a21f47d78bf1043e32cc67780071c5a0b7c11c848b091a47ca16fce451bfe38642108b9e8473321c71682df0472202c3a08745255e3f3c3ce8ecb092214fa16fccf31ae636246b28d69084232f2133cf0703ca115422680050d824904677802903121434356843f0c6e012c68c81af01ae496410f85bf048208ec9cb826504fa05848e2801107460c54658924f0c6a0a6c13382dd9ada346c7198fc301de4af2133c0d10ef21ddc16f854d1ce107967838267088a001401486bb0d5a10fc31b81e51e7e45a425681b300ca12cc826816726ca3de459d90b722c2172a0f2c44508961aec35684b302c6059c9b284f708ea079426342c782e23152133c029038f47140b38903038d08e669087bf1a25083e9458d1a838f490400286c10d5a10fc25981690d320e8c30581bd8786116a098d3971fbe3afc770409b83c63822039c241051630ea014c0050d761ab421f8f070c6e01cc014844b0262172c05792f30b32026a098cf070d5a001435d8029089618dc8b480af25e611d404dd16511c900a600286bb0a1a1ab421f809b000a1aec09880050d5a1aec0148087015d00a635680050d7616fc039843f037a02bc25a80292336120c0e341bd8d5a001435d808b015d026e0578087037901ce35680050d7601cc2e2843f0a1a180c78384510b1a0a2ca3f809b015d01ce00286bb0262001435d843f0b7201cc35680af0052071e2078010837b02bc04589a8815f03fc69f816e80e700142e2850d087e01cc791849d010220d44274073800a171435d850d0d5a10fc78480ff00ca03ac057816f06ee20fa038c73b0e9e5152008c4b309ed00160028b71000a458c00884e5000a38c44ac918b08fe1ab41988dbd0a1a38d40388e5900e604160c481d080e732dc2728e49191625649448729034640146ac8e3280e3322c003807100e600d4944913d0e521c9c38e939d03460b746e789888023001490d8f071c621ab41988dbd0a1a142c2678d23002201946af4011826e011401a80111c9e396465b84691e6e10a40cc880b0e821cac7e79289043e495c71a4011826e011401a8071018e0664008880b1c6a382c3a04071a44e3372008c1991d8d001628686ad0a163c1c267800509ca00441988c7d089a11140388c071bb221846248d091bee36cc6fa8de51bbe3294118846d010a0b1c1fc810523f501c663e8f23043e18dc79f84631bb221846248d091bee36cc6f28ddf058e03341fc80710e3e05040828dbf013208fca29408580921c4403087a30f6a06f2038c04917d1004631b8f070022113400284e50d5a0cc4267844b088a01c40c4820f0472099c0e38e570326065465b80851c7d099e0c48eef0326065467580851d79071e76181c68473356494d41c7846203440248c2122be1c1c38887530e3e1eb43d181bd18d634dc7658171038e02542998f34841f062476b8193032a335c75580859e7e037423c8cf080e318dc2858f07002211343568331088a308400284e50a1a01c468d8c511c92391467e813f02e2032c0248fcd1e7e3c8c231821f110501c63568331088a3084272850d00e231e46a58ed91d9a04fc0b8804908324f9c10f82db05ba3c8c47f8cea80e303442258445219e1ab41988c2109ca133c7618231010a01c404b80490e0e1c443d687a3037a31ac0b88d36837b0f5c8b383fa812f34ec0b88c6c810b03e427086ad010a4a6a038c23100e1021635f8bb721c20c8c93583a7062501c6068807080230014286801100e706247c24011800a139478386ad0662143428584cf231636f409f80351a4600442288e4300e6393c6c98e591c92034c2a683f926c501ce69180d100e63b8c76c854d08ca1f92039d18b046218e4767804911060f5c383871108c625643d687a3010a34641fd9381047e08e44174011a31636f409f80351c6a313c10d80730022393c6c9854d1b4d01ce7718ed90a9a49f2008c2310c723b3c0248fd0800b3c1c35683310c6e133c0028c7d1ab61134222801110c201146248d091bee36cc6ef8137101608c40669060800b1ab478386371bfa0014008c189106a112c79f847901164954435837909ee19c49b340059bfa3c1c2258445219e142c22686ad066214342678005002204e40228d1b18a23964722880b019605c421287411ede01cc86383151bfe089c1a28e188023112c22290cf0a161ab4198850d099e034409c844d002231e46a58171037900460688139008a11342228c210462099c3908c2d1a6e109438987110e0e1da438e87a30e76047c00580110026025c92483e704ca0b6468785ad1ece083c68947218272011440581710e824ac4635426781a204e4226844504ce06f461642678462034409c880b218e1cec212874f01ee31aa002c331254e30d46b680cb0662365c1338231000a1d5407b40058e4200cc22280951b1200149584dfda43637f40c78d229bfb1ab41988dbd006a486c09c8045099e202c3a0873b1bfa38447278e5901a610a43838073044e08cc6ff8e191c660cbc14591ea9c2337f490d84cf0d5a0cc46de880b0e761d3c09c8c4f043606fc727854d1a4537f690d84cf1e0e1ab41988dbd10161cec3a78741006a04e40688dfd24360114705ce0b1dc6114422a90cf1d9a4abc11782291ce63844197828b23a9382e1188fcf084a11447214dfd8272) (ReplayFast.packedGroup 6 0x194c2e48f23278102be31292f3015d068625983a3074a1a4c7eb85f5015d01b611c81a112fa2adc55c84b3048a1ab41c084f911722a4429e81c714d22e0c7de8a17075224f44ee8f9b0a42041c1df862115661bec41488270f8e1c240368bcd07c23f9c55841c7876e3bf20d0c491048a08e40e3853509661ab41c088b903422e0c7de83a91f3618841ea912b102a074c8778fdb13c10f5635684b31706213411c81d1143e2c9c2458944834314d41c084f90342146c8958815103e1be43858559037624ca0d0c38114e22a5c59383a5034244b44f241c787022614895881503a6146c27c85fd117227cc0e38fdb09120f544c044918d5a12cc1638b831442091411c898711720744426894713e606ec245c1071a090b1e1638244847305a411c440b8d12288a1fdc81721890fe61b981b287b72a1c4fe880f14b50f5631085bb0ca10f3e2fe904e8787466c329436b86be020211cd1c504710d161d88a3284730e941d18693048a143435684b326ca1dfc191823915ae12ac04f8d0724010b1e55c8aa5128e1474539838107460e94565874b157e2f3440a8f21148244b482189e684eb041c6a44245a39a1ab400281eb0966213413a81d1048a0d945c181c3058e2ba4198d0df1be90b1e0e88943156a287486f93a8848b0e041224275870205a4122caa1158e29bc51e82178d0e50b20f5c0051591071e808912a810b3c044644011804e4cca002c00500220214285850d174a0f8433a85df0cde476c7a78b50810b0014008946316422e941f088e1164215cc2ba866f010a0d14028890d120107061638d208023070447d801083830044372904c836348cc55c40a79f0e29da008c1b10022001405381c725fa18cc23e8cff09be07aa0d8c0110362494400280a70626071c1c08b1908fe10c427284df09c6102c20281eb04ca0a1c142827f18164dfc5b6845b0a32490425a8ef307d64d9487080af03821b041d18027042e33bc18a836b048a264c4cf899d13aa2c5c4b84245866237ac6d28d9d09222e7a0d8c3c3014f00440e380050c6e47640538d5101b602d417d82f5048609140d58274814f001431b80a7178209141218011016a0bd40d882758d5a1b1413a9432814f2cec1b986930022071c23f840509c6014405343c386e63d6c7e083cc874f169447842df92b22a42008c2df00221ac49cb83731e1d004616f80051fb212cc0f58313074e33fc58c801083d70ea4a2b83a480233c1c28c82df000a3f64a0981c7233610dc1e1862d0b36256442886ad0a1a0b9c00881eb07510f0e92082df000a3f64a098313038e18dc27c90f7235a0bd431a86b320be12d447381eb12b2155c4c6898912da0cc49d443a786e60f3c7bc82b91ead0c4e0ad8ff085bf001416f83a7057605a418943a781b64e8a1b5c36b0f36208458e894485bf0b7c78343139eae0e9216fc1c7000a18dc1c0880102ce05a4a09924107460e946058693050e09fc67f845b086e0b7c9cb90291e724ce40d9895926ca029c0a88007061a0c8c1ea82e71c1218d42c78313152230541988deb1a1237946ce8da51b7e0504110928e86630ab46374313929224a44a589350bde254216fd241000a1e0c0f283cb0d6223f41ed83c2855b15346a4817118ed099e99b82671bd6151c77042678a8a154c6fa41c7800a18dc21d859f038e181c133847919fe4722133c637000a10ec2cf81c701d2099c347834484cf01a40288f2505f5079615682b90bd1071e0f28637000a10ec2cf82df04ce0e040e3804b08ee50cc1a241c78c6e10ec2cf9251202a2eec18981c709120b5c783851906610d16356850d007d0cc614e89848627102c315848683cb18dc002843b0b3e0b7c1338313016a43dc0f2431396e206ca16fc637000a10ec2cf82df205a0dcc9d58f7885bf18dc002843b0b3e0dcc7bc8b3b05be468487b42df8d2640b4356803f079601449fa429d8bde4b8c58e41e58d5a03a421d804b03c9099e8b280050876054402684e71a2203a468f823982d2391a0f2c477286601020e3c60f0c1a2682042c6750cde241c36240059e0e001433a81c7178a0cc42268ba516e202145ff8b33171e2e4c2128b73008a2d7402b8ba500724a9c0b88fd1031e2ff2042c005038e2f147838b71089a2e9401c931f099e2e445a98bc317fe2e3c5ae8bed01a22e4c761813f0109071e00292070c6e0014337843f106251b45ac80810cea19f492088af107e0e8a098c31b1bfd03ae6b1829d054232ba002c00503a2068c8b18b71038d01ce188830d073d00a68b090d8800b001478386ad0d7600a4039804d09c2139409880ea82c3080c44990d282634384228816081d70014360802900e606b40d586ad0d76138478384e516a60134286843f026236cc0f280eb1f5e32ac6cf8deb1a1237946df8c49194a375c4ac814108363132098c0050d8200a403981ad03563c1c2728b5309c2013435d850d0d5a10fc0f280eb08fe3ebc4ac81311a062a442a68c6e83cb4384222816187be4714053c3a326ca0c3477c407383ca3c1c22a8451000a1b049208cef0052062435d86ad0c6e08e40b084b326ca13dc039858d0b3a029a0b0c1e5248200a40c480050d82143421f804b1a3206bc120823b238a05841d18315131d08e678381e508a2113400286c1248200a40c486bb0a1a1ab421f8519099e099c0d984b3209a)) (q (ReplayFast.packedGroup 6 0x208458e409d813a02ac0f1d04b156903f65c58b5b02e22cba04ec93d239a49042cb8f291ace03f40f1905905764c8c78882df182618fc13b81f50c92486404e42df82d20e9417484950492224a15dc1690a322a9c55c8ab7153a29a41c69377147107ce1d183a5061a07cc15540fd83c6165c7948f5105fa0bec9f58f57234235e415d80fd05bd078e49e91cd03c51e261e593a483c7165c0b481e31e52416445c85fd1136407c6bc8aa7156e29a45488ab3071a0fd43c48e8c9137078c45c8aa7157214dc548478982ce05a41d2912d017623c21b3c89b18bd078e8e681e284fb2654780836c83c724f49208f511e5241641b38df5117a2ff472b8d4904720e040688175027e4b14811827d1dd6099470791990a2a113422881691dc23b2c1d18421062a2e7c1888e2f1a463dfc0f1911c86cf41640b48f511e522a9c55c8ab7156a2a74534869f0a6e183c2f786870dea0e34548908b13ba0eac9fa878906cd23c690783cb0365239645d8b368aaf1a942ab8ea0917b3a8c6a481731be922a6362835f19ed165e00c859711f1226e62b8c4502e630a2408cf9923ae1a7c52843db87b62c42188cb0d15d2148440841e784be0c440f34893a41e4e92430c57110124d6c34e8af8907f33247318e3d1b0a38a43cfc0c70f3d20c62f18b23090d20be349833f104719e43624817902e29fc29b8a76902f3e1ca16853714a120465878af5161a2ba452c93771509203e6c68e3e9003115465847e5844a08bc70c41338d2604ca3dfcba507c2385a3d1c22f0462396a3cecaa309f62ab23bcc07d00ea12b23b7c76f1a561c823b7cd2b1bdd115e1208456879f0f3c48d91170edd1dde0ee94608e4f11f4989847e8e4337d42a48dea87ab0f54557852b15311c4e1a48bb88e173aec0c68d948df7020c5d146f9988a30cc60746e5999236140c58dd48d7703bc90a46b391be2be44cf853915b51a6634393308ca305e46e642d585aa2a244ba83bd146118d654189f9101e295a30fcb0d161606f42d68b068c1b1a24181870e8bf70c647b945a5827a16922c7c0e30b1d16960a48d4e8b3b051409c8d6e8b1f42848ab458da03605dc0bd8c748aaf1a946f981731a8d154e09d8d548a9f10d421783de8a8b2fec5fc8551171d137e34f86a114a10ac67cf82b0870744541c189a685630ac4176854502d22a9c55c8ab7156a25f449e853b22fa209c3848703142e137c4be8ab9154e14ec49e8ab7062634a455890a502f637d22a2c2ed14d22adc49e838d09bf12ac7504399876224ba163c39924fd0ac617682c705620c4c0b484de85630b1c0b5816d02d20bb42ff932300620ac426384df954e2ae455b893d12fa14ec2558e9e898f2adc49e84b58726285a158c31123ca3c5c84f81f326420ac44d241f583ea00f224acddb1f890ede12d942a858f0bb431b8aa7157212d41638e991b8e0edc0c48e9f0a6e2a4424a849b1d210ede55c8a6912fa0edc1e68e7a896b0bb455b893d0957148454e436b86c20daa1cac8a9128a26e41c78a1e87170e2c93389ab072a29c21c5c93312460e2c4a244a586c20d7c1b4449195ae1b0a1b4c4ab094a0202176c2ed06d10fee4e891b713c90f56298852d151d0f0e1188fce87333c746f7854f1bd50bbe177851f0a3a2a8a177cc3912890bb617682ee86eb07cc75643699be63b9c2a58eea86272adc4d8839512790bbe6fa85511dd10bb62a185471bdd0b1e53493d7156d00a634984b3005108e66a48c7702e237d20e3cc0d194101b604f84ab00d906f652d8b0b0c3e27f2046c0dd011902be312848680e72e94212841917d501b62fe83c280833c1c293890300da01cc28591ff0a1a1ab42ef866f015e476c02040af8bc6177c327865316ee46ba039c005156a01b42bb857900e600140e890df171d01ce4818ef880db1434356850b00da12cc057868f038e0b1c87080af0d1e071c03686ad0bf64d94039839f06460c3c362864308861ab4286850b120601040b382ed276102be0de806d0a1a142c0e380af117a07aa057c1c7209608e405742eb8096014423f41c7838e06f6036850d0d5a06f417582ef0d1e0e642fd936520e20dd436286430bd10bbe17581bd00da1434356850b09662e0c48181eb07510bae0de836500da00140e1816921be0c4c6fa42398d5a12cc5c183a8837b08e482591cd04721ab478782390d5a213403682eb050a0a1c286850b205a4e5c2cf83a30d2623f49b2804102ce06b493881bc85d74e2417a42c7920607aa11cd1c5015f02bc036850d0a160e0416383a505d208e2122c2eb05da020211cc27f03d600f4469889b10da208c46041eb85de0bc404040afa39a00145508381000a2b1c34381eb14de50b451e406d80da412c05781c7800a2ad2057c0af277a01b20d0c3c5272d02be8e680af0d5a0682057c06d000a412c550806d20961ab400288fd09664e241c08a6f158e278c28d868704a20e8c3498fd726ca28f40b382ff075a34f41b491df0be62aea036c06d153a0f54356868f09664384356824504720f542fd868f015e01b42868381079a071c4bc8a6512722a344f98f6b13b10f560368239048a13e41ea8a9d0d5a12cc5c183a91fc20fea245c51f21890fee4bc8aa3127227cc509851f03760fec2ac43d580da2a740368239154a25e45328aa3102224e2036d1cd00d9071e80f86270c9e) (ReplayFast.packedGroup 6 0x80e00a80b108d6299c34f937d04063e644138709042e11c2235c38d08d616a454d446b8d3e4df4101846a842f1a1c5324213915e516a0fbc38d0b7a175c3874015802a00f40584187a17e273201ec5fd287e3ffc29184a727be12e422e8563258e486401e8281283d00560588015030e084c5634187816200540c390d503ee2aaa0c3c0b1002a061c10b4471a79e1484532421794de084e86a81f78156148c0fb420d9ec6104a0c3c0b1002a41542f190d50756425c354838d030e2a5455086870a4212c49e18a5f11221a8c1fa8ef50606148c76085651416069c0fb8e8b1ef2426c288850f109a07cc99084a917e5061e86a83ab212e45c435480ab030e07dc28c83ab071a2c7440e88151fd23c8410683f5102616ac36186cb0d262e641d18413035a11c2106c38d041a4f0c51d420d93e2410c52641f7834e159a0c3ca8d278628ca00ac217155e085c556821703ee02c4533848f15561a741c681870426005452483b10add00562f7869d0c2a15c41c68687041a50b432b908b103a223c00a84d9095e3ffa109c2131599123e1c68ae10d0e50b45294217842e2b2c0fb8217091e29ca26cc6cf0d0e14848608596891f2b142b886a3154a16f41828a4088e33a3474484d31aed085e10b8ac7016207dc10b8a71152e14dc7d0882b1fd22b0c1fa87f5285e185c2d5820908e20e149338abd0af6287a238c4710aca3a341d1857b264224147604471874a15947464217842e29bc05881f7042e29b430a818714c614dc1fa8fa10fea3eac41385ab0b6616c4384870308e20e2c535857b141911c67d088270e1220a43e6882b0f6e011c29b85ef0d3e195c58e865d0d0e146426c84dd264604f420a87170a0a3a3424787d9074a1654238877b04ca1c6a10bc1f7042e137e51e8aa107624f0a10bc38d0d3e18442f782170a6e3e8432b88270e122c7428c8fa110563fa43438a351162125454f93c71e22185c9b889ac842f0e345468687285a28ca0fbc1f7155e2ab426f8a81071a295410b8ae28b531a1c2c3d42d146d137e5338a3707621a842e942138d0e50b452141f7816207dc5658a7311ea2b2455285210b2e205479088d90d563b042b2821313ce11868218a4083ef02c40fb846114e1084e31682130b5111863558575152e234c7d088271dfe404c230838124ce0e1450f8fff1d8219fc1ba446186da42c44f293eb137107de0fb8a6f14c629947d086870a4222520fbc4df03ee0e341d88a331f42209c38484610d0e28d20fbc38d0d3e161c1829017285a4f0c2e888150d0a1b7c28c85d311d22bbc78881f7256d174e1c692d51f31161e1c6869f0b0e291c29b8efc8b0f0e342b7c5ef0c1e3e6484588270cbe47d226fc4df071a1254a1644df871a28cc7d088270e121254230c20d08c22a8224ac6870d12284a235c38d0bde3e644a883db904e1c244394085870a0212058c93d013b05a4058846b07b6027434786a922e21b0c3e485ab14d20d4c86a83ab147227745598305219111ae84b80b087b705a40588495156e29a48b889dd1472410c3cd8821041a2a72146c60b051a116a1e7c62b268909f61da827c862319e436340b1816224f216fd36d156502c60b480b083d33a746be84d31d4502c65348ab9016207a4137c5270db507a655381e901621a3c29382df0c0a149c90393eb2342456454890cd0da62a7450b8ab309620c0c346886083d32a9c05889dd0d3e18fc4ea85271f2e209c77f868f05be06f68218a38816b17f481893fb123502c653480b1016a2bdc588869f15d6296c1d88305092a11ac80b85d30ba227f43b586830d1a1a2c3138a27160e15cc01e85c10e9607a44e093c7049e161c30d826f0b1e2b6416b83ce816b2ae41c680b1013a06f418880b50d0e1bbc5258ae70e9618542b743118d26137c1c683a10b761aac10486c903620d4c51c83050cd626620dec4df071a06c41ed942d1412419205ad42d147102c655c80b1075602d45428a7f150e183c34f8f97104e1c240de93cf0d0e29f20dec52114f902d655b8ab501620eac1c685ef0c1e137c8458687153902c60588ab9092a06c473f8bdb1d760e941d18311037a34c431980b519fe439a188c4df0622183c2f788112116209c3438eff0e12206453e41bd8c3e4d640de45bd8d9e1a1c25890c1041915be9e389bc881751ac2e58bf1087a11fa1edc687081502c604e86ab092a15bc1ed914d0c5a203434986c30b5616f42dc836b016218ec31a8ab48c772bdc5888a8714b62c1c80983050c762baa31acab90bde137c30786350d0a2a0c91886590c7a26cc16b90e6901b12541d181b11cfd0f6e2b789d51cfe0e941d1832f20be0f6a2b7c6ab013a1b1c34983a31cfe2ad44ea856f20262c4231dc68b0ba515be04e880d0dde18ec57c8a8915da1ba452e8b0909621a9c182856e8ddf1a1c3428ae48c77183c26f85ef0d56453423086352116195c40e85ab102e1f7c84489d3080e3be231ac60f09be17bc84584610cae205c40e87df0c7612247dd43db93aa0f6c31a8a89161e2c2452e85ef0d0a0c14387825113fd18d626f863f0c6a17cc377480d8d561a444ef46ef8d0a422a12ec25d27b51b8e3538305101102161da80851019194633c91a68c0b181455a463f8c1e27ea2cbc38d0bde1b8a24acab7071a29a216fc38107121bbc4d842bb98c6194475041f58f36))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5a483884cb0af6087c1d18cb310fa141428884df1d39181635686048cdb043c0d84617874619721adc1611f2508462a48e6a836347340d841c1869a387a0d8c0851e0a19b41ad80850382049c7bb816909b207047958085035a4e5c6e686090aae39fc226863f0361070630b835b038202148ec8a00838319b49098cef04220d6c04284cf0312070432e875f0d06155c32e8dcd1afa34bc702844d08a20114405822b1d2e3a143a0864981a64aba30bcf0501090846042835b1402143428581690d5a12cc0b3890311f217f427b81eb048a46fc8f4821109422b5c7e442118bfa166c207845b005e098c32441c18c2e0704a098e5c830708443428183030230b2342cc6302fe34ba1adc0851e0a0d6a0e0c1c11b7d185e6df81731a410d6e042868506b6068c30b435b82d213643428085099e062472e8e370346069c1178d7d06b639fa342c66d010a12bc0c485570cba1a94226816908a213647428e5d1c6e373443c8e97084218fc472468382d21362336c169074519ae226865c8cbf349462c81711b8519763048659a56a31240be8d088c7f19640b9863e8cb33e946a446579b9a18fe751854d1d2d18f675d8eb50a923ac22dec1711a85100e20185bc8c77346c6d981751ca918d66c08cc71cc2389c3cf8e3a8c5b03ac71f8e19054632da30fc17118e1185e0208a008c2b178481d42dd8c4a41f4329413185ba04c468d4611863638ca302c51509e1045608b811500ea4a822f8c17902ea3002257c6ad024910062008c1b095e36d22ebc05107b23be21adc13b06b5174e22c93470dce4d3a2dfc66d0ce213c22dec2530b460a4a1adc34906b516ce09383628b5310a470e458781ba161a2d2c5491b5d168e8738f7d0595050657d90030281165e30585f5231e438c22d4595a5f2120a2c9c1470b49161e23b848a828305046dc457b97322fca0a0c141028a34022b8c7231efa3e42247c4270926402c24744df89be4b042118e80892b12546e2456f8a1a142c04044df8a2215bc26f85058a0a33ec0a18dc48adf109c2108e828a23011c0218ca88a0b051c09f8d2689bf4b043e08e9b08d232fa262cc23188112be7978cf8892b349c0b88c5a824b045c08a910f0249123e2138502891710bc256447189de0f742788433237111ae6b0910317c1118603b8cf4882b0574289438f80ca2ed21a2cfdb158102168e68084862f12347854085862e285418b8a1f049a0e3c2958317068a286c1fa8317010a09342a08169074628341c68e8d1af22efc20a84131d3601e403e854f03ae3a4c2aa8dc8868b0c5c1a281691fe6283450383ab2786284a1c7c08514220c5e1c78aad049a147c1a2816922e2412c53389db155617bc18b8a36871f11841c7834502d20e8c621846b20962b1a235c24d0a5602ac3ce8e9a88c305a41d1838f049a0e4c2958ea2871f021454b8085049a122c40d87c711a22a321a2c345142a0d1450f8345010a093428f8a2114223e8441488270f8e1c248528a19071e28747f38a13092a13121c7cadd14250e161c6885e868b05a4621824d070a0bbc1a24385955e2ab453386890b0d0d160428169049a0f541c28345152e3e8441487c7071d0d1634f90c5102a074c7d086f7068a298a1c2c24d08d62b2a1c1ca9907ea2b12042cf2d010909c688a8383141902161388385049a126c7dd816912360fcc0428a9b13b6299c37a83fba39a2ab2042c52d0d3e021479387cb0f9a1f1441488d10dee270c1da8a0c871f2344551427188c209c450a89af15360e3c08384af0752164a138c461070a09c49e4816921ca22dc1c0848f14ce276c13e869d155109c63058461070a09345568aab142a0bbc13885ef218a20540e983fb14ce0e8c3fb8bd32342276a1fdc90907f511862388461095f12bc9e4446188e209341c2852d072a1182238c24d070a14b434f84df279205a48728381010a11c45068f191385137e12683850a5a1a7c5fe91a109be20540e9941721ea1bca26fc52d0d3e05a41d180851d4611c45079429143d13762fc883c89b3310c506838d143d12be0b4839e88e314b434f810711a21a343e18fe303a629bc46489e2810b0214532446187523a8a1c2ca21049a2abc1c28aa511a21f0c79089bb071e05a45398303049e0dba1c2c47102d229cc5108385155e093455290e511a2279c3e18f2108c104c60988e328953012c02880ae891f182c0b381630c563d7c12a8f111df214542039027088a11f2238ca21049a2b2c28f8aaf08d7431440d87c711a22a921b6c36d15950be617c864c8803314c68e8db487f728dc7d989da86db0e4c510427187262852126c169002907de31685a2810b27640428a12816717c416c824d04e100568e681f714e202cc796801481670054058937d01650bae349846a842331d4750817d1a8d080e6348eb902fe34d20c3d0f71a2102ce00a80b103ee02cc5018acb0d9a2c047cb8f01030e1fbc1fd418786da061a059c4990c561aac9ba847d080e100477c8203039218ac24180b308fa1aac9ba84071df2080c667856a84071aac2df821124c907de058801503ee4d5c29181af1fed07de00a80b103ee127c17586250a464c6c7608255265907de1018ac9040629cc10181f7155d11ae1b586c683ef17bc52086a7060a2a9434381f6829f053c8d34217860a42fc3c083508407080c53784df1555) (ReplayFast.packedGroup 6 0x150428490fb140a01cc5c780a116b9045609582130bce177c08a844d052a007433a85730af219bc3628f8b248219f419e85df0bce0a545ca826d134d084e09585e70bbe04542268295003a1b0410941158256007433e8115052e0cf433a85e30ae6177c2ba866f0ca611f43624297822a1efc00e80190aea15e40ae86c128ee0d7c5e291f1074e0a5c04f895f1e2a243208ac12b07c61efc00c86750bce177c33786c524120a4408a923487c7452c00e86c1178a51dc1d3c019174a0f842b988e112b9084e14b821285cb238449f40a1974a00e4050813f203904ae0958bb085a32e941f0904882570074920812a80831424020412b8cea19bc09586c50b56006433e857305a2482449f920716ca2512168c12b0cfa0aac00c8bc912550a4e0208f5083632e945c78bf517fa2d1c59984211ded04ae00e80190cea19bc0ae81b10256210c01f412b889a1b0409582138bce177c1498ba507c215cc34141b1803a1b040958019174a0f842f185730bbe19340d8895d178a504c22d41b1974a40dc5ce401da012480c00e412b974a0f8433a867b0ae619bc11f832f229d007600e81b10a8a084a00ed20705a219d433786c30af215cc2268b210bce177c00e82951f160064095401d8ae619d433786c30aea403c83982471642113400e42d1a3fa06c400c893c852f2e941f085df0af208fc86b421380322e941f09205129906c6804856b0cea15cc2ba866f0d86403c253907283172dac422412b974a0f84902946f12490066095801916e20064095870f23b2177c00c812b0e1e178c2ba85790aee194c0d8818b0d8247c45e291731abe03645608be5081e24320c5c18b025619d433e85730aea19bc26a86c483630064387808503a1062e00c870f03162da42ef812b0e1e00648ec86750bc619bc32982970d8a51b46af418b831600645b8812a83170064095870f23b219d42f1867d0ae6177c2ba866f0ca6062c0d8829704261b1214bc5e30032177c095870f23b2194c02085750aee43ec2bc86c123e22f1414b418b87c6006600c9241025503f6020851280af062c0e2401980ae19ec00c858d089a145a00cc0190b5e04ac38780570876010400c84150cfa16cc6b3890b1101006690382d101fa015c2f19055003204ac387804105ca027447c852d0a62012c41888dc85cb178c82a80190aea15dc095870f008243ec21d86750cfa19bc46f8487009607bc06e890b07460dac36282ab1642221a168c44d00af04ac92082d102561c3c33a85e30cf619f42ba85790aee015c0d882e500821dfc285858d067e0dac5d791f101ae120c1d342e585ca03f4095883b0e1e015c04e85e320aa0f52172c70f00ae15d42bb812b21f606c416886750bc619f42ef85790cde1934362835f23e2243456088970fd62cac1a14297921a2b0202bcba507c20b445ef812b0e1e00e433a867b0bce177c2ba857709e201043bf850b0a1a16345d7805709ee103c5f2922b01ae496468c829b05ca099410f8ddd24f61c0c11f866d052e41b44ad8f7a89e304ac38785e320aa13c400c42d18d9a04ac360870f0bc619f42b985df0aea0b4409585e320aa006438786db0b1a03f4020883b11bd1b6e09585e320aa006421f86c10e1e19d433d867d0cde13c4020877f0a1a0cfc76f808724121b6a278c83b11be2ff226ac33d08fb0904a2d42d1836222bc155945b05a2194a095c6750cde1b1c901870f02560f8c1c788f887c71c3c0e8412b8cf604ac28b42b78a5a14c446e412ba40e15cc33a866f0d8615d436383e3201e41cc1238b210256163400ec8b916ee4b7c5a7801d16d60ada1f1c7bf02571c3c33a867b0aea15dc2268baf23fa13c404e812b0cf619d45d784f123fa2e941f085e30ae62e1c23e8b6b22662bcc4778adf159e0f8c5148b6f01da2cfc5a18b3d166a13545a0474b8982043238dc6c320321b1a352c1590bc6177c3528f52856f19d433786c30d8e091c38d836b056e238a38dc82507511c5e19782928e1f19ec7ff4703808e01145b146638516198a373c29f123d1b6e2f185e70bbe194ca368f468d9b19d4337924124061b1a352d33d0ca651b2345c0f90d291a26010806702211a1663d817d18091a0e470946f136519b63368b7b02762d7a336c139028a2d9a328c62720dd08563918e8704290d1e8818d6083830d1c1a481c087670ee41d98a308c7f1a4c32846398fca3dd230bc51d13b117c68e989828b1b2c9458d8b7d02fa2d2215dc58d057516ce5968b888b3b112c9c741c7838e2d840c88197185e355a0e3c1c70be23b5212cc2591f61164e7158f891b0d15f601381fe8aa7164c2ce85531b7115ee0798694895f0014055420788464c32093d00d1f2a081a042c085024e06c428481cb095d06c60d88af1024d12be0d186ad09de16fc27880511eba21a2093c085238a049c0428509095e01042ab8127036205748388085095e049c28480410cba021425781270a1201040b484d9120623e40d886bf0d5a4d94360844d08aa1144789926b0caa373474b8e371c0a3a94742863f0c7215f45824127810a1ab40d881270d1e1b0c12385b32251049e0b48085095e049c30b4511982e05f461b45059a6605c46ea44df8a96350a093c08509be049c2b5844d0acd137e35681ab2251049e04281b10cda3c1c8e2844d08a21dbc28c8461099e181426381270b66)) (q (ReplayFast.packedGroup 6 0x35b472b88c10a8e1d4449e87310ace04249208d1a870f0e1c4994357823a06d472a835701f2395c2a3893d228a159a1abc11d1f8624ba08ece550f7606d431d817b02f238dc628926301e6047433087ed1f8625ba08ec1b50c7604745a98d6c823b06d431d8e5502f638dc9318e33010a0ce46258dff062a05e462888cb196e031408e83731cae151c7838014823b046471981450f763f0c71f8357023a1e341328753268246140e248cb8cd20b3492c8085035606bc6ff8265062a35b408e8e3e8f771eec6b6818f1cad1eee0c48e570326065465b8e3f0cc21eec07c90750116346c719816f06e62e1471b831912551eee3308669041d1ce609c813f1ada198468d457d889a15f472a42598bfe09622bece570a862a720a6c1591c6605346b6815b1ca6054c68d807b01be32dc39c8e4f0abe395472b84bf0332134c1a3880b06361cf46ff87310af91ce603d8541029a056c0a98159026a037c7298d1b0e7212fca0584511ca91ce62138f371c6635b44658dff0e7215f66b087bb062a38dc7a5828b0af91ce639c87db1f8d232e07791550636501a463c4d316e923161238bf09183151c43f48bd8a8e395a457c5551cd922a62a6854b1ccd0a2663b8c490a9631ca044c5fd0c4a22e4044828923d113063218288835306a45a684c11da10ed61da89309137345c1de83af14e5225e25f84fe832f065c1a68ba924bd10fe21f8081048e4fda449ccaf0696324a448c813106919b63368a60911f02ac44148878a1202aa441c5230acd22061808fea90fb0d2c7104347868e202a19bc6ad066e280243cc04d1bf121ce356871a8fe3021449e45d18ba2405c3f8486d827a03bc40584bf247921a6241847f0c5643ea430cebb1bae063c6c345df8bfe177a42fd43500612136188833e908f3acc75384c11a6521168f7833e907b0b644e8483ba12e250241bc77f07a120c63548f0e904b167441a4819a07a0b243df481782d211f2409c0f91f05204635686930d8e0c8c38d459d81ba417200bc0170b39096600b8258824f005c093463f802e18fa406c017271d200600b921e829f005c0a747f7802e2002146c01705191fae00b88a8865b005c1964133802e04ca1dbc017076d1f9600b942a86eb005c1ba4289802e0a222c7c0170b1d1f6600b8fc48887005c22141e5802e07923e7c01719e11f2e00b8cfe8f8b005c7eb47bf802e232a3cec0171e650ad600b82b484f7005c13d4781802e4a8a3bfc01728051dee00b8fbc8507005c141408d802e02323bbc01711891dae00b884c8ebf005c972471b802e4d92387c01728211c0e00b92f28df7005c9ca46db802e4682366c017215d1a9600b92ea8d47005c8964685802e3f82341c0171f350cde00b83368d03005c976467d802e2e0a044c017011119ee00b92548ceb005c92640ff802e03fa19ac01706690c9e00b83268cdf005c8fc466d802e4692334c0172345193e00b91a88c9b005c7ab460d802e46aa2f4c0172331179e00b911c8bc7005c6e945df802e3d822e9c0171eb116fe00b85e88b67005c34042eb8d5a0baa2d7c3af278516b62f085e50c99129e2538c1e8b1b082c6b44579877a475a050c669014115de23e86f68aeb17fc12982e9187a49d22b9d0ff264115162a0824c8a0b14146bd8193031e3242282cd8f1bd9129e253836689e71a1c49c44f1871a29ba143c017050e079226dc23b188d13567f9925127c1129e0ca819d090f1a1464c447d92320ef449743e38a0a319a188c67306210e9e4c2839312d5015e09c805686b312642e9431d870e183208ec1390239045609c8114830f192c0c342f181861bea036c2f100d9009609d8024803b142c00e42e58a5e136a168c5ff1b550a5e293922884e7158480a42138ce237a20d8c2730eed062e01c8882817b051c05e411d831a0472095c31922a504560c688d481431a8c3e740738ce221a201fc0d11bcd00961128358800305fc000401d8b7e3d7200cc0e90876347a00bc019002e2dc4168801d002e2dc400c401d804a006600e84f300a2013400c818a803b005c039803f002e00740739179201100fe01f86750cde1c6a01fc017007e01ce5b8801c807f402400b801d01ce0c7200ec2d1003a009600b855d22c61efa00ec66f0cea1b1c33a866f0d86005c47c86a4802f04ac01285730af200fc33e801d067a446433a866f0d8a2c8400b804b0361007600b80670042044c0129225007e005c0958019106d005e01286750cde00fc362801d087e293c09580170cfa0cfc19e8157174d005e012803f149e04ac2ef8019174a0f8491291db002e48d201fc01d007e488c3608019174a0f842b982e4807f00942b98579025619f40398343223215d48f885df0cde007412186c102ba00645d283e10cea476c22d803f1e2a15d4486884680e7009400e815d20e10096095801d174a0f8433e811520923cf421d80e300e6009419f833d02ae4c02012c12b00e62e941f0811520923cf4071801d0bbe006433a85e70cde1b149048291246a055c0124073974a0f8408a90491e7a038c00e843b0bc6179c2b985df0aea057436089070c9e01cc1af836b119a23044638f231e1a16b45a2886c80e700740ae8ba507c204548248f3d01c604ac2ef86750bce452c1488025003a04545d283e1209210ec0398f07082901ce00e86c1120e2eb400c85750aee) (ReplayFast.packedGroup 6 0x4a4438940f581ea393a1f2c44d08a2393c3248e4485a7135c72b41f196a6083a01cc03909a218ea01cce49007231440f88db307ca393c20d82d287cb07c46d9803918a239242228e4508320b4a1ebc6ad0d890b4e02385651ada04ec1a9821f031206940d38cb71f86395c061887108da0b4a0f8c03918a200cc7248049008e087c03d8189028a032c0f88e4f088a391420c91471a36083c6d141f1819600cc7248049083607c43e080f58a9a395a01cce49008e11342288e4f1c8a0f5c6d9814501a603d401c43d79c92011c2b28d6d027607c401c81a51e6d07c672480f588ca395a01cc049084200e410f87070f5a1eac03d807f00264a543e0818b23c5011e10f807b00ee01fc0c48e3317e608fc1238e191bfe39640ec84d11b660f943c685891c9e07c4724804708a2391468a83d707ce1ea43d087690f5a44fc92e829b08c648842334047a422393c0698dff006e386402380131caa04748c282990272051c09f8d6d1ca6346c07880f516f234549a3858b0b4e2c0a0f8c1891c6613446d985891c9e1e9411f8dff006e087c12383e50f1a01dc03f807b17e6386402380d31f9e1d542bf8e5903e21144a1c457f9caa04742bf41f19c66091c1f2878d047e37fc01b807700fe01ec5f98e19008e13446d985891c9e034c10f87a50e221d6c0c481f1062a02147e847a58272051c09f8d6d1ca6217468d45899c66091c1f28449047e004c2688db3089e1624226811d1caa345472b854712ad1e3672c8429084a393c2248e4487cb38cc26883eb07ca395a1f5cc511b66083c0bb92631c6d0f9671984d11b663144065823f1bfe00dc03b807f00f62fcc70c8047048e396410f81890f1a394c1f28425083e391472483d9048e08fc03f86bf07d50f960c4821f1c6601dc03f807b17e63864023823f1bfe00dc2688db318a2032c7e88db3027204fc1f28d6c8f1b051c215854b05311d2e09186eb89a6395a268c0130d79050e68d8417087610d42178e531c8a502c724814307ae11b426883f70f5e1cc4085874b0d1f0c5404246118d5a1b1c77987928acb068c263c01303a1114e27384e1064d004e29180130c750f965a98d1a8027004c0a68d6c87c31eec0df4347a41e35b20a6c0f9034642e209ecf151c91004e00985230c7502a600a92c910d24a12009c0131c9e131c65b8f37015204f468d8e5720821594724413d87c2004c09e40a987c2004c0548d1b027b49042b140a988c60f8472a80131c9e131c79b8cb707ca02a472280450a8200d409b80ef027a314406f92c7029a114c2418e57144a17940cc842d07b244e4327821f099e1f041a388e7085207ec72c8dff118a1842263c01313d64b3c9af878101523914216801307c24b421f2c0a91c8a004c9658d1b07c2395425f8e53086e0f940d28781259e4b4446b43e5a596346c72b80131c9e32dc79b90411c9202a472292cb1a360f8472a84bf1ca6004c1ec83e5099e4afc94243e5a596346c72b8cb70332004c72784690a82447c40543e1a596346c0098e4f0a82157472b8e5309a60f8465b819910161d043d9924287c3395c9658d1b1c9e1e049678c5108c6322c2698137091d02a61f092cb0152502c2ae8d7081534b2c68d81370026393c2a084c701521e046288c8b000239542ae8e57118e394a054c0131c9e131c2108541196e3cdc24987bd0f721e9439283e5001e02a40cc8e56898f118c9678cb708d2395a09ec17f21f24aea009c54101ce15842af8e571ca6395409e84d30dd6391425e8423098e346c347921500262212375ce570ac2394c269855f1caa150437583d92596346c263842b08923964628844725e205fc381886d031206644358cb68dd7395c2b08e530abe39542a08e49083a131c35dd2cb1a351a3e0c492d8898f134c25f80ef098e40840cc817f196e1e04628463b821e36ca2b4c3d92555131e25f86ba858342ec3a7410f9caa22f408e878d06ae15440da87bb023a0d5c08784c70dd615a472b863b058235b407c914485830b04347463b827e131c21d8357021e04743dd863b221635b45f3810909ae1cc4724875100a206fc060836a8c771a4c267863a8dd724b40588693099e480c68d863b97ce35b405b84e109ce38fc81a85b2898f0d5c08e8e550f76394c2638d6d1cae134c4368551a406346a263ce551ca615440878357023a1eec0da80b70fda38fc26784c70d2640d43378e49083a18ec2b3891c8c7739547298551023a1eec0d58cb7018a02f2263c5671259043e18a83571caa18ec3478d6d01f2043c72b8547277e1afc02085091c6e1bac263410f86ae043c68d8e55036a394c2a884bf0ace2a723f6d1cb0ace02c2347ce3f06ae043c68d811d1caa1eec077868f10162f84267834d08c22e6470c8bf302ba394c44c855116aa39247228ef323da3c0a347cd1b027e047472a87bb0e7a1cec398874f22a215fc6b88e4f1cae2e5c2248c508c770c5472b82c186ae02dc6b6810f1a3604743dd84610582202c26784d309ae394c724815d0d821afc35c928d0996492c6b8858b1a2a253a160c357016e35b468d813f023a395439e873b0e621d3c8a888c1172e35c465b8c510582496a1abce5506ae395c719811d0a8e18ec18a81b5127a159c8878d1b063238dc1b983a30d1e077a3c6c7bb123118ee1ab8e33028a047472a87bb036a24640d781ad196e))) (q (q (ReplayFast.packedGroup 6 0x894649813b00a2335c0038c1100660164642812106321d04661827f002603345178be3083233ac9828cd2808f0c540234059862a1b82029c05119ae013464984d719d1011e033802107d1010e36d82fa807708941a58b1e807301047944013802636cc01c84c68027010c01d8e5300721ce43dd8013023a490468d820f02e611343348e371cae393c65b84690a9a263416e847f133600142578a8b0152267c6b6837326fe38fc4b492d707761cfc5f040438f7600e448c403b8f7600e40098e570a9625f201cc013031200ec6d98043196e014c6b6804502720164729803918a200cc06580471c9e022c0878e570a96134c04185870c02112c22286271c8a16fc21182bf017a140c1f587d70c723f3a041c0591ca6014c6b68e5709a600ec6d9854b00723144065818900263924277841d013a02f2023c0591ca6109c01d8db30aaa00e462880cb00a635b40c480131cae134c05e83eb0246011c7194039814600e43a287db0e820164729803b1b66014c6b68139008a043c72b83e50a96017c2814039808632dc06b80591ca6014c6b680390312020c04a806f101638fc7e1834d01da346c70c906b1e9249ec68692588147014c6b680590dd6394a04ac0591ca600ec6d980531ada04e40c4874a80b300ec6d9805901ea00ec6d980531ada010c65b803903123c8c0ab815d1a3638cc07780831c7e3f0c00d87430e7a1cec3c887310e9e222c26694551bfe38dc1668c508107010c0d78cb680b3014c6b68043196e00e40c480130106393c791815702ba346c719805900362f8471f834b1c320b0c04a880b05a6392204ac0dd0b0e11dc2fe87fe80b3014c6b68d1b01de38cc0218cb701ba00ec6d9873d0e62133471b809500b2032c6288053008632dc0c481af204604c204ac0531ada03bc0218cb7007636cc08a81af1c7d020e01d8db300a635b409c8043196e00e40c480d32482346c0778e57035e38fc08a8e3302ba020c40587410e761ecc3a781bf041e035c939813c8107014c6b692411a3603bc01d8db301a6010c65b81af1c7e0454719815d1cae04e40c48013099e135c04e8e4907c210c41604053808606ac65b4043807636cc0c48013018a010c041810f2482346c72b80531ada06b488d893d0e9e15343928e4f089a314494484630a563afc9cb893a80a7395c051803b1b66020c08792411a3604fc02180c50072062400980ef012a057405382c10d7e1b0435c81bf1cb2153472784451c8a109425b822d044e37fc70c81db00a6145419a40a7882e10c44518e488147020c0208083068e395c08c80130162020c01d8db3021e490468d8043014606242a683f91c9e113462880a708c611b429585311c92255484b8d78814f4a24178872904ca1ccc1cf83150211025671b8043007636cc06281890bf638ca041ce57007636cc72981470086004c2a5887f0ea61f540418427014d020e01d8db30086394c0a3854b10fe1d4438e810f018a393c2268c5101060252053c503099e02c2021c03b1b66004c08e80431ada06b471f8e57014e394c2a5809d099e03dc727844d03e103de2a58147084e140c3ea92d6814f010c6b68e57035a38fc02680850d2600ec6d9811d0146004c5a98d1b041e05cc2268e371c9e1534234809d09ce13849cb8d511dda029a021c0850d2600ec6d9811d018a004c0218e3307d6113472780f71ca6490468d81731c6e0c8c72b90410a9a1c3c72484e3013903de01d8db3023a010c71983eb089a393c09c818900261554213809d099e140c3e8873b10161542021c03b1b6604e40428315023a03140218013008e03dc9208e530246393c2268c5102ee38dc19c8c4b284e1fcc2228e44824704e40c48555084e02742678123204a140a07bc04706a600ec6d98139023a062468d820f17c21d04395814301ee18e20a1c04307c903de01d8db3023a083c2268e4f010a00e40c482150536233c72b404786a60464042803b1b66047401c834b1f863864023820f042a0af416285e8808f395c01d8db300264904729854b066e027201dce570d76069465b80471c9e11a479b803b1ca6056c2b28d6d00720624009813701de4104724805108623c549528c5125121ca439f811f099e3ca2023c1a71c7e069465b803b1ca6056c2b28d6d0072039c21d91910102386416582a310cd00ee2b28d6d0312004c26981a5034e32dc023815302b2346c405803b0e7a1d04727871d0e5603dc628857d089a11246b840f79a3638fc6b680390312020c0618b8d032e0a6c70c8095042a021203fc1db253d011e96581a71c7e069465b85651ada134c27c80391a3603bc01d8e4f01ce050c040919110f2386416582a310e900e6009807700f6075c72b80391b66043c0238b4b1a3600d47298149043e0624009854b117601fc0d58cb7018a07143a987550e2a1fcc2138e45088a393a03fc0391ca636cc2a5807f008e0d4c0098fc3147101fe5a58d1b008e00e472981490312069c0d681af1b6635b472b810f196e134c2a580c500763fe4727873b089a1d3c10781be807301ec03b801303ae011c6d992411a3600e46b680ef043e06241f381af196e031403f80411c6e0c640b98f7280ff36cc72b80391ada011c1a983572482346c0a2807b00fe062400980b10a9a393c2268c51041e0b0407b4039807203e400443e79ada04ec1a98e3f1f86) (ReplayFast.packedGroup 6 0x6f60f1938913ba06f40b48a68837b24f40428291037a0e2487689b0837b02140de87991f0228e41d690ed212e0b7c4d84291956e094449e8085071a07d6349879d05fe3c1c1b7851903e9095674a894281430954129860b243a0a4404f81f900c9024e239811b0a720fd4050405d873224ca006c04504560c6c7fd810900ba1cd4006809285f712ec01842f98c5e1a0a17bc49b0c4a17f417c88b885e350a428d8fee85d714d483d42e78c5643f2026c04d1b7236dc2a48dba815f0ac405742dd81ba1f3a169cc9f0a92328a166c6270bbd0b162f285e101ba178a160c8ad06b1023e3038442800f001c04740f5800e03d215fc007087d00660038018857b001c17542b7800e22d2158c0070add0a8e0038596830f001c0c341c9800e072214ec007094900a600380288517001c2484285800e0daa130c0070561097e0038368848b001c12241eb800e07aa12ac00705cd089e0038da08443001c8134073800e01ca10ac0071779083e00392a483ff001c59c41f1800e21920edc00715ad071e0038f10836b001c20441a9800e0fb20b6c0071df104f60038ec48253001c69e4113800e347a087c00724ad03ae0038d1081af001c13040af800e04a2040c00719a101ae0038cce80d3001c6664067800e201a018c00700610196003808080a3332c725404f99963932026c8a9115e39a2025c04b1d661554757404b8a961fea021c6930f3900860038fb70c46386a00fcdb1021e36b2003c01f00960144003847f1155007e003805100962562003c06700ca076c0eb8007015e076c010801f027a4ce443c8857000a4f22010c13d109e001c00f884300ce019402180850a82473c00a40078352071c057806500d612b400380d70042244c4528911027a02bc42b884300a24fd40b6887680430194010801f00ce010e0eb9338804302bc032806b095a001c06b801f091204f44218067009e012c034885910b6212c0da85ef0c1e0e344a8829d0f2e2122003c065015e007c027804b00d2001c85182fd05960132003c0af00ca01ac256802110860e3c09e808507521b6c3418043000e2122010c0af003e210c0338065009e00840258069071e060408990a326520bdc026c01301d6218c43b401f891202bc032806b03b612b4026801e830319ac2ab404d81ae210c042869300a24fd41d58169120601341249032809b02bc421804d1226229443b891102db1bd4474404d908604f40c5804d122a229c43d88ed0dd217bc3439044809b210c02688e311d6227c28f8384809b210c28e8f0b114221d437a88f2803f02bc0ed806500d612b4244813d00ce0144010801f00960134034885702de25f41b9944310b606049e4816d10a613bc785885483b706a40e3c541108607160b48f05002906a609e884e8303019c03589030a2504f60ed806700ca4aa2057c0af00ce01940e6813d0a8202bc42180510096013412684ef090a2dc44ac88aa827b0e3c05741238ed60cfa057c4a9015e3c14057854103b6210c126884e815f02bc0ed81c710861a24481818b1ace04f409181c4827b210c15b818a815f076c0e3818100ce0194034806b28fe04f401e81f1015e210c032806b00ce01a4a3f813d03b6071c0c081f103523c1c0c58d6705d906a622684510d12014402589031ace06a445841f19086214446d886f02d21bd444e41db8096013441a41c7a09623620e2cded0c3e35020dac8430a42214a0cbc3c50029062e04e897c8303234c0108181003e05bc2938843010a1a4c9dc4181908606048e8808483034744033806500d201ac0c0818b073651fa0c5c8430302019c010811300ca0734025804d109e149c0e3418197ae05fe1be86a482eb14b4a0b834482db216428d885282873ba4a258ed680870194034806b0c8a010c256413d84a60ba43138f0c826338841a58e5c807704ec01d4007809e012c026800700261b9c427412f8c061172091c8b109f622da057c5310a6e240c477408f82da05ac31285f90b7e1dfc047825f080a217c0f780ae823b180c8674119a7423a8a08ac2f51702004a087c54d0b4903de9f886dc81eb1a4c69e85b281db182c12a85be81af012c0289442817b182c2df40a7871a4fc48dd40a389b202564a2808389b20e1c26c892a80b335e48bb86c280ab022c660405380822042023c66d09ce2a2a011c0f108a604ba003c84300aa001c6618065008e32ec0b98181194a339c2919178800f019c035806900ca014ca3f8265008e32ec0278caf009a324c010802320d6198c1428c85194e004c0ec8007200e04248a08802800f013c657802300a6011c65d8663194e07640268c93004241ac642813701de019c035806900ca51fc142801304ca001c65286d11ea615040c48085062a3d1440180150eb2133c8654007809e32bc0118053008e32ec3318ca704420134649802120d6321409b803500ce01ac034806528fe0a14009805119ae001c0da80d102ea339c226845119ba25646698ce92136106c3e0818b1ed1014e608805300ab1a2464240539086011c65d805119ae0134649806502fe05c46738ca522f233a42af847f0aba135c4ac84ef11b9011e0238689190a01346498053009e224c090813b195e0894854404780ce00840118069062a011c65381ff00b20a2c661831900a9016603483150046011c65381ff00a6013c0268893195e)) (q (ReplayFast.packedGroup 6 0x373406590b500e2318c22684491d42130c7424071801e35f40018d2f01de04dc038811e819737340078d7d016f063c751403f800600fc97a8180807f4bd405b844d18c63a8c0078d7d1b9a03c40c78e8f088a3a142268c631b9a032c21d80031a5e003c6be82371ea2105472e81191d4a002c5ab803f220a11d400983150ee60a0c09341199cba000c697800f1afa01142128233031903c66e6800f1afa063c0018d2f01de135c0389268816f3a8c750831b0e5a3732001d2cb000501862a48ea28007373475180030a8215342a58e971d3a10ec3bb4003a482000a005c00f1afa1b047aa81308007220c00781e91d3a35f46e68ea3031e04e44be80b109de000c0058e97088a11347428c630846032c18c400b801e35f4751818f1d3a07a409c80d3084e0c62001cdcd1d3a24f40078d7d031e04e402282bb00c211242168e9701a6109c28187d10fae1c9439d806f0006002c7e79261043e08ac66181551a3101867508e9d1d0a12f454e400f829a003c07880b700c204b408c893d016e0534441411991060272030c0b701e2003c0a6813f030215ac0308119031504fe05b814d110624f4078c14d1b9a3a8c2a58e9d0a9a3a5c21d800f0a820e22075c0d306de3a5a05bc00f241d008e8428f031de6445c8f683ce801f008c0078e8f09d613a405b80eb273e3cac0788693064e1b1a075cea3029a37340118e9d0a960c8454e40b79d4605346e680231d3a152c19084cf048e02dc74b8449088a0aec49e40b7828e034c247400f829a37340118e9d028e3a8c2a584cf048e107428187d10fa61eb438e876707ee3a1400780b71d2e3734224844518c60aec71140b7899e091c0118e9d083a05346e681471d46152c28187d70f66034c249406183561984334865c8047139474784e109ce133c0a68dcd1d460cb409f80b70a9a151c74b8ea122ca03140118419009311147424023831201240a8814d1b9a008c75286c101d63974009822f1b521a3c6134023831210ec0248151029a37340308e5d004600646978181002608c46d140618b5606241a980610d8a1a4c04240c5819609dc631406184660124123814d1b9a01846d487b51c6e0ff40748de30b22388205bd165016e3a5c0a68dcd0356330c0628144816f0c8428584e709c20cb42728e8f02a2091c0a68dcd1d46034c1c3821f070a25f49d081951f7e39fc009860d016e1e8a1c2c321048e139474784e709c20cb40a68dcd01a60e1c10f82b1091206249938385148a02140f181ad0cfa2b6c73f83b114ed0cb601a80371a5e38141968f2a870f106c02487c08643053419085090ad50e1620d8247029a1d5c6e64321829a220c0a68dcd06de15048b28145829a05440a284cf027e0c820a2d147030104fe0a8814d1b9a051409f8e5d004634ba1b7c49906dd0c860c48247029a373475181bf0e9e1d8429f4247870a0c841234385829a220c1c24247848e0e1c2318ea309ca3a3c236859d19850e1e1c2814d11062a2c1c2814d08c63a8c0d58cc308d211b474b8e8f085e1034441855b2645091e0a6838508c63a8c74b856b08ca091a1c2c385070e02c41c2814d1b9a3a8c2a6854b1d2e3a7421d838982a2144a1c3c4f5070b118c0a68dcd1d460e141c38e9d0a9625f49d081950a7a39fc07d905315710e1e1c284631d461394747846508da3a5c661843b01190e160a68dcd1d460e142a583211d390e165a98a9d06421ab469784631d3a4e7c25f8ea1070a239c2cd8ef321310e167518e8f08ca111474b4321864206ac661436f81a2032c0628e3718c6330c910844f0ce90dae23b8e8e86d311149cf43219d46118c236824786423a3a115ce5d0456091a1acc4bf05663a82123c2471c090d5e1158e5c868f34bc2a0855f1d42060c922427781a603440628e971c6e330c92c860b04ee19ec33a9220856b151c2a68ea1089a3a5a0c6cdcd1cba051401a87150ea601d40a88d7d1be206346608e7f24b60b0c43e8efa848f3974112822f0466388471b82b51d4905961238ea50852107c74b8e8f02ca0c6a0e7cd2f0ee60cec0e78189010a2f9a01dc21f00d208fc1208235002639747528e21084a0d2c01d85a9019a3a5c2268c6282cb239c77981650c06171491f41f188623fb42728d7d099e056c45f8ea3021e3c5463180e701b23a5c661939108d24a24394873f10161dac6974187830e07c436d85a0868b10742118e8f07b23a120ffc429084e3a940ff8e9c866f10f424e8064847b18dc8b44069847a01a218dc43b0ac23fb218cc3190a0507861ec92f1088e4a7c0f085be86331f548fb42b38a4624f211bc43b0e6d06e611b8068836f10dc0ff930513de09040ee820f243905e64be866103a205e40ccc199036e063c0c98c310cd232320dbc6e50cd2319a0cccdd51aa630fc0cc8669193505e60e8866112fa24f40bc92411bae00cc0dc81b702ee063c73e86e51d66498c731831b063208bc1128e3d1c520acc97e431b884e10747578e411d510c6602283191df505e66a9893d02f2360c92081771aea25f404880f31b0a064c646808b02de0c6c83c905d0c661c143028aa70a762ae218dc07501b6045c6b58339072e245c4d8431982364b0217ec2fd077a0ee44ff42fd93960efc52e42dfa70a39d20f1d02d03c50a4625a8ab683c7425c0de81e3053641a4825897d03a222420f1d05713b9) (ReplayFast.packedGroup 6 0x43683c906903de01e4905410b8bfa116a025c04b1ba2265c6ea410987620c1435085d081071b541d180830001041603d807d1f461992078c0e704e601ca077c8310799007600e828481d706940e840d389720f7a067c97d05fa05e2065c673104501260ac8048813719cc04d40c58da61b8a061c3b11e61020e36a8082816f10e42c0408d805e0b9a03fc085074d01c60de80b080df06ac82d40698f4e102a030c8011a99017e13d858e80b7372c2e0882e80af0b7c73c404982b6508a01fcfdd1d7500ee0e08592806b31a40be8d34801f17e43af85b6801b11e43df82c50cf5002e35680410d8d000e23081cc8003002c00080c51b990006005800d1986030c63180c91d2e016c0008e9d001e35f40018d2f01de04dc75181e9272201bc3a287db006a113475040358a86225a006c781034a002c631805b019e3a5c0008e9d0006003c6be8d2f01de07a41a381d08017000474e800b001a018474b400d806a002c0008e9d001e35f40018d2f01de04dc75181e92722150c0378ea10e7a1d141b487310fb600342804035801615040008e9d1d46152474b80350076105c20e836b011900ee0008e9d00163a8c2a48e970a863a84001836900023a740058ea30a923a5c2a18ea10a96373400781e9259e118c23b8e8f00761d9c024403b8002003c0f48e9d1afa000c69781370f5a1f44280403580023a740058ea30a923a5c06e854b1b9a003c0f48d7d000634bc0778137006a01140c4806f0e7a1d04398800d1f9e00ec742939f232a1a3c085403b886a00ea006c0011d3a003c6be80031a5e03bc09b84fd001a042a01dc21f04560564032400b8002003c0f4803b001600340008e9d001e35f40018d2f01de1d94007818900ae00fc6604057801e35f47519391033603643ee8e7e8077002c00680011d3a003c6be80031a5e04dc01a8045258239740008e9d001e35f40018d2f026e08ac742939f09fe1f443e9873b0e6204841aa9194801b000474e8003084e108c74b8e85089211140c1400b8016000c000800d1d3a0d64697400d80023a740078d7d000634bc07781372042042c85a8427084610ac20e83450e5e062474b8e851d4a3a3c223873b25e204840f08e21069a0d2c73f8e5d05ba0adc660400b8002003c0f44001801e35f40018d2f01de04dc5ea8bd1004a15040008dcd01d60034005803b247206fc3a787510e761cc44058be1021212c4346830106aa1c6472e877d0d820c7c1168ea48077015c01d8e8e80af009400080031d46060474b800b00be00346e680eb0a82003c6be8d2f01de04dc23284d7023e1d043d984928077000c0008609001610c401d8b2b01c2044c1ab8e048077002c0098223046208a47108ea500fe3812005c025000237340758541001e35f40018d2f026e00d4022803b198601a40c08e9700161c543a9805680d3003401280011b9a03ac2a0800f1afa000c69780ef026e00d402281bf05321d3c005873b1d2e202c2ad84cf1d463a8426b923b1d1e3a1424c90848077003401280011b9a03ac2a0800f1afa000c69780ef026e00ec0058e970ab606047518ea1037e48ec3a78e850e76202c26784d70ad23a3a005c00d004a00046e680eb0a82003c6be80031a5e04dc20d842908423a3c7528e8500d206fc3a7873b10162f84267800a80d30004001860908a2155a01dc00d004a00046e680eb0a82003c6be80031a5e04dc01a804505321c1c304803f0e76496404281af1016428c2678014801b032c000c0250a82003c6be80031a5e04dc01a804502b615842ae8e971d463a8401d93910336036473f89eb0f024b3c5bf82c318c6060c23180131c42033c00082230f823a1420d84291d1e3a948c685251cba3814136800c8077009475185611d2e003c6be80031a5e00ec397873b1016135c747843100d2246475181c9043e1cbc3928735001e35f40018d2f026e00d402281a5034e330c73f80c926123f3c15081ff1c6d01a60078d7d000634bc01d872f0e76202c26780250a820934034403b801e35f40018d2f01de04dc038803b004a01c40e5855d1d423a8c2b08e9702b6000c69784c31d0a10dc03280b70a42060c04281a5258e1a5c8928cc303f216542348a96816f056c01280710396000c697855d1d42130c742843700ca087c75185611d2e15040078d7d026e00d40228109034a330c0648469289241046318e8f258e239c0fd87c102ca1dca038c91900d300942ae815b00063d040c1403f800619a4304403b82161a3c0864025801e35f4012803b016e373201dc105004b00ec0078d7d000634bc012843708623a3c01f880b09ae3a8a01fce851d2e003c6be87410f624a04751402580763a5c0078d7d000634bc0778137006a011401f8fed099e047c3a187410f2201c472e8069004a38840dc801301aa08bc7e7841b1d1e1af40f84071801e35f40018d2f026e00d402280670d82004c75280d508520f0a034c315001e35f40018d2f026e00d40228e5d0ee601a400980d5045e3f3c95784291d0a06dc752403f80763a5c6e680d3001e35f40018d2f01de04dc01f86091d460ad40c584cf253900fe01d8e971b9a24f42a68ea28077000c01d8b71030100ee01d8e85088a3c1c01f403b807e133c038843b01ce056c032800f1afa000c69780ef026e00d4783803b12c2073a038c03f099e000c697800f1afa)))) (q (q (q (ReplayFast.packedGroup 6 0x8ce8e68a868463473457b422fa39a29c2116d1cd13f908ae8e68a96844b47345654223a39a2b1a10fd1cd1625085617e897c80ab03fc02a816e83d707ac122826281933b740648ce0842347341c541ff8d2a129a0fdd4290b860b920fcd34902f907d618186cf1052209c40487090b9d07c68e683a883df40f4883856c810747340414095a39a02141d18095000107a68e682ee83c3152c2de41dda4821dba028c83d1355013e03a80790756058431382452261007e00f804f0a9601420c8c191125d00360068818817b18bc05e41cf9f1a172c0fc92f883830c341ba41bf86460c420dec9910d6506e61c18aae836f20dc1e641b18cf21ae419f41738a9605cc612419d82c20f2c0ce41a98d5a051a0ceceb51d76152c6eb419b94c6275c1d68a32820f3c7c3578106818f0eb418282510e1a1e1c1548f8f069e0d44063822f05c50236355808c832b147c36f419187624c4478087e8831b0e7c1388000812f025c6f2418182b2370402441399f3205a41de80068153126478285230272235c054856282fb3c1444740838716020a0b2c00702ab21840aa870b1be905560cd81951ab5043608685550a9a337a0a3d1c7080a12cc096c16701e904965988125033a065464a4125996a06446d841238bca177438b8294821b336c2a58cd8809f013c6d84107a05a18bc964810d090644bca2140e98c7e2112059c9e71f5a02cc4f089c70d423e5c30d89d701d21d344ed853b000e093449340e98a5a1d344ed40b39f5a2784a1886f71f72278c34f89d71bf6276a02fc05f01d202cc2fe86528167017c07486550b76171c30a8f710c4a02cc5eb81ad07ba02d2059c05f0616195436080b281d3041c18580e9228e01d4332825d0c8605fc7b84107a0960c2c1a1805f020e3dc42f284dd0361047e35c85b2820f05a43bd83d081e3159c13040ed9776001a047c08b10d613ba02fc08f06c22e14185833d01da1994047836106160cf4320864b00be044a076c07b0cca19042e0820103ba1a92047c08f04be0d7c2e486ca811f0c2c0b4808f067e0d0c0ae8019047e3c8c36093b30b0a3dc45eb82cf20aa0f42047c30b02ae023c0748214811f1dac18586b9067a161435686b50d52023c0ab816908764ecc5eb83d1059e167424f8512811f0c2c8518f7126521dac35c86b5067a023c9d940e98486230a05ac8830ede02c2059c6550d6a048a047c0e92381022602e8817128d020e1d2800080bb01744a3407f859604b2010c4a10c4a1a049d7891b0936022417b80ed0bae3202007c67d259203d2003c97901e225f40418021130e001c303852712323f94909851d12d6041c7838d450a5a25ea003c021130e020c078897d12f2261448c800712ee27cc30d800f12f612cc783807f102a074c379869b0cfa049413a896a80ff261428d868721a244ac8938963070201fc9c5897e801f146c34387e30d3e3e840aa882709921c240b9912a800f03c44be8021130e26144bc851b0d0e020c48c800f09661d344c0869d000e260ca1487f9103e1d24356867d024a25ac03f811f020e010426f8184800f1dec00385da801f26140108987010603c44be897912f61dd44c186250936177c3bd90310bb6003c05a4021a39a2614041802109661ac433e89190e0225ac1c9837300010086078897d12f247344c28083011e25dc4bd8add0042260a047c62f011e181c40693c8811f25f44c286870a360be44b1862f0d52412c3828fa913060eac1be89650c26474c36c85bf1f3a180c62e4083811e020c8258982811f020c4bc808f130a1a1c4c3897318c250b44b7408f84de260a041c0f112fa25e40478987010625ec34f852d0eea505c4c2882b1052181c3b687c70f9a3c9c1f985270dda0e0448c851d11a23c2c4b5848922b20a5c4b180910ffa02cc4b28317260e25da041c97901e2023c0a38165010626120b2c973011e261c30385270dda0e04061896e828f261c4b9897d0d2625bc44d91bd10e6209c77f87092852261430390330a4e4e9c1ce824f12c5023e0788979011e051c4c285ef12e631840b2831d03ea25aa0b2c24f04a2258c37d8964828f25e407891c5011f051c4be897b09f602ac48c851d12fa149c772852b0a2e25dc080862f011d051e4be897b09f602ac4c286870a3650a456e881b12ee1f1c2648103028e2ca448c81d1074a3a6424a844d1839051e4c28add12ee17bc4b986db12ca2464053896e81e3051c4c388310042260c443888301e2148c2b140f1894603c47ff4147a39a00f40a340879e0a021a0a3cf0512f625e40be8165130a1bc4343814682fb261437889790d0e3c144bd818112ee14dc0a3c17d028d060629182c082fb148448c41658a6e25dc043c5230c063ffc4d188d709321174991808702020fbc32781a9257e096c91541558f861f1c0e9881b2125051e4c38985130622548be41458c6e1de209fc6930d921aac62340ad845e06740564117810a07442918117010a0734073856303a1045e0428c652566043c08b808528be060c09f808507460ea40e88c970d0504fe042852903a104e60458c188263056426540738226037c09881a703a207340ad8c6501be01cc7ff41318226037c12b90a321561e0493d867f0b4615c40938085025b18b449341279ffe0742090ce6f042239c208fc91900fe000208cc22f044a3852089c2572439) (ReplayFast.packedGroup 6 0x1aa438084f501f602e206bc1a1205a0a6c354939702d60dec07d81d103c61c6c0039335106a13948f087790edd03560dd8006818b056c0c040bd8ac205da057c52303e9026e33c809a81531ab405740a58d5a11c2049caa1014a02a41b282230126146c05e8ac9128613c40848a3c817b250c0498223015245c44f183650a361a1c27880f7147902a6a2680a5800e02940c480930a82074419840a5815229bc0528aab0446024c28d85350a662b2454a9251075611044db89431756092c05e40a986ca02945558189012612cc0e1812706610296049818921be088c04984fb0a5e146c2ac87e70f9a0b9451e409381ae2aac04980d5014a0d940e18ac904461a1c34f89430a424444049836503862b2411185cd0bee17cc37989b71576209c694870906122872052ca3d01ae064453780d701aa088c2d78aaa810f148c04382c081272ad406b80d50312088c04989530a4202a41b280631e5a070c4fa8ad1014a148c8348ce28153035c0498ab5212e2bfc11189530a4251441d580d503121a1c540838d100a43ac4df877120ae27d4128890f0bd617cc57e85231ffe02a4834820d002204043388ad11f4e05bc34a80a5054e32b422f8cd505ae16442fa858319c9024e55a80930c620af2049c0d9018a03540c48223147a16bc4e88107212e29e40498a6c81b3035479686a900c6425416240d79e0a2ad206ac943000e071455a40b983a220d204ac5e50d264c0c3618433039d02263c5922c80ff13d48b286cb102616643c9406b8a9e167a006c44b0019003e966800e80cf02e420940418512078411c403d8e4e009201bc03b191e273c29689c8804b06f44c54003804a15740ad8003007a010401b92b3021e3c1c9658183032100de012803d008200dc2ae815b039602545f99321038d01062a085070382319201ec003006e009401e807280070104012850f0006072c0e4855d02b62fcc11f804583ce071a001c03700820e5c0ad80028083009428492cb0d7e01042ae854103be06441af8067008a00548178202808b150402281c880cf15045e5820f008b141c1264041808200dc0228243047e4be482a4045804a3c1401b815b008a01cc0c88117039a1a4c06f828f060e0c9437e8677023d011601280e500d50106012803d004a51447828041008a06441e292b2808b0094782803702b606441cb836280830094a288f05006e15040ad8117032e1a4c1918f41023e048c9ec4037804a1584360850f00ce00dc11f815b021e4b2c2ae8131065e195400081830026248c1358e35128500de01b8f05004900de01285610d82143c35c80370aba15040ad8015056a0d7c33e810f0426116200ac191002a03ba01bc025006e00f6072824300d500de01e829b004a4b2c2b0807f0082381c69a8013045200dc75880d50d7e1ae4360814f101e3af46c38429008a04dc170407f807a00942a0815b049a3194959875d0106043c64b8f90807b0094a2892cb0aba15842a0815b26aa01fc1268c652566043c360803d190628f40098203022a0ef42f8407fa6aa0094009803d04a901060129451011100960ad8a2b20b21ae4020850b004a2bc4033939706be0a1406b810f01b2020c201828f02c21c8c199803500fd0b7613f82aa857b513c37e427d8a3e0e3408440498d221a4c4418049256631941b19420838b15040e241fb854a19f40f841f59e0e02ac2b141c1849a064649d80c583f624cc12389470322249c06287851245031649981fb0322249c1da8251128e1a7c12380c50a5a14dc49e893712721a1c2588995104e07d477f892b0a464c8c3b181c0818b091c279824703f6251c34f8191124e24cc46488270e1209f4062865b218509f60c88927126607ec4a3869f1192209c77f83b504fa199c7a1427d8322249c49981fb128e1a7c13e82470dae03160c88927126607ec4a3869f119220a449c84b1018907063058fff093219dc99d81c105290316062892e832307ec4a382dd127a14b415e86a3128e24cc108819112450af615e86db01050b760fd89470d3e00f44a182bd0c66193412389390d0e251c108805d27590af64a181fb128e091c49989371f42209c3848edb12560af4491912112710af67d0882b1fd24fac4a087f5285e0af20fdc1fb018f031c4a141fb85be07ec49e905705b907ee12382df123224bc0fd893885bf1aa43808933125e0c141d584cf018e250c05586a9078e249c04a86930f921b0c1a985ab219220ea15ed359127d082e03e80750a1a0af2063c083209617fc132893305be249c1288637076a091c49789470d423ecc30e8f4d105620b47c080c7208e082c4a042df8d46020a16ec3c928a107be29181ee859f37cca0e8eb8858b28f44f18ac101262a5215dd2c703050ade0b48006856b07c41388000855323dc04140938416186404940a3814634b400040e9a3de0cfc074815126f50a6612e8391140d07360e6854503ad0a5e0c483e30cc21b9211dc23b21023dfc32641778d8e0adc361417382ee05ca14ac2fb01e9009e013802b0ae50a460d38704850708ac12d825d10720fea13dd1cd0521028e8e680a284ef4734a1b4275a39a0db20f9d1cd03e509ce8e6831284e347341ca426fa39a17b2136d1cd0fdd098e8e6909084bf4734593425da39a28fa12dd1cd13c9093e8e68ad2848f47344a24245a39a296a11bd1cd1585)) (q (ReplayFast.packedGroup 6 0x68c9a540ab815600e46af40ab800612cc02e81d102ce058c04281a32482089c6af91630d2600bc35684f70bae3bc4085938303ce0f5a02ac489037a01540f1848d015607440d39396815706f402481e300ba3cb43b784af0cae298c1c6822a80ab02dc0de80ab0912015486a81a7016901560de804901461a4c35480ff000e38040e8813317760f2437d81fb0422015205bc1bd0156012424486710cee12e425d86c3018e1a5428a80b6818f06f4024805d1e5a01c48b8848d03362a34547822b14c64f0c44440b788ba02dc22c405d848e017403c893c80bb03e408680070a6a031c0c8805d01e2070449b81cd1f96249a078c10d018e03e4003853512761a7c2bb88270e12248c2fb80f0821b031c0b48190818f03e4782893d00ba031c0b480070a6a12cc356867d12721a1c0f4892f0d4211f486e85f3041a24fa07cc05d037a251a02ec24700f2017449d893d01f21dd449c40f980ba0644024894680bb091c07c89470bde3c1449e805d104e1c24078405d80ba24bc350813880bb03e4782893d128e24e40f4805d0d3224ba07cc5ef1e0a24f48298049272e249c05189330756010c12882ff06e21e6c41080f1a36224e206bd14906ba09a43c78d9b281e366205ec2bd0286362c2698ed2810f000402f827080f303c403c8c6525663ffc29186710cee02f408680d7041e1b1a03ccf0501f2021c078913320ba167403c810d9ffe148c09783f108b103e60788007106a13d429181c71c26159a043c08701e307140b482c081af000c2b14047800e42b40aa804709ea41dc337879281a34d4437c818f0326300a066c2a5067d0266305932e811f023c2a48634811f35fc7128cc51c721e7c72f4063800e049407c80b901ad011600c853504ea251a00cc27b1279005612b8223038641a2006c019001a01440c481271049003600c8145047a0d8c00686a920aa415c8c1819703f2048a006c019028a08f41b1800d008a065c15c864c801b003400c8145047a0d8c07181ef003a45e407882ed072e0052022c60b00c5003600c8145047a0d8c226844b290600348c181f500ca037441a805102464154031400d8032051411e83632906112c22686a9008a018c02881890019018e0318123072e19341e54063822643a41e54045889607940cb4019803205645ee81a70033126400c8f2d021a127424b8285008a112c222844d036e018c1e586db0319018e04281890782018c0c18013019a0b6416d808f02fe0a2401980990e3e1c743a88df11bde081c6ef408f810a0aca022cf2d05da1fc40038835011e42b413040199e5a057400c843b093a2fcc14281ff008a0f2c068818c808b3cb421d849d050a06640ff815d09962fcc02241ff87a21b6c15a41998d82057421d849d17e60f3c032828500323cb4086844b089a06dc360815d09964de40098353075603f40008d0b17b2063414c89a713660f04031888113690036006883481a3094c9f240cd819a0344624417f9ab636542a58d90821b05fc00381691e5a0f2c0cc8083021a094c36641999e5a0aa41e5417f83123cb407d817f079903e600380f912ce14f429d8f0513d103e64f685390a6627dc78289fe8123001c0ff84a701f202440cc4171832631fc0b88c0885a3471c2cd810a859b0ebc51c42c58b5e2a7206bc007152214f455c4051800e0b14166816901ae014400942cd800e0f0404142c586ca020a160cf0503210af61f9944b22da050a04ac6fb13a1018e31b8062809318dc024407f8c6e01fa049c637012901ae31b806a80cf019c04942a98552024a0f5c1eb01250aee8278092809f013c04940c58c6e0312085c10b0125017e02f8092854f194404940218042024a082c63702090a862d6809280b7016c04941758c6e05d214ec4c101250a2e5d0809284d715d4049425984b2024a12acbf70125093631b848a848718dc2c340698c6e01a211fc3b7012508b63f2809284530a7404942238fb2024a109c28b01250836701809280db01b404942038c6e3cfa0fcc63722fd07d631b859e83df18dca2c41e78c6e51aa0f0c6370f4d077e168809283b71dec04941d597de024a0e7c1db012505fe0bf8092839b0b3404941cb8902024a0e4c6a50125070e351809283831a1404941bda096024a0d0d1e70125065e31b915c830718dc8bd41818c6e3e320bec6ff012505be1d08092829f22e404941379ffa024a098cfb70125049e31b81d4823f170404941178b76024a08ac64b0125043632380928213190c04941078c4e024a07dc625012503de310809281df17fc04940e58bfa024a06fc5c90125036631b84ac81af18dc17a40d585d2024a059c49b012502be329809280e7195404940638092024c1d58063124e096c1ed80b280c7279c024c06302d20124493807301aa01cc02489270d5203640b480d70126001c4ec942905e2207c4ed8749096619f484689c280e7037c024892702d2024ca2880af02fa07e4291807281bf01244ee40d98092096a06bc063012614640248169124e035ca2880af02fa07e4039c37300e620cc15d40d78c2e12ac11640b980960a8408682d31939012605c8f2d053643541e28093110e3c140038049151e28cc08d817d212e44245e3858d1525012686a83c501723cb414d8093110e07bc78286a9212e220c024817700b2256205cc29b21aa035c1e280071e5a) (ReplayFast.packedGroup 6 0x20743ef87b7054a29cc05390bf0fc2279c817824b0baa176401486330f963c6a014ca9907aa12349ea846f0b560fcc0fb81b8804f0e041d58373217e29ca00dcab9009228e40c58a69058a2a9a00ccab900920ecc166809480170004005837316a600648518085242e059200cc001001601241b980190036147c11281690043001c13b82628037000493192410016012497081fb0d5a0ad434983770035006600092632482002c02492e103f61aac35682b50d260ddc08183810032006e04e81d1008d00660248019163a08941fd8175104e1d1c0c2816904bd006640f8749030a06ec15b400ba482000493180a3062a1a4c19c82a504ca002c00c824902c22d4c36386cb1d6a399470386ab0292420c01d8e2b03b207b200cc00b0002028c195869324821aa42d9801b00e23cb428a92cb0031006e07980070cc2074470083c91775002e00082a50df6000493180a30d26490400586cb00364b2c15280b105da028c19c8021030e02d2010c253016a113458a401b83a2009a00cc2c7028a451a009c09d019d003679d840f08661b22000c00d2406000400c82110026021400680f30d26490408886c70622419c082401982d2004e006802116a6000400d8007004e00a46ad8dbf0026006491683491bae0f4416188348033001c1758a40802709cc00c8265214618a418a83d114720a6c6df8d5b027602249168013058643cc8a44029800e097c0dd817b04e6006455c8a391a521bbc3ca4027800e40bc1e693f302f10086006804901461a4c354876b0f91006e965800d801a0744042800d0036056c1b0884c803700040b4800d04221af48b981a7034a3ddc087830708060a440b08034801b00042ab8009001a001c00d80a30092196422680451dc1006e2ab800d0036001c0248b8520ee00f40aa401b906200b2006c55700360084006844d016900360b18167010a00040b48211004e00c413280210162006c0c48557001214541b384c502e6111485b82210486121c01481ad001a0cfc0af833b08024dec1208525066e3d542d080c10a2221043cf829f025633b2014c243111a06cc1b0814501d2101c0f040218036021434981690aae002428a80010d5a13b40a381b500fa1b0c1ec83ff0042131412681e7216e0842010c211013e024c14280608037059c04281890aae145400081b100663574010850d0052114400d802f24b201440d9402f813e0a1465c82b0805314546ae8169010a1a4c0b3870f062a062400484c5088a30845cd801b0052034c0f78203047a01ac10c90290182321c028828f03fa028419a81e719de1004906802f1855008600080210cb100be1ae802f0f1d008604285570a2a059c019844d08a200840694033836203d2017cfcf0b6216d4536838d043d009e0178026802b005458c401d8da222ca00dc4e709ca0202004c01b00ba01542448033010a1a4c004876f016a2a7425981690d5a4d2c8e381b500a606a49da86c700fa1b0c5a983ff0b360d7c19a82851eca477c22d8bcf013e013c10880568013122400d803300ba0214349924100c610c40b4816702c6002403383d900ca06c43878021041600a402c80cb003a0004108809f0cb901660c486c1057e01dc7b2845b1a32027c0d9805100b5008602e8085036205a42188693016210542898657105e0cec10890b7051a166402c81e10041019e936807c80cb10c402e808500a61054149803902c614540b49241007e00bc03280cb023a0aac81180990401019602e8085001210c434981890bce1ad419491df00ca06cc0338fbb011a01a414540678d260164033859900a21f2c40082a280cb01740428693054a182c22d87f70b3211ec02c4063a48200cc02e808500c606c403284510103034c03ec5150259019602e924100361974031d2410912006c019805d010a00e4149806308a210dc1428065026a01f40b38163010219e435a82ab027a4864017820104fe086c039408182ce05a402e80850d2603d43e287eb005e0174042805301620ab418a82a504ca08ec04b919f1b4a44ec6ce407d8cfe19dc25c82050555018e01980d30a2a00fe920805d010a05a40b3816d01ea1ae40f9403380660154003801b091200fc0aa80a300aa05ac909848909ea459483b91e10c221dbc3658075153a01f40ed81cb021608541a092c5053a018c423407da0ee028c03f8683056900fe90980a300ba0dcc01e87830ede09ec000403d86e600f402e403380aa145400d805d006619f435684f5007e05941b9803d807a115432e403f8a2a19f435684f50d56001c9209203228e1b2c03e807b1eca055401ec00701020f441648834806701543498315000e006c24492c9002200fc33092410af6480c8a380f31402154c36386cb00fa01ec03a8e010d5608742088c891776248428280d11eca321c01e83d303ca109c019845b02320a6c7289143184e035a01fc055000e00b402984f5079a0552016c05d205e0f340488669183d00ae047883e803707440d3802b00ba07440428315016e45cc7f680b1031212240b480830c162ecc075802d145a116c8bc8121003615246ca8d49007e41fc235401b84ca12247748eb51b2203246a18ce11d92006c23484210e8202b48aa801305023832016d2bf210a02f44ac8a8e805707448cb802d005605b2063ca75049e290c13e8ad4816f122405584b303a2))) (q (q (ReplayFast.packedGroup 5 0x74462393210016029412c80a88017028c1b08189000204c4005809c800f00541e68015000e03cc700866101d9001e00a83cd002e0054051869325920044003807900022eec045866902520a54007801905aa21cc35b83e3183e0094152801d01de0aea00cc007037600646eb401d80023f6497e82af04460a9200cc015205d003e00a8007002e2eec700810101464b2404581290002003c15582a5038609e411180be802f0054003806f0d16005c817829702e2375a00bc3cd002b000400a8017000200541b98086802b001c00c8001003a00540f8401d800e006400082b5038642ac0ef9069177619e43398d391f090066000805f06f2001c58c8155045a0d0200bc1c307a1003608f8456800301e4000400b859618b401b4005898a197a000c0010702002c00286f1001a001c0e890ad0042005c28c8b1d102a074c2bc82eb1471005e0038de10cd20b3c28f84aa801b002c0008085001a02c400b801920b23784133843b2682038c1cb8285003707cc0e340198032005c00682ed016100660428001037e005c349800b00323fd40bb401982d20a9400e860b08b9005e00680b1010a0014378800b00020e040b482a50c1600640df801b003a007c00b802308b5007e349844501ce42dc06281d680371dbc2268445008208e4a04852d14f6030c52440198a2a05a4004800b000200e46af8019245e114403280d3007d00660008d5f054a0014378800b0876113406c86db04920d6a00bc0b102d202d40d180eb017a256423f80c6801b02140298000800b00647838019002e006c796800100920a9413280a30d260c540f180050d5a002c021860506460ca49bd8f6d029a06b40d5814108663fcc00691df03022f3c11e801f196602e48a4804c8037005c02480a30d2600041528019000a1ab4361936b0866135437d83c8802f000400c8005044a006c01381d1205e2ae428f947b1bde37cc302872120ee01fc00b40278002009c00c401b8002006400d802780a6021200dc00703a242b46eb81bb1571006600d8225003600041c080490d52028c152869301fe009c00381d109ea380412f80290462091411980190d4e046c10b8d5304120f247ad828727c500a6013825f000e01240008381045e09741fd83af033e4fba013c6a90092028c3498001095e3cb403891710456096c13687991fd21f7c14186c3046e16ac2dc826f27a9006e00d8027000212bc86a83ab0d5201242f78381032a2054790881d0fbe3cb40148a33217e298a014c0a30d2617bc84793d4804f006c2f780010702065440a8f2114822abc013802902d213d400381d128f62712014c5ef0702065440a8a411e42) (ReplayFast.packedGroup 4 0x140088013002a002c4464015803206bc00a40198146000400c80df046a4dec1554019814600046238117027d005600083cb020e4f8c041401381461a4c35686c680230014006800b014600040a681d501d61af47bb81d701ce004450080b080230624051800100220cfc9bd811709b6013c015401180020a940f9813706fe05840154005801a001400581f3002205b428a8d5d01f90046006801b000900360e88006800b028c19f830d038e028c19f830f061a19fc19d800b0002059c0b680091aba144c0028221002200340368524802320bc051400588a2111405580048017020c03c8001001e002c06a816104aa028c1b080110212004c0ad815700c21f2c60f40138002002c00880a30416045400780d504aa0d84188801702a607740094011801e002c0518361002a4dec00b81530296004200bc2ab04fe0cfa00ac0a300160d840ab80cb05ba20ba005c001001e01ec03c800b02de03dc68681c8801f00040de400b801601d40008007001e05440a781c30f11003e0058007000201ec007809d002206ac0d682a703390046003800f013a028c1b0807502be004400380a302ce00540b083cb000206cc05d80b30095005600085d304d500460038001020e03ec3c4400f8416028a005c0a306c201d403d8001029a07540ad815301d6)) (q (ReplayFast.packedGroup 3 0x41c00580e50e0608b411f80af034207aa002c00f00f2001405180010451000e0078079000a028c0008229001e0f2c0b08079001a002c051869300020044009887300a60c3404d81c702de000c10981a905a2002404f82111ced000e00783cb02c2028c03c800506be000400186c10562307c07080728027003c03c800507960584051835f001a002c0009283013a18f400186c1111a01cc15080db05e6088c9ff4011801e01e4002800d0016000435686b90d6e02d47bb8072800b001400883110146005c06640118002001400c816f001a0044009809d0016005400d801d039e1b2a00ec00101ba013c025401b801a) (q (ReplayFast.packedGroup 1 0x40028003010a06f40034003800605a4002800700061aa4002800100be0dcc0be400580f2000c0b481d08007000c079800b0221000e00180050002) (ReplayFast.packedGroup 0 0xba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27868 : (runProg 6 (evenMask 217) (s27868,get4 s27868 0) p27868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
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
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h64 h77 h78 h91 h96 h102 h106 h109 h111 h124 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u38 := (R u102 Z1924 102)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u101 := (R u117 (R u109 (R u102 Z1905 102) 109) 117)
  have good : Claims4 f s27868 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3828,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z913,Z5305,Z913,Z913⟩,⟨Z1797,Z6713,Z1797,Z1797⟩,⟨(R u117 Z2784 117),Z7512,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4264 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1114,Z5555,Z1114,Z1114⟩,⟨(R Z2026 u101 101),Z6897,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R (R u121 Z2945 121) u125 125),Z7742,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4676,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u57 Z1239 57),Z5809,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2266 u60 60),Z7077,(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨⟨Z671,(R (R Z4986 u32 32) u96 96),Z671,Z671⟩,⟨Z1500,Z6318,Z1500,Z1500⟩,⟨Z2598,Z7260,Z2598,Z2598⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z973 4),(R (R Z5351 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1831 4),Z6740,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2833 117),(R (R Z7596 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4388,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1137,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1137,Z1137⟩,⟨Z2066,Z6942,Z2066,Z2066⟩,⟨(R u57 Z3012 57),(R (R Z7765 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z517,(R Z4750 u78 78),Z517,Z517⟩,⟨Z1313,Z5982,Z1313,Z1313⟩,⟨Z2367,(R (R Z7127 u64 64) u128 128),Z2367,Z2367⟩,Z3376⟩,⟨⟨(R Z729 u13 13),Z5050,(R Z729 u13 13),(R Z729 u13 13)⟩,⟨(R Z1548 u96 96),Z6406,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2659,Z7413,Z2659,Z2659⟩,Z3632⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1883 53),Z6787,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2891,Z7660,Z2891,Z2891⟩⟩,⟨⟨Z334,(R (R Z4448 u32 32) u96 96),Z334,Z334⟩,⟨Z1169,(R (R Z5643 u32 32) u96 96),Z1169,Z1169⟩,⟨Z2151,(R Z6998 u111 111),Z2151,Z2151⟩,⟨(R u124 Z3098 124),(R Z7800 u111 111),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1338,Z6082,Z1338,Z1338⟩,⟨Z2454,(R Z7164 u111 111),Z2454,Z2454⟩,Z3427⟩,⟨⟨(R Z781 u32 32),Z5176,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1593,Z6486,Z1593,Z1593⟩,⟨(R u124 Z2703 124),Z7444,(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4138 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),(R Z5508 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u102 Z1976 102),Z6846,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u57 Z2920 57),Z7700,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4552,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1207 u32 32),(R Z5756 u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2219,(R (R Z7030 u64 64) u128 128),Z2219,Z2219⟩,⟨Z3183,(R (R (R Z7841 u64 64) u111 111) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u77 Z637 77),(R Z4903 u78 78),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R u124 Z1436 124),Z6178,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2498,Z7206,Z2498,Z2498⟩,Z3498⟩,⟨⟨(R u65 Z849 65),(R (R Z5242 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z6622,Z1712,Z1712⟩,⟨(R u117 Z2741 117),Z7468,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3837,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z917,(R Z5320 u91 91),Z917,Z917⟩,⟨Z1805,Z6722,Z1805,Z1805⟩,⟨(R u117 Z2788 117),(R (R Z7551 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4314 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1118,Z5571,Z1118,Z1118⟩,⟨Z2030,Z6906,Z2030,Z2030⟩,⟨(R u57 Z2953 57),Z7749,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z461,Z4692,Z461,Z461⟩,⟨(R u57 Z1254 57),Z5842,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u124 Z2274 124),(R (R Z7081 u64 64) u128 128),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3331⟩,⟨⟨Z705,(R Z5002 u106 106),Z705,Z705⟩,⟨Z1508,Z6334,Z1508,Z1508⟩,⟨Z2609,(R (R Z7271 u64 64) u128 128),Z2609,Z2609⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z982 4),Z5407,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1837 4),(R Z6745 u111 111),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2843 117),(R Z7602 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z303,(R (R Z4426 u32 32) u96 96),Z303,Z303⟩,⟨Z1155,(R (R Z5620 u32 32) u96 96),Z1155,Z1155⟩,⟨(R u102 Z2071 102),Z6961,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7779 u111 111),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z532,(R Z4773 u78 78),Z532,Z532⟩,⟨Z1319,Z6002,Z1319,Z1319⟩,⟨(R u102 Z2388 102),Z7133,(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3385⟩,⟨⟨Z739,(R (R (R Z5089 u32 32) u91 91) u96 96),Z739,Z739⟩,⟨(R (R Z1552 u78 78) u96 96),Z6422,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2665,Z7424,Z2665,Z2665⟩,Z3639⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4056,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1018,(R (R Z5464 u91 91) u106 106),Z1018,Z1018⟩,⟨(R u102 Z1963 102),(R (R Z6792 u64 64) u128 128),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2901,(R (R Z7672 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4453 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1175,(R (R Z5649 u32 32) u96 96),Z1175,Z1175⟩,⟨Z2159,(R Z7006 u111 111),Z2159,Z2159⟩,⟨(R u124 Z3102 124),(R (R Z7811 u64 64) u128 128),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4857 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1347,Z6110,Z1347,Z1347⟩,⟨Z2459,(R (R (R Z7171 u64 64) u111 111) u128 128),Z2459,Z2459⟩,Z3456⟩,⟨⟨Z791,(R Z5213 u91 91),Z791,Z791⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z6530 u64 64) u128 128),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u124 Z2710 124),(R Z7450 u111 111),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3715⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4198,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1088,(R (R Z5514 u32 32) u96 96),Z1088,Z1088⟩,⟨Z1986,(R (R Z6855 u64 64) u128 128),Z1986,Z1986⟩,⟨(R u57 Z2928 57),(R Z7720 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4576 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1212,(R Z5770 u106 106),Z1212,Z1212⟩,⟨Z2230,(R (R (R Z7035 u64 64) u111 111) u128 128),Z2230,Z2230⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R (R Z7847 u64 64) u111 111) u128 128),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u109 (R u77 Z641 77) 109),Z4930,(R u109 (R u77 Z641 77) 109),(R u109 (R u77 Z641 77) 109)⟩,⟨Z1469,Z6194,Z1469,Z1469⟩,⟨(R (R Z2504 u111 111) u128 128),(R (R Z7226 u64 64) u128 128),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3505⟩,⟨⟨Z864,Z5259,Z864,Z864⟩,⟨Z1736,(R Z6642 u111 111),Z1736,Z1736⟩,⟨(R (R u117 (R Z2752 u101 101) 117) u125 125),Z7477,(R (R u117 (R Z2752 u101 101) 117) u125 125),(R (R u117 (R Z2752 u101 101) 117) u125 125)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z947,(R (R Z5341 u32 32) u96 96),Z947,Z947⟩,⟨Z1815,(R (R Z6730 u64 64) u128 128),Z1815,Z1815⟩,⟨(R u53 Z2809 53),(R (R Z7566 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z228,(R Z4356 u91 91),Z228,Z228⟩,⟨Z1124,(R (R Z5601 u32 32) u96 96),Z1124,Z1124⟩,⟨Z2047,Z6912,Z2047,Z2047⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7755,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4716,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 Z1279 121),Z5852,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 Z2287 124),Z7098,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3351⟩,⟨⟨Z713,Z5011,Z713,Z713⟩,⟨Z1518,Z6350,Z1518,Z1518⟩,⟨Z2623,(R (R Z7286 u64 64) u128 128),Z2623,Z2623⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3935 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z989 4),(R Z5424 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),Z6755,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2847 117),Z7641,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z315,(R (R (R Z4432 u32 32) u96 96) u106 106),Z315,Z315⟩,⟨Z1160,(R (R Z5632 u32 32) u96 96),Z1160,Z1160⟩,⟨(R u57 Z2086 57),Z6973,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3037 121),(R (R Z7786 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4812 u78 78) u91 91),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1326,Z6022,Z1326,Z1326⟩,⟨Z2409,Z7141,Z2409,Z2409⟩,Z3413⟩,⟨⟨Z748,(R (R Z5120 u32 32) u96 96),Z748,Z748⟩,⟨Z1566,Z6450,Z1566,Z1566⟩,⟨Z2672,(R Z7431 u111 111),Z2672,Z2672⟩,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4080,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5474 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u102 Z1968 102),(R (R Z6828 u64 64) u128 128),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2908,(R Z7679 u111 111),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4462 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1179,Z5721,Z1179,Z1179⟩,⟨Z2194,(R Z7013 u111 111),Z2194,Z2194⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7824 u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4867 u78 78) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1367,Z6126,Z1367,Z1367⟩,⟨Z2467,Z7192,Z2467,Z2467⟩,Z3470⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z5222 u32 32) u96 96),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z6565 u64 64) u128 128),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2725 53),Z7456,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4214 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1100,(R (R Z5519 u32 32) u96 96),Z1100,Z1100⟩,⟨Z2002,(R Z6875 u111 111),Z2002,Z2002⟩,⟨(R u121 Z2933 121),(R (R (R Z7731 u64 64) u111 111) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4602,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1224,(R Z5788 u106 106),Z1224,Z1224⟩,⟨(R Z2238 u111 111),(R Z7050 u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3211⟩,⟨⟨Z663,(R Z4959 u91 91),Z663,Z663⟩,⟨(R Z1473 u13 13),(R Z6222 u111 111),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7245 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3538⟩,⟨⟨Z888,(R Z5272 u106 106),Z888,Z888⟩,⟨(R Z1762 u106 106),(R Z6662 u111 111),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2757 53),(R Z7483 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u91 91),(R (R Z5346 u32 32) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1822 4),Z6736,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2819 53),(R (R Z7577 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z254 u38 38),(R (R Z4370 u32 32) u96 96),(R Z254 u38 38),(R Z254 u38 38)⟩,⟨Z1128,(R (R Z5607 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u102 Z2058 102),Z6936,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u121 Z2981 121),Z7759,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z493,(R (R (R Z4738 u32 32) u78 78) u96 96),Z493,Z493⟩,⟨Z1300,Z5962,Z1300,Z1300⟩,⟨Z2348,(R Z7115 u111 111),Z2348,Z2348⟩,Z3357⟩,⟨⟨Z723,Z5028,Z723,Z723⟩,⟨Z1533,Z6374,Z1533,Z1533⟩,⟨Z2645,Z7404,Z2645,Z2645⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z3990 u78 78) u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),(R (R (R Z5436 u32 32) u91 91) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),Z6781,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2878,Z7654,Z2878,Z2878⟩⟩,⟨⟨Z329,(R (R Z4442 u32 32) u96 96),Z329,Z329⟩,⟨Z1164,(R (R Z5637 u32 32) u96 96),Z1164,Z1164⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6989 u111 111),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u124 Z3088 124),(R (R Z7793 u64 64) u128 128),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1331,Z6054,Z1331,Z1331⟩,⟨Z2419,(R Z7155 u111 111),Z2419,Z2419⟩,Z3420⟩,⟨⟨Z760,(R (R Z5125 u32 32) u96 96),Z760,Z760⟩,⟨Z1570,Z6470,Z1570,Z1570⟩,⟨(R u124 Z2694 124),Z7439,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3689⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4116,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1059 117),(R Z5490 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u102 (R Z1972 u101 101) 102),Z6842,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R u57 Z2914 57),(R (R Z7687 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4468 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1186,Z5736,Z1186,Z1186⟩,⟨Z2210,Z7022,Z2210,Z2210⟩,⟨(R Z3179 u64 64),(R (R Z7832 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4885 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1418 u60 60),Z6154,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2477 u64 64),Z7200,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3488⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z6594,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2735 53),Z7461,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4250,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1107,Z5538,Z1107,Z1107⟩,⟨Z2013,(R (R Z6883 u64 64) u128 128),Z2013,Z2013⟩,⟨(R u121 Z2938 121),Z7736,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4656,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R Z1232 u96 96),Z5801,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2242,Z7071,Z2242,Z2242⟩,(R Z3235 u64 64)⟩,⟨⟨Z667,(R (R (R Z4981 u32 32) u96 96) u106 106),Z667,Z667⟩,⟨(R u77 Z1481 77),Z6302,(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7251,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3548⟩,⟨⟨Z901,Z5292,Z901,Z901⟩,⟨Z1788,(R (R Z6686 u64 64) u128 128),Z1788,Z1788⟩,⟨(R u117 Z2780 117),Z7491,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z914,Z5312,Z914,Z914⟩,⟨Z1799,Z6714,Z1799,Z1799⟩,⟨(R u117 (R u102 Z2785 102) 117),(R (R Z7521 u64 64) u128 128),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4275 u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1115,Z5566,Z1115,Z1115⟩,⟨(R (R Z2027 u101 101) u111 111),(R Z6898 u111 111),(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨Z2946,Z7743,Z2946,Z2946⟩⟩,⟨⟨Z440,Z4686,Z440,Z440⟩,⟨(R u57 Z1242 57),Z5838,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2267 u60 60),Z7078,(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨Z672,(R (R Z4987 u32 32) u96 96),Z672,Z672⟩,⟨Z1505,Z6322,Z1505,Z1505⟩,⟨Z2602,Z7261,Z2602,Z2602⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z976 4),(R Z5375 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1833 4),Z6742,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2834 117),Z7597,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z281,Z4398,Z281,Z281⟩,⟨Z1146,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1146,Z1146⟩,⟨(R u102 Z2067 102),(R Z6943 u111 111),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u57 Z3013 57),(R (R (R Z7767 u64 64) u111 111) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z518,(R (R (R Z4755 u32 32) u78 78) u96 96),Z518,Z518⟩,⟨Z1315,Z5986,Z1315,Z1315⟩,⟨(R u109 (R u102 Z2376 102) 109),Z7128,(R u109 (R u102 Z2376 102) 109),(R u109 (R u102 Z2376 102) 109)⟩,Z3378⟩,⟨⟨(R u77 Z732 77),(R (R Z5060 u32 32) u96 96),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6410,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2660,Z7417,Z2660,Z2660⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5455 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1887 53),Z6789,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2892,Z7665,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4449 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1172,(R (R Z5645 u32 32) u96 96),Z1172,Z1172⟩,⟨Z2154,(R (R Z7000 u64 64) u128 128),Z2154,Z2154⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7802 u64 64) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1339,(R Z6090 u111 111),Z1339,Z1339⟩,⟨Z2455,(R (R Z7166 u64 64) u128 128),Z2455,Z2455⟩,Z3428⟩,⟨⟨(R Z782 u32 32),(R (R Z5195 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1594,(R (R Z6490 u64 64) u128 128),Z1594,Z1594⟩,⟨(R u124 Z2706 124),Z7447,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4140 u32 32) u96 96),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1070,(R (R Z5510 u32 32) u96 96),Z1070,Z1070⟩,⟨Z1977,(R (R Z6847 u64 64) u128 128),Z1977,Z1977⟩,⟨(R u57 Z2922 57),(R Z7702 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4556 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1208 u32 32),(R Z5757 u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2223,(R Z7031 u111 111),Z2223,Z2223⟩,⟨(R Z3184 u64 64),(R (R Z7842 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u109 (R u77 Z638 77) 109),(R (R Z4908 u32 32) u96 96),(R u109 (R u77 Z638 77) 109),(R u109 (R u77 Z638 77) 109)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6182,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z2501 u111 111) u128 128),Z7208,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3500⟩,⟨⟨(R u65 Z851 65),(R (R Z5243 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1720,(R (R Z6626 u64 64) u128 128),Z1720,Z1720⟩,⟨(R u117 Z2742 117),Z7472,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3841,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z935,(R Z5323 u91 91),Z935,Z935⟩,⟨Z1808,Z6725,Z1808,Z1808⟩,⟨(R u117 (R u102 Z2789 102) 117),(R (R Z7556 u64 64) u128 128),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1119,Z5582,Z1119,Z1119⟩,⟨Z2036,Z6907,Z2036,Z2036⟩,⟨(R u57 Z2954 57),Z7750,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z462,Z4702,Z462,Z462⟩,⟨(R u121 Z1268 121),Z5845,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u124 Z2276 124),Z7087,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3337⟩,⟨⟨Z710,Z5003,Z710,Z710⟩,⟨Z1509,(R Z6338 u111 111),Z1509,Z1509⟩,⟨Z2610,(R (R Z7277 u64 64) u128 128),Z2610,Z2610⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),Z5411,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1838 4),Z6746,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2844 117),(R (R Z7604 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z304,(R (R Z4428 u32 32) u96 96),Z304,Z304⟩,⟨Z1156,(R (R Z5621 u32 32) u96 96),Z1156,Z1156⟩,⟨(R u102 Z2072 102),Z6964,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7781 u64 64) u128 128),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4786 u32 32) u78 78) u96 96),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1320,Z6006,Z1320,Z1320⟩,⟨Z2406,(R Z7134 u111 111),Z2406,Z2406⟩,Z3386⟩,⟨⟨(R u77 Z742 77),(R (R Z5102 u32 32) u96 96),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1553,Z6426,Z1553,Z1553⟩,⟨Z2666,Z7425,Z2666,Z2666⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4068,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R (R Z5466 u91 91) u106 106),Z1023,Z1023⟩,⟨(R u102 Z1964 102),(R (R Z6805 u64 64) u128 128),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2904,Z7673,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4454 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1176,(R (R Z5652 u32 32) u96 96),Z1176,Z1176⟩,⟨Z2161,(R (R Z7008 u64 64) u128 128),Z2161,Z2161⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R (R Z7816 u64 64) u111 111) u128 128),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4858 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1349,Z6114,Z1349,Z1349⟩,⟨Z2461,(R (R Z7172 u64 64) u128 128),Z2461,Z2461⟩,Z3458⟩,⟨⟨Z793,(R Z5215 u91 91),Z793,Z793⟩,⟨(R (R Z1601 u91 91) u96 96),Z6534,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2715,Z7451,Z2715,Z2715⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4202 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1090,(R (R Z5515 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1988,(R (R Z6862 u64 64) u128 128),Z1988,Z1988⟩,⟨(R u57 Z2929 57),(R (R Z7722 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z384,(R Z4584 u106 106),Z384,Z384⟩,⟨Z1215,(R Z5772 u106 106),Z1215,Z1215⟩,⟨Z2235,(R (R Z7036 u64 64) u128 128),Z2235,Z2235⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R (R Z7850 u64 64) u111 111) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u109 (R u77 Z644 77) 109),(R (R Z4939 u32 32) u96 96),(R u109 (R u77 Z644 77) 109),(R u109 (R u77 Z644 77) 109)⟩,⟨(R Z1470 u13 13),Z6206,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R (R Z2505 u111 111) u128 128),Z7229,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3527⟩,⟨⟨Z882,Z5261,Z882,Z882⟩,⟨(R Z1738 u38 38),Z6646,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2753,(R (R Z7478 u64 64) u128 128),Z2753,Z2753⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z956,(R (R (R Z5342 u32 32) u96 96) u106 106),Z956,Z956⟩,⟨Z1816,Z6733,Z1816,Z1816⟩,⟨(R u53 Z2810 53),Z7567,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z249,(R Z4366 u91 91),Z249,Z249⟩,⟨Z1125,(R (R Z5603 u32 32) u96 96),Z1125,Z1125⟩,⟨(R Z2052 u38 38),(R (R Z6916 u64 64) u128 128),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7756 u111 111),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R Z490 u106 106),Z4720,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1282 u91 91),Z5855,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2290 u106 106),(R (R Z7106 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3352⟩,⟨⟨Z714,(R Z5014 u106 106),Z714,Z714⟩,⟨Z1519,Z6354,Z1519,Z1519⟩,⟨Z2634,(R (R Z7289 u64 64) u128 128),Z2634,Z2634⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3982 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),(R Z6761 u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2848 117),(R (R Z7642 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z316,(R (R Z4433 u32 32) u96 96),Z316,Z316⟩,⟨Z1161,(R (R Z5633 u32 32) u96 96),Z1161,Z1161⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6976,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z3039 121),(R Z7788 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4813 u32 32) u78 78) u96 96),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1328,(R (R Z6026 u64 64) u128 128),Z1328,Z1328⟩,⟨Z2410,(R Z7142 u111 111),Z2410,Z2410⟩,Z3415⟩,⟨⟨(R Z756 u111 111),(R (R Z5121 u32 32) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1567,Z6454,Z1567,Z1567⟩,⟨Z2673,(R (R Z7433 u64 64) u128 128),Z2673,Z2673⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4084 u106 106),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1053 117),(R Z5476 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 Z1969 102),Z6829,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2909 u128 128),(R (R Z7681 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4464 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1180,Z5723,Z1180,Z1180⟩,⟨Z2196,(R (R Z7015 u64 64) u128 128),Z2196,Z2196⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7826 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4872 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1394,Z6130,Z1394,Z1394⟩,⟨Z2469,Z7193,Z2469,Z2469⟩,Z3471⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5225 u106 106),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R Z1605 u91 91),(R (R Z6566 u64 64) u128 128),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u53 Z2726 53),Z7457,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4216 u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1103,(R (R Z5520 u32 32) u96 96),Z1103,Z1103⟩,⟨Z2003,(R (R Z6877 u64 64) u128 128),Z2003,Z2003⟩,⟨(R u121 Z2934 121),(R (R Z7732 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4616,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R Z1229 u96 96),Z5796,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2239,(R (R Z7052 u64 64) u128 128),Z2239,Z2239⟩,(R Z3232 u64 64)⟩,⟨⟨Z664,(R (R Z4966 u32 32) u96 96),Z664,Z664⟩,⟨(R u77 Z1476 77),(R (R Z6230 u64 64) u128 128),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7247 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3540⟩,⟨⟨Z895,(R Z5276 u106 106),Z895,Z895⟩,⟨Z1765,Z6666,Z1765,Z1765⟩,⟨(R u53 Z2758 53),(R (R Z7485 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u91 91),(R (R Z5347 u32 32) u96 96),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1825 4),Z6737,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2820 53),Z7579,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u102 Z258 102),(R (R Z4372 u32 32) u96 96),(R u102 Z258 102),(R u102 Z258 102)⟩,⟨Z1129,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1129,Z1129⟩,⟨(R u102 Z2059 102),Z6937,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2999,(R Z7760 u111 111),Z2999,Z2999⟩⟩,⟨⟨Z512,(R Z4740 u78 78),Z512,Z512⟩,⟨Z1302,Z5970,Z1302,Z1302⟩,⟨Z2360,(R (R Z7117 u64 64) u128 128),Z2360,Z2360⟩,Z3359⟩,⟨⟨Z724,Z5038,Z724,Z724⟩,⟨Z1535,Z6378,Z1535,Z1535⟩,⟨Z2646,Z7406,Z2646,Z2646⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z3992 u78 78) u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1862 68),Z6782,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2880 u64 64),Z7655,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z330,(R (R Z4443 u32 32) u96 96),Z330,Z330⟩,⟨Z1165,(R (R Z5639 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z6991 u64 64) u128 128),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u124 Z3092 124),(R (R (R Z7795 u64 64) u111 111) u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1335,Z6062,Z1335,Z1335⟩,⟨Z2420,(R (R Z7157 u64 64) u128 128),Z2420,Z2420⟩,Z3422⟩,⟨⟨Z762,(R (R Z5126 u32 32) u96 96),Z762,Z762⟩,⟨Z1571,Z6474,Z1571,Z1571⟩,⟨(R u124 Z2697 124),(R Z7441 u111 111),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4118,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1062 117),(R Z5492 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u102 (R Z1973 u101 101) 102),Z6843,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u57 Z2916 57),Z7695,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4516 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1189,Z5737,Z1189,Z1189⟩,⟨Z2212,(R Z7024 u111 111),Z2212,Z2212⟩,⟨(R Z3180 u64 64),(R Z7834 u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4888 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z6158 u111 111),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2491,(R (R Z7201 u64 64) u128 128),Z2491,Z2491⟩,Z3489⟩,⟨⟨(R u65 Z840 65),(R (R Z5238 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),(R (R Z6598 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2736 53),Z7462,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4252,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1108,(R Z5542 u106 106),Z1108,Z1108⟩,⟨Z2022,Z6886,Z2022,Z2022⟩,⟨(R u121 Z2942 121),Z7737,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4658,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1233 u96 96),Z5802,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2243,Z7072,Z2243,Z2243⟩,Z3237⟩,⟨⟨Z668,(R (R Z4982 u32 32) u96 96),Z668,Z668⟩,⟨(R u77 Z1485 77),Z6306,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2560,(R Z7254 u111 111),Z2560,Z2560⟩,Z3550⟩,⟨⟨Z903,Z5294,Z903,Z903⟩,⟨Z1789,(R (R Z6698 u64 64) u128 128),Z1789,Z1789⟩,⟨(R u117 Z2781 117),Z7492,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z915,(R Z5313 u91 91),Z915,Z915⟩,⟨Z1802,Z6716,Z1802,Z1802⟩,⟨(R u117 Z2786 117),(R (R Z7530 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4291,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1116,Z5568,Z1116,Z1116⟩,⟨(R Z2028 u111 111),(R (R Z6900 u64 64) u128 128),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2951 57),(R (R Z7747 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z453,Z4688,Z453,Z453⟩,⟨(R u57 Z1248 57),Z5839,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2268 u60 60),(R Z7079 u111 111),(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R Z675 u13 13),(R (R Z4989 u32 32) u96 96),(R Z675 u13 13),(R Z675 u13 13)⟩,⟨Z1506,Z6326,Z1506,Z1506⟩,⟨Z2607,(R Z7262 u111 111),Z2607,Z2607⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z978 4),Z5399,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1834 4),Z6743,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2835 117),Z7599,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z301,Z4408,Z301,Z301⟩,⟨Z1151,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1151,Z1151⟩,⟨(R u102 Z2068 102),(R (R Z6945 u64 64) u128 128),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u57 Z3014 57),(R (R Z7768 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z523,(R (R Z4758 u78 78) u106 106),Z523,Z523⟩,⟨Z1316,Z5990,Z1316,Z1316⟩,⟨(R u109 Z2377 109),Z7131,(R u109 Z2377 109),(R u109 Z2377 109)⟩,Z3382⟩,⟨⟨(R u77 Z733 77),(R Z5063 u106 106),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6414,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2661,(R (R Z7422 u64 64) u128 128),Z2661,Z2661⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4016 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5457 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u102 Z1961 102),(R Z6790 u111 111),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2895,(R (R Z7666 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4450 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1173,(R (R Z5646 u32 32) u96 96),Z1173,Z1173⟩,⟨Z2157,Z7003,Z2157,Z2157⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z7805 u111 111),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1340,Z6094,Z1340,Z1340⟩,⟨Z2456,(R Z7167 u111 111),Z2456,Z2456⟩,Z3430⟩,⟨⟨(R Z783 u32 32),(R Z5198 u106 106),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1595,Z6494,Z1595,Z1595⟩,⟨(R u124 Z2707 124),Z7448,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3708⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4194 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1076,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1076,Z1076⟩,⟨Z1982,Z6852,Z1982,Z1982⟩,⟨(R u57 Z2925 57),(R (R Z7704 u64 64) u128 128),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4566 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1209,(R Z5768 u106 106),Z1209,Z1209⟩,⟨Z2224,Z7032,Z2224,Z2224⟩,⟨Z3203,(R Z7843 u111 111),Z3203,Z3203⟩⟩,⟨⟨(R u77 Z639 77),(R (R Z4924 u32 32) u96 96),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨Z1447,Z6186,Z1447,Z1447⟩,⟨(R Z2502 u111 111),(R (R Z7214 u64 64) u128 128),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3501⟩,⟨⟨(R u65 Z854 65),(R (R Z5245 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1734 u38 38),Z6630,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u117 Z2745 117),(R (R Z7473 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z938,(R (R Z5327 u32 32) u96 96),Z938,Z938⟩,⟨Z1813,Z6727,Z1813,Z1813⟩,⟨(R u53 Z2807 53),(R (R Z7560 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1121,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1121,Z1121⟩,⟨Z2038,Z6908,Z2038,Z2038⟩,⟨(R u57 Z2956 57),(R Z7751 u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z464,Z4708,Z464,Z464⟩,⟨(R u121 Z1270 121),Z5848,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u124 Z2278 124),Z7091,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3339⟩,⟨⟨Z711,Z5005,Z711,Z711⟩,⟨Z1510,Z6342,Z1510,Z1510⟩,⟨Z2611,(R (R Z7282 u64 64) u128 128),Z2611,Z2611⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),Z5413,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1848 68),(R (R Z6747 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2845 117),(R (R Z7622 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z306,(R (R (R Z4429 u32 32) u96 96) u106 106),Z306,Z306⟩,⟨Z1157,(R (R Z5623 u32 32) u96 96),Z1157,Z1157⟩,⟨Z2081,Z6967,Z2081,Z2081⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7782,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z541,(R Z4792 u78 78),Z541,Z541⟩,⟨Z1322,Z6014,Z1322,Z1322⟩,⟨Z2407,Z7135,Z2407,Z2407⟩,Z3388⟩,⟨⟨(R u77 Z743 77),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨Z1564,Z6442,Z1564,Z1564⟩,⟨Z2667,Z7428,Z2667,Z2667⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4070 u32 32) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z5468 u91 91) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u102 Z1965 102),Z6819,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R Z2906 u128 128),(R Z7675 u111 111),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4456 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1177,(R Z5708 u106 106),Z1177,Z1177⟩,⟨Z2162,Z7009,Z2162,Z2162⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z7817 u64 64) u128 128),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4861 u78 78) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1358,Z6118,Z1358,Z1358⟩,⟨Z2463,Z7190,Z2463,Z2463⟩,Z3462⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5220 u91 91),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6546,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2721 53),(R (R Z7452 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4204 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1093,(R (R Z5516 u32 32) u96 96),Z1093,Z1093⟩,⟨Z1995,(R (R Z6868 u64 64) u128 128),Z1995,Z1995⟩,⟨(R u121 Z2930 121),(R Z7724 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z387,(R Z4588 u106 106),Z387,Z387⟩,⟨Z1218,(R Z5773 u106 106),Z1218,Z1218⟩,⟨(R Z2236 u111 111),Z7038,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z7851 u64 64) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u109 (R u77 Z645 77) 109),Z4941,(R u109 (R u77 Z645 77) 109),(R u109 (R u77 Z645 77) 109)⟩,⟨(R Z1471 u13 13),Z6210,(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R Z2506 u128 128),(R (R Z7237 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3531⟩,⟨⟨Z885,Z5267,Z885,Z885⟩,⟨(R u102 Z1744 102),(R (R Z6650 u64 64) u128 128),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u53 Z2754 53),(R Z7480 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z964 u91 91),(R (R Z5343 u32 32) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1817,Z6734,Z1817,Z1817⟩,⟨(R u53 Z2817 53),(R Z7575 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z250 u38 38),(R Z4368 u91 91),(R Z250 u38 38),(R Z250 u38 38)⟩,⟨Z1126,(R (R Z5604 u32 32) u96 96),Z1126,Z1126⟩,⟨Z2055,Z6934,Z2055,Z2055⟩,⟨(R u121 Z2977 121),Z7757,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4732,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1288,Z5954,Z1288,Z1288⟩,⟨(R u109 (R u77 Z2328 77) 109),Z7108,(R u109 (R u77 Z2328 77) 109),(R u109 (R u77 Z2328 77) 109)⟩,Z3353⟩,⟨⟨Z715,Z5022,Z715,Z715⟩,⟨Z1520,Z6358,Z1520,Z1520⟩,⟨Z2635,(R (R (R Z7291 u64 64) u111 111) u128 128),Z2635,Z2635⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3984 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1857 68),(R (R Z6763 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2857,(R Z7649 u111 111),Z2857,Z2857⟩⟩,⟨⟨Z327,(R (R Z4434 u32 32) u96 96),Z327,Z327⟩,⟨Z1162,(R (R Z5634 u32 32) u96 96),Z1162,Z1162⟩,⟨(R u121 Z2123 121),(R Z6979 u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 Z3086 124),(R (R Z7790 u64 64) u128 128),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z546,(R Z4815 u78 78),Z546,Z546⟩,⟨Z1329,Z6034,Z1329,Z1329⟩,⟨Z2411,(R (R Z7144 u64 64) u128 128),Z2411,Z2411⟩,Z3417⟩,⟨⟨Z758,(R (R Z5122 u32 32) u96 96),Z758,Z758⟩,⟨Z1568,Z6462,Z1568,Z1568⟩,⟨Z2678,Z7434,Z2678,Z2678⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4088,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1056 117),(R Z5477 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z1970 102),(R (R Z6838 u64 64) u128 128),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2910 u128 128),(R (R Z7684 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4465 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1181,Z5724,Z1181,Z1181⟩,⟨Z2198,Z7018,Z2198,Z2198⟩,⟨Z3158,(R (R Z7829 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z586 68),(R Z4875 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1396,Z6134,Z1396,Z1396⟩,⟨Z2472,Z7197,Z2472,Z2472⟩,Z3472⟩,⟨⟨(R Z809 u96 96),Z5228,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1659,(R (R Z6567 u64 64) u128 128),Z1659,Z1659⟩,⟨(R u53 Z2729 53),(R Z7458 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4220,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1104,Z5533,Z1104,Z1104⟩,⟨Z2009,(R (R Z6880 u64 64) u128 128),Z2009,Z2009⟩,⟨(R u121 Z2936 121),Z7733,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4620,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1230 u96 96),Z5798,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2240 u111 111),Z7069,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R Z3233 u64 64)⟩,⟨⟨Z665,Z4972,Z665,Z665⟩,⟨Z1478,Z6294,Z1478,Z1478⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7248,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3543⟩,⟨⟨Z897,Z5281,Z897,Z897⟩,⟨Z1782,(R (R Z6670 u64 64) u128 128),Z1782,Z1782⟩,⟨(R u53 Z2760 53),(R (R (R Z7487 u64 64) u111 111) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z969 u91 91),(R (R Z5348 u32 32) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1827 4),Z6738,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2821 53),Z7586,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u102 Z264 102),Z4380,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1134,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1134,Z1134⟩,⟨(R u102 Z2060 102),Z6940,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u57 Z3010 57),(R (R Z7762 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z514,(R Z4744 u78 78),Z514,Z514⟩,⟨Z1305,Z5974,Z1305,Z1305⟩,⟨Z2361,Z7118,Z2361,Z2361⟩,Z3373⟩,⟨⟨Z725,Z5040,Z725,Z725⟩,⟨Z1544,(R (R Z6398 u64 64) u128 128),Z1544,Z1544⟩,⟨Z2649,(R (R Z7410 u64 64) u128 128),Z2649,Z2649⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z5439 u32 32) u91 91) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1863 68),Z6783,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2881 u64 64),(R Z7657 u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z332,(R (R Z4444 u32 32) u96 96),Z332,Z332⟩,⟨Z1166,(R (R Z5641 u32 32) u96 96),Z1166,Z1166⟩,⟨Z2147,Z6995,Z2147,Z2147⟩,⟨(R u124 Z3093 124),(R (R Z7796 u64 64) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1336,Z6074,Z1336,Z1336⟩,⟨Z2421,(R Z7160 u111 111),Z2421,Z2421⟩,Z3424⟩,⟨⟨(R Z779 u32 32),(R Z5150 u106 106),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1572,Z6478,Z1572,Z1572⟩,⟨(R u124 Z2700 124),Z7442,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4120,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1064 117),(R Z5493 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u102 (R Z1974 u101 101) 102),Z6844,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u57 Z2917 57),(R (R Z7696 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4520,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1195,Z5746,Z1195,Z1195⟩,⟨Z2215,(R (R Z7026 u64 64) u128 128),Z2215,Z2215⟩,⟨(R Z3181 u64 64),(R (R Z7836 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4890 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z6166 u64 64) u128 128),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2493,Z7202,Z2493,Z2493⟩,Z3493⟩,⟨⟨(R u65 Z843 65),(R (R Z5240 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),Z6602,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2737 117),Z7466,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3750⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4261 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1110,(R Z5544 u106 106),Z1110,Z1110⟩,⟨(R (R Z2024 u101 101) u111 111),Z6889,(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨(R u121 Z2943 121),(R Z7738 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4660,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1234 u96 96),Z5803,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2253,Z7073,Z2253,Z2253⟩,(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨⟨Z669,(R (R Z4984 u32 32) u96 96),Z669,Z669⟩,⟨(R u77 Z1487 77),Z6310,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2576,(R (R Z7256 u64 64) u128 128),Z2576,Z2576⟩,Z3563⟩,⟨⟨Z908,Z5296,Z908,Z908⟩,⟨Z1790,(R (R (R Z6706 u64 64) u111 111) u128 128),Z1790,Z1790⟩,⟨(R u117 (R u102 Z2782 102) 117),(R (R Z7500 u64 64) u128 128),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3833,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z916,(R (R (R Z5314 u32 32) u91 91) u96 96),Z916,Z916⟩,⟨Z1803,Z6719,Z1803,Z1803⟩,⟨(R u117 (R u102 Z2787 102) 117),(R (R Z7538 u64 64) u128 128),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z4309,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1117,Z5570,Z1117,Z1117⟩,⟨(R (R Z2029 u101 101) u111 111),Z6904,(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨(R u57 Z2952 57),Z7748,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z459,Z4690,Z459,Z459⟩,⟨(R u57 Z1253 57),Z5841,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2273,Z7080,Z2273,Z2273⟩,Z3319⟩,⟨⟨(R Z677 u13 13),(R (R Z4990 u32 32) u96 96),(R Z677 u13 13),(R Z677 u13 13)⟩,⟨Z1507,Z6330,Z1507,Z1507⟩,⟨Z2608,(R (R Z7264 u64 64) u128 128),Z2608,Z2608⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z980 4),Z5401,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1836 4),Z6744,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2836 117),Z7600,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z302,Z4420,Z302,Z302⟩,⟨Z1153,(R (R Z5618 u32 32) u96 96),Z1153,Z1153⟩,⟨(R u102 Z2070 102),(R (R Z6958 u64 64) u128 128),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u57 Z3015 57),(R Z7773 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z526,(R (R (R Z4771 u32 32) u78 78) u96 96),Z526,Z526⟩,⟨Z1317,Z5994,Z1317,Z1317⟩,⟨(R u109 (R u102 Z2382 102) 109),Z7132,(R u109 (R u102 Z2382 102) 109),(R u109 (R u102 Z2382 102) 109)⟩,Z3384⟩,⟨⟨(R u77 Z734 77),(R (R Z5075 u32 32) u96 96),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨(R Z1551 u78 78),Z6418,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2662,Z7423,Z2662,Z2662⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4032 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5460 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u102 Z1962 102),Z6791,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2897,Z7671,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4452 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1174,(R (R Z5648 u32 32) u96 96),Z1174,Z1174⟩,⟨Z2158,Z7004,Z2158,Z2158⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7807 u64 64) u128 128),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1346,(R (R Z6098 u64 64) u128 128),Z1346,Z1346⟩,⟨Z2458,(R (R Z7169 u64 64) u128 128),Z2458,Z2458⟩,Z3452⟩,⟨⟨(R Z784 u32 32),(R (R (R Z5209 u32 32) u91 91) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1599,Z6510,Z1599,Z1599⟩,⟨(R u124 Z2709 124),Z7449,(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4196 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1087,(R (R Z5512 u32 32) u96 96),Z1087,Z1087⟩,⟨Z1984,(R Z6853 u111 111),Z1984,Z1984⟩,⟨(R u57 Z2927 57),Z7718,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4567 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1211,(R Z5769 u106 106),Z1211,Z1211⟩,⟨Z2225,(R (R Z7033 u64 64) u128 128),Z2225,Z2225⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z7845 u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u109 (R u77 Z640 77) 109),Z4926,(R u109 (R u77 Z640 77) 109),(R u109 (R u77 Z640 77) 109)⟩,⟨Z1458,Z6190,Z1458,Z1458⟩,⟨(R (R Z2503 u111 111) u128 128),Z7220,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3503⟩,⟨⟨Z859,(R (R Z5246 u32 32) u96 96),Z859,Z859⟩,⟨(R Z1735 u38 38),Z6634,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u117 Z2748 117),(R Z7476 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z940,Z5336,Z940,Z940⟩,⟨Z1814,(R Z6728 u111 111),Z1814,Z1814⟩,⟨(R u53 Z2808 53),(R (R (R Z7565 u64 64) u111 111) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R Z4335 u91 91),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1123,(R (R Z5599 u32 32) u96 96),Z1123,Z1123⟩,⟨Z2040,Z6910,Z2040,Z2040⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7753 u64 64) u128 128),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R Z487 u78 78),Z4714,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1271 121),Z5849,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u124 Z2285 124),(R (R Z7094 u64 64) u128 128),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3341⟩,⟨⟨Z712,Z5008,Z712,Z712⟩,⟨Z1517,(R (R Z6346 u64 64) u128 128),Z1517,Z1517⟩,⟨Z2613,(R Z7284 u111 111),Z2613,Z2613⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3922 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1851 68),Z6749,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2846 117),(R (R (R Z7631 u64 64) u111 111) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z311,(R (R (R Z4430 u32 32) u96 96) u106 106),Z311,Z311⟩,⟨Z1158,(R (R Z5624 u32 32) u96 96),Z1158,Z1158⟩,⟨Z2083,(R (R Z6970 u64 64) u128 128),Z2083,Z2083⟩,⟨(R u121 Z3036 121),(R Z7784 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1325,(R Z6018 u111 111),Z1325,Z1325⟩,⟨Z2408,(R (R Z7136 u64 64) u128 128),Z2408,Z2408⟩,Z3412⟩,⟨⟨(R u77 Z745 77),(R (R Z5118 u32 32) u96 96),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨Z1565,(R (R Z6446 u64 64) u128 128),Z1565,Z1565⟩,⟨Z2669,Z7429,Z2669,Z2669⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4072 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5472 u91 91) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u102 Z1966 102),Z6823,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2907 u128 128),(R (R Z7677 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4461 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1178,Z5718,Z1178,Z1178⟩,⟨Z2189,Z7010,Z2189,Z2189⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7822 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4862 u78 78) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1363,Z6122,Z1363,Z1363⟩,⟨Z2465,Z7191,Z2465,Z2465⟩,Z3469⟩,⟨⟨(R Z806 u78 78),(R Z5221 u91 91),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1603 u96 96),Z6562,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2722 53),Z7455,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4212,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1098,(R (R Z5517 u32 32) u96 96),Z1098,Z1098⟩,⟨Z1998,(R (R Z6873 u64 64) u128 128),Z1998,Z1998⟩,⟨(R u121 Z2932 121),(R (R Z7726 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4596,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1221,(R Z5775 u106 106),Z1221,Z1221⟩,⟨(R Z2237 u111 111),Z7042,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3209 u125 125),(R (R (R Z7852 u64 64) u111 111) u128 128),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R (R (R Z4953 u32 32) u91 91) u96 96),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨(R Z1472 u13 13),Z6214,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7243,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3534⟩,⟨⟨Z887,(R Z5271 u106 106),Z887,Z887⟩,⟨(R u102 Z1750 102),Z6654,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u53 Z2755 53),(R (R Z7482 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z966,(R (R Z5345 u32 32) u96 96),Z966,Z966⟩,⟨Z1818,Z6735,Z1818,Z1818⟩,⟨(R u53 Z2818 53),Z7576,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z251 u38 38),(R (R Z4369 u32 32) u96 96),(R Z251 u38 38),(R Z251 u38 38)⟩,⟨Z1127,(R (R Z5606 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u102 Z2057 102),Z6935,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u121 Z2979 121),(R (R Z7758 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4735 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1299,Z5958,Z1299,Z1299⟩,⟨(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),Z7111,(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125)⟩,Z3355⟩,⟨⟨Z722,Z5025,Z722,Z722⟩,⟨Z1531,Z6362,Z1531,Z1531⟩,⟨Z2639,(R (R Z7292 u64 64) u128 128),Z2639,Z2639⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3988 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),Z6780,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2859,(R (R Z7651 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z328,(R (R Z4436 u32 32) u96 96),Z328,Z328⟩,⟨Z1163,(R (R Z5636 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u121 Z2125 121),(R (R Z6981 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 Z3087 124),(R Z7791 u111 111),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1330,Z6042,Z1330,Z1330⟩,⟨Z2418,(R (R Z7151 u64 64) u128 128),Z2418,Z2418⟩,Z3418⟩,⟨⟨Z759,(R (R Z5123 u32 32) u96 96),Z759,Z759⟩,⟨Z1569,Z6466,Z1569,Z1569⟩,⟨Z2693,Z7438,Z2693,Z2693⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4108,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1058 117),(R Z5488 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u102 (R Z1971 u101 101) 102),Z6839,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R Z2911 u128 128),(R (R (R Z7686 u64 64) u111 111) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4466 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1182,Z5734,Z1182,Z1182⟩,⟨Z2207,(R (R Z7021 u64 64) u128 128),Z2207,Z2207⟩,⟨Z3177,(R (R (R Z7831 u64 64) u111 111) u128 128),Z3177,Z3177⟩⟩,⟨⟨(R u68 Z587 68),(R Z4883 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1415 u32 32),Z6146,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2475 u64 64),Z7198,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3475⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5236 u32 32) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u1 Z1663 1),Z6578,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2732 53),(R (R Z7460 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4240,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1105,Z5535,Z1105,Z1105⟩,⟨Z2010,(R (R (R Z6882 u64 64) u111 111) u128 128),Z2010,Z2010⟩,⟨(R u121 Z2937 121),Z7735,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4651,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1231,Z5800,Z1231,Z1231⟩,⟨(R Z2241 u111 111),Z7070,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3234 u64 64)⟩,⟨⟨Z666,(R (R Z4980 u32 32) u96 96),Z666,Z666⟩,⟨(R u77 Z1479 77),Z6298,(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7250,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3547⟩,⟨⟨Z899,Z5284,Z899,Z899⟩,⟨Z1787,(R Z6678 u111 111),Z1787,Z1787⟩,⟨(R u53 Z2762 53),(R (R Z7488 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,(R (R Z5350 u32 32) u96 96),Z970,Z970⟩,⟨(R u4 Z1828 4),Z6739,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2822 53),(R (R Z7587 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u102 Z270 102),(R Z4384 u106 106),(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1135,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1135,Z1135⟩,⟨Z2064,Z6941,Z2064,Z2064⟩,⟨(R u57 Z3011 57),(R Z7763 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z515,(R Z4749 u78 78),Z515,Z515⟩,⟨Z1310,Z5978,Z1310,Z1310⟩,⟨Z2364,Z7123,Z2364,Z2364⟩,Z3375⟩,⟨⟨(R Z728 u13 13),Z5041,(R Z728 u13 13),(R Z728 u13 13)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6402,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2658,Z7412,Z2658,Z2658⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1864 68),Z6784,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2883 u64 64),(R (R Z7659 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z333,(R (R Z4446 u32 32) u96 96),Z333,Z333⟩,⟨Z1167,(R (R Z5642 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2149,Z6996,Z2149,Z2149⟩,⟨(R u124 Z3094 124),Z7797,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1337,Z6078,Z1337,Z1337⟩,⟨(R Z2423 u45 45),(R (R Z7162 u64 64) u128 128),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3425⟩,⟨⟨Z780,Z5161,Z780,Z780⟩,⟨Z1573,(R Z6482 u111 111),Z1573,Z1573⟩,⟨(R u124 Z2701 124),(R (R Z7443 u64 64) u128 128),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4137 u32 32) u96 96),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1067 117),(R Z5499 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u102 (R Z1975 u101 101) 102),(R Z6845 u111 111),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u57 Z2918 57),Z7699,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4528,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1203 u32 32),(R Z5754 u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2217,(R Z7028 u111 111),Z2217,Z2217⟩,⟨(R Z3182 u64 64),(R (R Z7839 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z595,(R Z4894 u78 78),Z595,Z595⟩,⟨(R u124 Z1435 124),Z6174,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2495,Z7205,Z2495,Z2495⟩,Z3495⟩,⟨⟨(R u65 Z845 65),(R (R Z5241 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1706 u101 101),Z6606,(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨(R u117 Z2738 117),(R (R Z7467 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4262 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1113,Z5552,Z1113,Z1113⟩,⟨(R (R Z2025 u101 101) u111 111),Z6892,(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨(R u121 Z2944 121),(R (R Z7740 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z4674,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1235,Z5807,Z1235,Z1235⟩,⟨Z2264,Z7076,Z2264,Z2264⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z670,(R (R Z4985 u32 32) u96 96),Z670,Z670⟩,⟨(R Z1495 u125 125),Z6314,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2582,Z7259,Z2582,Z2582⟩,Z3566⟩,⟨⟨Z911,Z5297,Z911,Z911⟩,⟨Z1793,(R (R Z6710 u64 64) u128 128),Z1793,Z1793⟩,⟨(R u117 Z2783 117),(R (R Z7511 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27868 ok27868)
